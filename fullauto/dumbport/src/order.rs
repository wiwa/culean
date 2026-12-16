//! Replay dependencies once on the host. This establishes a visibility cutoff,
//! not a barrier between GPU threads. A bad dependency invalidates the export.
use crate::image::*;

enum Visit {
    Unit(usize),
    Leave(usize),
    Term(u32, usize),
}

pub fn replay(im: &mut Image) -> Read<()> {
    let mut ordinary = Vec::new();
    let mut quot = [NONE; 4];
    for unit in &im.units {
        let d = im.decls[unit.begin as usize];
        if d.tag == QUOT {
            let entry = &mut quot[d.hint as usize];
            if *entry != NONE {
                return Err("duplicate quotient member".into());
            }
            *entry = unit.begin;
        } else {
            ordinary.push(*unit);
        }
    }
    // Quotients arrive as separate declarations. Gather them before ordering.
    if quot != [NONE; 4] {
        if quot.contains(&NONE) {
            return Err("incomplete quotient package".into());
        }
        let members = quot.map(|i| im.decls[i as usize]);
        let mut dst = Vec::with_capacity(im.decls.len());
        let mut labels = std::mem::take(&mut im.labels);
        let mut new_labels = Vec::with_capacity(labels.len());
        for u in &mut ordinary {
            let b = length(dst.len())?;
            dst.extend_from_slice(&im.decls[u.begin as usize..u.end as usize]);
            new_labels.extend(
                labels[u.begin as usize..u.end as usize]
                    .iter_mut()
                    .map(std::mem::take),
            );
            *u = Unit {
                begin: b,
                end: length(dst.len())?,
            };
        }
        ordinary.push(Unit {
            begin: length(dst.len())?,
            end: length(im.decls.len())?,
        });
        dst.extend(members);
        new_labels.extend(quot.map(|i| std::mem::take(&mut labels[i as usize])));
        im.decls = dst;
        im.labels = new_labels;
    }
    im.units = ordinary;
    let mut owner = vec![0; im.decls.len()];
    for (i, u) in im.units.iter().enumerate() {
        for k in u.begin..u.end {
            owner[k as usize] = i;
            im.lookup[im.decls[k as usize].name as usize] = k;
        }
    }

    let mut stack = Vec::new();
    let mut seen = vec![NONE; im.nodes.len()];
    let mut state = vec![0; im.units.len()];
    let mut order = Vec::with_capacity(im.units.len());
    let dep = |name: u32, here: usize| -> Read<Option<Visit>> {
        let id = im.lookup[name as usize];
        if id == NONE {
            return Err(Failure(
                1,
                format!(
                    "unknown constant in {}",
                    im.labels[im.units[here].begin as usize]
                ),
            ));
        }
        let target = owner[id as usize];
        if im.decls[id as usize].tag == UNSAFE {
            return Err(Failure(
                1,
                format!(
                    "{} references unsafe or partial declaration {}",
                    im.labels[im.units[here].begin as usize], im.labels[id as usize]
                ),
            ));
        }
        let group = im.units[here];
        if target == here && matches!(im.decls[group.begin as usize].tag, IND | QUOT) {
            // The kernel restricts which parts of the block are visible at each stage.
            Ok(None)
        } else {
            Ok(Some(Visit::Unit(target)))
        }
    };
    for start in 0..im.units.len() {
        stack.push(Visit::Unit(start));
        while let Some(visit) = stack.pop() {
            match visit {
                Visit::Unit(i) => {
                    if state[i] == 2 {
                        continue;
                    }
                    let u = im.units[i];
                    if state[i] == 1 {
                        return Err(Failure(
                            1,
                            format!("circular dependency at {}", im.labels[u.begin as usize]),
                        ));
                    }
                    state[i] = 1;
                    stack.push(Visit::Leave(i));
                    for d in &im.decls[u.begin as usize..u.end as usize] {
                        if d.tag == UNSAFE {
                            continue;
                        }
                        stack.push(Visit::Term(d.ty, i));
                        match d.tag {
                            DEF | OPAQUE | THM => stack.push(Visit::Term(d.value, i)),
                            QUOT if d.hint == 0 => stack.extend(dep(im.symbols[S_EQ], i)?),
                            REC => {
                                for r in &im.rules[d.first as usize..(d.first + d.count) as usize] {
                                    stack.push(Visit::Term(r.rhs, i));
                                }
                            }
                            _ => (),
                        }
                    }
                }
                Visit::Leave(i) => {
                    state[i] = 2;
                    order.push(i);
                }
                Visit::Term(t, i) => {
                    // An unfinished block may have skipped a reference to itself.
                    // An external dependency sharing the same term must still see it.
                    let prior = seen[t as usize];
                    if prior != NONE && (prior as usize == i || state[prior as usize] == 2) {
                        continue;
                    }
                    seen[t as usize] = i as u32;
                    let Node { tag, a, b, c, .. } = im.nodes[t as usize];
                    match tag {
                        APP | PI | LAM | LET => {
                            if tag == LET {
                                stack.push(Visit::Term(c, i));
                            }
                            stack.push(Visit::Term(b, i));
                            stack.push(Visit::Term(a, i));
                        }
                        PROJ | CONST => {
                            if tag == PROJ {
                                stack.push(Visit::Term(c, i));
                            }
                            stack.extend(dep(a, i)?);
                        }
                        NAT | STR => stack.extend(dep(
                            im.symbols[if tag == NAT { S_NAT } else { S_STRING }],
                            i,
                        )?),
                        _ => (),
                    }
                }
            }
        }
    }
    let mut units = Vec::with_capacity(im.units.len());
    let mut decls = Vec::with_capacity(im.decls.len());
    let mut labels = Vec::with_capacity(im.labels.len());
    for i in order {
        let u = im.units[i];
        let begin = length(decls.len())?;
        for k in u.begin..u.end {
            let mut d = im.decls[k as usize];
            if d.tag == IND {
                d.owner = begin;
                d.first += begin;
            }
            im.lookup[d.name as usize] = length(decls.len())?;
            decls.push(d);
            labels.push(std::mem::take(&mut im.labels[k as usize]));
        }
        units.push(Unit {
            begin,
            end: length(decls.len())?,
        });
    }
    im.units = units;
    im.decls = decls;
    im.labels = labels;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_reference_does_not_hide_a_block_cycle() {
        // The constructor mentions G first. Within G that edge is local.
        // A shares the very same expression, but A -> G closes G -> A -> G.
        let mut im = Image::default();
        im.nodes.push(Node::default());
        let a = im.node(CONST, 4, 0, 0).unwrap();
        let g = im.node(CONST, 1, 0, 0).unwrap();
        let sort = im.node(SORT, 0, 0, 0).unwrap();
        for (tag, name, ty) in [(IND, 1, a), (CTOR, 2, g), (REC, 3, sort), (AXIOM, 4, g)] {
            im.decls.push(Decl {
                tag,
                name,
                ty,
                ..Decl::default()
            });
        }
        im.labels = ["G", "G.mk", "G.rec", "A"].map(String::from).to_vec();
        im.lookup = vec![NONE; 5];
        im.units = vec![Unit { begin: 0, end: 3 }, Unit { begin: 3, end: 4 }];
        let Failure(code, reason) = replay(&mut im).unwrap_err();
        assert_eq!(code, 1);
        assert_eq!(reason, "circular dependency at G");
    }
}
