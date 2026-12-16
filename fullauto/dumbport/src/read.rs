use crate::image::*;
use crate::json::{parse, Json};
use std::collections::{HashMap, HashSet};
use std::io::{BufRead, Read as _};

#[derive(Default)]
struct Ids {
    dense: Vec<u32>,
    sparse: HashMap<u32, u32>,
}

impl Ids {
    fn get(&self, id: u32) -> Read<u32> {
        self.dense
            .get(id as usize)
            .or_else(|| self.sparse.get(&id))
            .copied()
            .ok_or_else(|| Failure(1, format!("missing index {id}")))
    }
    fn add(&mut self, id: u32, value: u32) -> Read<()> {
        if id as usize == self.dense.len() && !self.sparse.contains_key(&id) {
            self.dense.push(value);
            while !self.sparse.is_empty() {
                let Some(x) = self.sparse.remove(&(self.dense.len() as u32)) else {
                    break;
                };
                self.dense.push(x);
            }
        } else if (id as usize) < self.dense.len() || self.sparse.insert(id, value).is_some() {
            return Err("duplicate index".into());
        }
        Ok(())
    }
}

#[derive(Default)]
struct Reader {
    out: Image,
    names: Names,
    name: Ids,
    level: Ids,
    expr: Ids,
    levels: HashMap<(u32, u32, u32), u32>,
}

fn number(j: &Json, k: &str) -> Read<u32> {
    Ok(j.get(k)?.num()?)
}

impl Reader {
    fn nm(&self, obj: &Json, k: &str) -> Read<u32> {
        self.name.get(number(obj, k)?)
    }
    fn expr(&self, obj: &Json, k: &str) -> Read<u32> {
        self.expr.get(number(obj, k)?)
    }
    fn names(&self, v: &Json) -> Read<Vec<u32>> {
        v.list()?.iter().map(|x| self.name.get(x.num()?)).collect()
    }

    fn named(&mut self, op: &str, j: &Json) -> Read<u32> {
        let pre = self.nm(j, "pre")?;
        match op {
            "num" => self.names.number(pre, number(j, "i")?),
            "str" => self.names.string(pre, j.get("str")?.text()?),
            _ => Err("unknown name form".into()),
        }
    }
    // Repeated constants often instantiate the same universe parameters.
    // Share the level lists so the kernel can reuse those substitutions.
    fn level_node(&mut self, tag: u32, a: u32, b: u32) -> Read<u32> {
        let entry = self.levels.entry((tag, a, b));
        match entry {
            std::collections::hash_map::Entry::Occupied(e) => Ok(*e.get()),
            std::collections::hash_map::Entry::Vacant(e) => {
                Ok(*e.insert(self.out.node(tag, a, b, 0)?))
            }
        }
    }
    fn universe(&mut self, op: &str, j: &Json) -> Read<u32> {
        match op {
            "param" => self.level_node(PARAM, self.name.get(j.num()?)?, 0),
            "succ" => self.level_node(SUCC, self.level.get(j.num()?)?, 0),
            "max" | "imax" => {
                let [x, y] = j.list()? else {
                    return Err("universe pair expected".into());
                };
                let (a, b) = (self.level.get(x.num()?)?, self.level.get(y.num()?)?);
                self.level_node(if op == "max" { MAX } else { IMAX }, a, b)
            }
            _ => Err("unknown universe form".into()),
        }
    }
    fn term(&mut self, op: &str, j: &Json) -> Read<u32> {
        let (tag, a, b, c) = match op {
            "sort" => (SORT, self.level.get(j.num()?)?, 0, 0),
            "bvar" => (BVAR, j.num()?, 0, 0),
            "const" => {
                let name = self.nm(j, "name")?;
                let mut us = 0;
                for x in j.get("us")?.list()?.iter().rev() {
                    us = self.level_node(CONS, self.level.get(x.num()?)?, us)?;
                }
                (CONST, name, us, 0)
            }
            "app" => (APP, self.expr(j, "fn")?, self.expr(j, "arg")?, 0),
            "lam" | "forallE" => {
                self.nm(j, "name")?;
                match j.get("binderInfo")?.text()? {
                    "default" | "implicit" | "strictImplicit" | "instImplicit" => (),
                    _ => return Err("invalid binder info".into()),
                }
                (
                    if op == "lam" { LAM } else { PI },
                    self.expr(j, "type")?,
                    self.expr(j, "body")?,
                    0,
                )
            }
            "letE" => {
                self.nm(j, "name")?;
                j.get("nondep")?.flag()?;
                (
                    LET,
                    self.expr(j, "type")?,
                    self.expr(j, "value")?,
                    self.expr(j, "body")?,
                )
            }
            "proj" => (
                PROJ,
                self.nm(j, "typeName")?,
                number(j, "idx")?,
                self.expr(j, "struct")?,
            ),
            "mdata" => return self.expr(j, "expr"),
            "strVal" => return self.out.string(j.text()?),
            "natVal" => return self.out.nat(j.text()?),
            _ => return Err("unknown expression form".into()),
        };
        self.out.node(tag, a, b, c)
    }
    fn header(&mut self, mut tag: u32, j: &Json) -> Read<Decl> {
        if tag != DEF && tag != THM && tag != QUOT && j.get("isUnsafe")?.flag()? {
            if !matches!(tag, AXIOM | OPAQUE) {
                return Err(Failure(2, "unsafe inductive block".into()));
            }
            tag = UNSAFE;
        }
        let name = self.nm(j, "name")?;
        if name == 0 {
            return Err("anonymous declaration".into());
        }
        let ty = self.expr(j, "type")?;
        let mut levels = 0;
        let ns = self.names(j.get("levelParams")?)?;
        let mut seen = HashSet::new();
        for &n in ns.iter().rev() {
            if ns.len() > 1 && !seen.insert(n) {
                return Err("duplicate universe parameter".into());
            }
            let l = self.level_node(PARAM, n, 0)?;
            levels = self.level_node(CONS, l, levels)?;
        }
        Ok(Decl {
            tag,
            name,
            levels,
            ty,
            ..Decl::default()
        })
    }
    fn ordinary(&mut self, op: &str, j: &Json) -> Read<()> {
        let tag = match op {
            "axiom" => AXIOM,
            "def" => DEF,
            "thm" => THM,
            "opaque" => OPAQUE,
            "quot" => QUOT,
            _ => return Err("unknown declaration".into()),
        };
        let mut d = self.header(tag, j)?;
        if matches!(tag, DEF | THM | OPAQUE) {
            d.value = self.expr(j, "value")?;
            if let Ok(all) = j.get("all") {
                self.names(all)?;
            }
        }
        if tag == DEF {
            match j.get("safety")?.text()? {
                "safe" => (),
                "unsafe" | "partial" => d.tag = UNSAFE,
                _ => return Err("unknown definition safety".into()),
            }
            let h = j.get("hints")?;
            d.hint = match h.text() {
                Ok("opaque") => 0,
                Ok("abbrev") => u32::MAX,
                _ => number(h, "regular")?.saturating_add(1).min(u32::MAX - 1),
            }
        }
        if tag == QUOT {
            d.hint = match j.get("kind")?.text()? {
                "type" => 0,
                "ctor" => 1,
                "lift" => 2,
                "ind" => 3,
                _ => return Err("unknown quotient member".into()),
            };
        }
        self.out.decls.push(d);
        Ok(())
    }

    fn inductive(&mut self, j: &Json) -> Read<()> {
        let types = j.get("types")?.list()?;
        let ctors = j.get("ctors")?.list()?;
        let recs = j.get("recs")?.list()?;
        if types.is_empty() {
            return Err("empty inductive declaration".into());
        }
        let all = types
            .iter()
            .map(|t| self.nm(t, "name"))
            .collect::<Read<Vec<_>>>()?;
        let params = number(&types[0], "numParams")?;
        let nested = number(&types[0], "numNested")?;
        if recs.len().checked_sub(types.len()) != Some(nested as usize) {
            return Err("wrong number of recursors".into());
        }
        let level_params = self.names(types[0].get("levelParams")?)?;
        let mut ordered = Vec::new();
        for t in types {
            let mut d = self.header(IND, t)?;
            d.hint = length(types.len())?;
            d.params = number(t, "numParams")?;
            d.indices = number(t, "numIndices")?;
            d.flags = u32::from(t.get("isRec")?.flag()?)
                | (u32::from(t.get("isReflexive")?.flag()?) << 1);
            d.value = number(t, "numNested")?;
            if d.params != params
                || d.value != nested
                || self.names(t.get("all")?)? != all
                || self.names(t.get("levelParams")?)? != level_params
            {
                return Err("inconsistent inductive group".into());
            }
            let cs = self.names(t.get("ctors")?)?;
            d.first = length(types.len() + ordered.len())?; // relative to the block
            d.count = length(cs.len())?;
            for (idx, name) in cs.into_iter().enumerate() {
                ordered.push((name, d.name, length(idx)?));
            }
            self.out.decls.push(d);
        }
        if ordered.len() != ctors.len() {
            return Err("wrong constructor count".into());
        }
        let mut ctor_by_name = HashMap::new();
        for c in ctors {
            if ctor_by_name.insert(self.nm(c, "name")?, c).is_some() {
                return Err("duplicate constructor".into());
            }
        }
        for (name, owner, idx) in ordered {
            let c = ctor_by_name.remove(&name).ok_or("missing constructor")?;
            let mut d = self.header(CTOR, c)?;
            d.owner = self.nm(c, "induct")?;
            d.params = number(c, "numParams")?;
            d.first = number(c, "cidx")?;
            d.count = number(c, "numFields")?;
            if d.params != params
                || d.owner != owner
                || d.first != idx
                || self.names(c.get("levelParams")?)? != level_params
            {
                return Err("inconsistent constructor".into());
            }
            self.out.decls.push(d);
        }
        // Recursors may be serialized in any order. Lean names auxiliary
        // recursors after the first family of a nested group.
        let mut by_name = HashMap::new();
        for r in recs {
            if by_name.insert(self.nm(r, "name")?, r).is_some() {
                return Err("duplicate recursor".into());
            }
        }
        for i in 0..recs.len() {
            let expected = if i < all.len() {
                self.names.string(all[i], "rec")?
            } else {
                self.names
                    .string(all[0], &format!("rec_{}", i - all.len() + 1))?
            };
            let r = by_name.remove(&expected).ok_or("missing recursor")?;
            let mut d = self.header(REC, r)?;
            d.params = number(r, "numParams")?;
            d.indices = number(r, "numIndices")?;
            d.value = number(r, "numMotives")?;
            d.hint = number(r, "numMinors")?;
            d.flags = u32::from(r.get("k")?.flag()?);
            if self.names(r.get("all")?)? != all {
                return Err("recursor group mismatch".into());
            }
            d.first = length(self.out.rules.len())?;
            for rule in r.get("rules")?.list()? {
                self.out.rules.push(Rule {
                    ctor: self.nm(rule, "ctor")?,
                    fields: number(rule, "nfields")?,
                    rhs: self.expr(rule, "rhs")?,
                });
            }
            d.count = length(self.out.rules.len())? - d.first;
            self.out.decls.push(d);
        }
        Ok(())
    }

    fn record(&mut self, line: &str, first: bool) -> Read<()> {
        let row = parse(line)?;
        let fields = row.fields()?;
        if first {
            if fields.len() != 1 {
                return Err("expected format metadata".into());
            }
            let ver = row.get("meta")?.get("format")?.get("version")?.text()?;
            if !ver
                .strip_prefix("3.1.")
                .is_some_and(|patch| patch.parse::<u32>().is_ok())
            {
                return Err(Failure(2, format!("unsupported export format {ver:?}")));
            }
            return Ok(());
        }
        match fields {
            [x, y] => {
                let ((id, i), (key, v)) = if matches!(x.0.as_ref(), "ie" | "il" | "in") {
                    (x, y)
                } else {
                    (y, x)
                };
                let n = i.num()?;
                match id.as_ref() {
                    "in" => {
                        let k = self.named(key, v)?;
                        self.name.add(n, k)
                    }
                    "il" => {
                        let k = self.universe(key, v)?;
                        self.level.add(n, k)
                    }
                    "ie" => {
                        let k = self.term(key, v)?;
                        self.expr.add(n, k)
                    }
                    _ => Err("missing primitive index".into()),
                }
            }
            [(op, v)] => {
                let begin = length(self.out.decls.len())?;
                if op == "inductive" {
                    self.inductive(v)?
                } else {
                    self.ordinary(op, v)?
                }
                let end = length(self.out.decls.len())?;
                self.out.units.push(Unit { begin, end });
                Ok(())
            }
            _ => Err("unexpected record shape".into()),
        }
    }
}

pub fn read(mut input: impl BufRead) -> Read<Image> {
    let mut reader = Reader::default();
    reader.name.add(0, 0)?;
    reader.level.add(0, 0)?;
    reader.out.nodes.push(Node::default());
    reader.out.symbols = reader.names.builtins()?;
    let mut line = String::new();
    let mut row = 0;
    loop {
        line.clear();
        const LIMIT: u64 = 64 * 1024 * 1024;
        match input.by_ref().take(LIMIT).read_line(&mut line) {
            Ok(0) => break,
            Ok(n) if n as u64 >= LIMIT => return Err(Failure(2, "record size limit".into())),
            Err(e) if e.kind() == std::io::ErrorKind::InvalidData => {
                return Err("invalid UTF-8".into())
            }
            Err(e) => return Err(Failure(3, e.to_string())),
            _ => (),
        }
        row += 1;
        reader
            .record(&line, row == 1)
            .map_err(|Failure(code, s)| Failure(code, format!("line {row}: {s}")))?;
    }
    if row == 0 {
        return Err("missing export header".into());
    }
    let Reader { mut out, names, .. } = reader;
    length(out.words.len())?;
    if out.units.is_empty() {
        return Err(Failure(2, "no declarations".into()));
    }
    names.finish(&mut out)?;
    crate::order::replay(&mut out)?;
    Ok(out)
}
