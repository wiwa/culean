//! The host and device share these fixed-width records. Zero is both the
//! level zero and the empty list. No expression has handle zero.
use std::collections::HashMap;

include!(concat!(env!("OUT_DIR"), "/tags.rs"));

pub const NONE: u32 = u32::MAX;
pub const PARAMS: u32 = 1 << 30;
const COUNT: u32 = PARAMS - 1;

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub bits: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct Decl {
    pub tag: u32,
    pub name: u32,
    pub levels: u32,
    pub ty: u32,
    pub value: u32,
    pub hint: u32,
    pub params: u32,
    pub indices: u32,
    pub owner: u32,
    pub first: u32,
    pub count: u32,
    pub flags: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Rule {
    pub ctor: u32,
    pub fields: u32,
    pub rhs: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Unit {
    pub begin: u32,
    pub end: u32,
}

#[derive(Default)]
pub struct Image {
    pub nodes: Vec<Node>,
    pub words: Vec<u32>,
    pub decls: Vec<Decl>,
    pub rules: Vec<Rule>,
    pub units: Vec<Unit>,
    pub lookup: Vec<u32>,
    pub symbols: Vec<u32>,
    pub labels: Vec<String>,
}

#[derive(Debug)]
pub struct Failure(pub u8, pub String);

impl From<&str> for Failure {
    fn from(s: &str) -> Self {
        Self(1, s.into())
    }
}

pub type Read<T> = Result<T, Failure>;

pub fn length(n: usize) -> Read<u32> {
    if n >= 1 << 31 {
        Err(Failure(2, "image exceeds 31-bit handles".into()))
    } else {
        Ok(n as u32)
    }
}

// A dotted string component and a sequence of components are distinct Lean
// names, even when a pretty-printer would display the same text.
#[derive(Hash, PartialEq, Eq)]
enum Part {
    Str(u32, String),
    Num(u32, u32),
}

#[derive(Default)]
pub struct Names {
    ids: HashMap<Part, u32>,
}

impl Names {
    fn id(&mut self, part: Part) -> Read<u32> {
        let next = length(self.ids.len() + 1)?;
        Ok(*self.ids.entry(part).or_insert(next))
    }
    pub fn string(&mut self, pre: u32, text: &str) -> Read<u32> {
        self.id(Part::Str(pre, text.to_owned()))
    }
    pub fn number(&mut self, pre: u32, num: u32) -> Read<u32> {
        self.id(Part::Num(pre, num))
    }
    pub fn builtins(&mut self) -> Read<Vec<u32>> {
        NAMES
            .iter()
            .map(|s| s.split('.').try_fold(0, |p, t| self.string(p, t)))
            .collect()
    }
    pub fn finish(self, image: &mut Image) -> Read<()> {
        let mut parts: Vec<_> = (0..=self.ids.len()).map(|_| Part::Num(0, 0)).collect();
        for (part, id) in self.ids {
            parts[id as usize] = part;
        }
        image.lookup.resize(parts.len(), NONE);
        let mut label_bytes = 0;
        for (i, d) in image.decls.iter().enumerate() {
            let slot = &mut image.lookup[d.name as usize];
            if *slot != NONE {
                return Err("duplicate declaration".into());
            }
            *slot = length(i)?;
            let mut id = d.name;
            let mut pieces = Vec::new();
            let mut size = 0usize;
            while id != 0 {
                if pieces.len() >= 4096 {
                    return Err(Failure(2, "name depth limit".into()));
                }
                id = match &parts[id as usize] {
                    Part::Str(p, s) => {
                        size += s.len();
                        if size > 16384 {
                            return Err(Failure(2, "name length limit".into()));
                        }
                        pieces.push(s.clone());
                        *p
                    }
                    Part::Num(p, n) => {
                        pieces.push(n.to_string());
                        *p
                    }
                };
            }
            pieces.reverse();
            let label = pieces.join(".").escape_debug().to_string();
            label_bytes += label.len();
            if label_bytes > 512 * 1024 * 1024 {
                return Err(Failure(2, "label memory limit".into()));
            }
            image.labels.push(label);
        }
        Ok(())
    }
}

impl Image {
    pub fn node(&mut self, tag: u32, a: u32, b: u32, c: u32) -> Read<u32> {
        let meta = |i: u32| self.nodes[i as usize].bits;
        let join = |x: u32, y: u32| ((x | y) & PARAMS) | (x & COUNT).max(y & COUNT);
        let bind = |x: u32| (x & PARAMS) | (x & COUNT).saturating_sub(1);
        let bits = match tag {
            PARAM => PARAMS,
            BVAR if a >= COUNT => return Err("bound variable index too large".into()),
            BVAR => a + 1,
            SUCC | SORT => meta(a),
            CONST => meta(b),
            PROJ => meta(c),
            MAX | IMAX | CONS | APP => join(meta(a), meta(b)),
            LAM | PI => join(meta(a), bind(meta(b))),
            LET => join(join(meta(a), meta(b)), bind(meta(c))),
            _ => 0,
        };
        let id = length(self.nodes.len())?;
        self.nodes.push(Node { tag, a, b, c, bits });
        Ok(id)
    }
    pub fn nat(&mut self, text: &str) -> Read<u32> {
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid Nat literal".into());
        }
        if let Ok(n) = text.parse::<u32>() {
            return self.node(NAT, n, 1, 0);
        }
        let mut limbs = vec![0u32];
        for digit in text.trim_start_matches('0').bytes() {
            let mut carry = (digit - b'0') as u64;
            for limb in &mut limbs {
                let n = *limb as u64 * 10 + carry;
                *limb = n as u32;
                carry = n >> 32;
            }
            if carry != 0 {
                limbs.push(carry as u32);
            }
            if limbs.len() > 4096 {
                return Err(Failure(2, "Nat literal too large".into()));
            }
        }
        let pos = length(self.words.len())?;
        self.words.extend_from_slice(&limbs);
        self.node(NAT, limbs[0], length(limbs.len())?, pos)
    }
    pub fn string(&mut self, text: &str) -> Read<u32> {
        let pos = length(self.words.len())?;
        self.words.extend(text.chars().map(|c| c as u32));
        self.node(STR, pos, length(self.words.len())? - pos, 0)
    }
}
