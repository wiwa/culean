//! One bounded JSON record at a time. Most export strings are borrowed.
use std::borrow::Cow;

type Parsed<T> = Result<T, &'static str>;

#[derive(Debug)]
pub enum Json<'a> {
    Object(Vec<(Cow<'a, str>, Json<'a>)>),
    Array(Vec<Json<'a>>),
    String(Cow<'a, str>),
    Number(&'a str),
    Bool(bool),
    Null,
}

impl<'a> Json<'a> {
    pub fn fields(&self) -> Parsed<&[(Cow<'a, str>, Self)]> {
        match self {
            Self::Object(obj) => Ok(obj),
            _ => Err("expected object"),
        }
    }
    pub fn get(&self, name: &str) -> Parsed<&Self> {
        self.fields()?
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v)
            .ok_or("missing field")
    }
    pub fn list(&self) -> Parsed<&[Self]> {
        match self {
            Self::Array(a) => Ok(a),
            _ => Err("expected array"),
        }
    }
    pub fn text(&self) -> Parsed<&str> {
        match self {
            Self::String(s) => Ok(s),
            _ => Err("expected string"),
        }
    }
    pub fn num(&self) -> Parsed<u32> {
        match self {
            Self::Number(n) => n.parse().map_err(|_| "expected unsigned 32-bit integer"),
            _ => Err("expected number"),
        }
    }
    pub fn flag(&self) -> Parsed<bool> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => Err("expected boolean"),
        }
    }
}

struct Parser<'a>(&'a str, usize);

impl<'a> Parser<'a> {
    fn space(&mut self) {
        self.0 = self.0.trim_start_matches([' ', '\n', '\r', '\t']);
    }
    fn first(&self) -> u8 {
        self.0.as_bytes().first().copied().unwrap_or(0)
    }
    fn take(&mut self, token: &str) -> bool {
        if let Some(rest) = self.0.strip_prefix(token) {
            self.0 = rest;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, token: &str) -> Parsed<()> {
        self.take(token).then_some(()).ok_or("invalid JSON syntax")
    }
    fn digits(&mut self) -> Parsed<()> {
        let end = self.0.bytes().take_while(u8::is_ascii_digit).count();
        if end == 0 {
            return Err("expected decimal digits");
        }
        self.0 = &self.0[end..];
        Ok(())
    }
    fn number(&mut self) -> Parsed<Json<'a>> {
        let start = self.0;
        self.take("-");
        if !self.take("0") {
            self.digits()?;
        }
        if self.take(".") {
            self.digits()?;
        }
        if self.take("e") || self.take("E") {
            if !self.take("+") {
                self.take("-");
            }
            self.digits()?;
        }
        Ok(Json::Number(&start[..start.len() - self.0.len()]))
    }
    fn hex4(&mut self) -> Parsed<u32> {
        let s = self.0.get(..4).ok_or("short Unicode escape")?;
        if !s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid Unicode escape");
        }
        self.0 = &self.0[4..];
        u32::from_str_radix(s, 16).map_err(|_| "invalid Unicode escape")
    }
    fn escape(&mut self) -> Parsed<char> {
        let c = self.first();
        if !c.is_ascii() || c == 0 {
            return Err("invalid escape");
        }
        self.0 = &self.0[1..];
        match c {
            b'"' | b'\\' | b'/' => Ok(c as char),
            b'b' => Ok('\x08'),
            b'f' => Ok('\x0c'),
            b'n' => Ok('\n'),
            b't' => Ok('\t'),
            b'r' => Ok('\r'),
            b'u' => {
                let mut cp = self.hex4()?;
                if (0xd800..=0xdbff).contains(&cp) {
                    self.expect("\\u")?;
                    let low = self.hex4()?;
                    if !(0xdc00..=0xdfff).contains(&low) {
                        return Err("invalid low surrogate");
                    }
                    cp = 0x10000 + (cp - 0xd800) * 1024 + low - 0xdc00;
                }
                char::from_u32(cp).ok_or("invalid Unicode scalar")
            }
            _ => Err("unknown string escape"),
        }
    }
    fn string(&mut self) -> Parsed<Cow<'a, str>> {
        self.expect("\"")?;
        let mut out = String::new();
        loop {
            // An ASCII delimiter always sits on a UTF-8 boundary.
            let n = self
                .0
                .bytes()
                .position(|b| b == b'"' || b == b'\\' || b < 32)
                .ok_or("unterminated string")?;
            let (s, rest) = self.0.split_at(n);
            self.0 = &rest[1..];
            match rest.as_bytes()[0] {
                b'"' if out.is_empty() => return Ok(Cow::Borrowed(s)),
                b'"' => {
                    out.push_str(s);
                    return Ok(Cow::Owned(out));
                }
                b'\\' => {
                    out.push_str(s);
                    out.push(self.escape()?);
                }
                _ => return Err("unescaped control character"),
            }
        }
    }
    fn value(&mut self, depth: u8) -> Parsed<Json<'a>> {
        self.1 += 1;
        if self.1 > 1_000_000 {
            return Err("JSON element limit");
        }
        if depth > 64 {
            return Err("JSON nesting limit");
        }
        self.space();
        match self.first() {
            b'{' => {
                self.0 = &self.0[1..];
                self.space();
                let mut obj = Vec::new();
                if !self.take("}") {
                    loop {
                        self.space();
                        let k = self.string()?;
                        if obj.iter().any(|(key, _)| key == &k) {
                            return Err("duplicate field");
                        }
                        if obj.len() == 1024 {
                            return Err("too many object keys");
                        }
                        self.space();
                        self.expect(":")?;
                        obj.push((k, self.value(depth + 1)?));
                        self.space();
                        if self.take("}") {
                            break;
                        }
                        self.expect(",")?;
                    }
                }
                Ok(Json::Object(obj))
            }
            b'[' => {
                self.0 = &self.0[1..];
                self.space();
                let mut arr = Vec::new();
                if !self.take("]") {
                    loop {
                        arr.push(self.value(depth + 1)?);
                        self.space();
                        if self.take("]") {
                            break;
                        }
                        self.expect(",")?;
                    }
                }
                Ok(Json::Array(arr))
            }
            b'"' => Ok(Json::String(self.string()?)),
            b't' if self.take("true") => Ok(Json::Bool(true)),
            b'f' if self.take("false") => Ok(Json::Bool(false)),
            b'n' if self.take("null") => Ok(Json::Null),
            _ => self.number(),
        }
    }
}

pub fn parse(text: &str) -> Parsed<Json<'_>> {
    let mut p = Parser(text, 0);
    let v = p.value(0)?;
    p.space();
    if !p.0.is_empty() {
        return Err("trailing input");
    }
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn escapes_and_duplicates() {
        assert_eq!(
            parse(r#""x\uD83D\uDE01α\t""#).unwrap().text().unwrap(),
            "x😁α\t"
        );
        for bad in [
            r#"{"a":1,"\u0061":2}"#,
            "[1,]",
            "012",
            "true false",
            r#""\udf00""#,
            r#""\uD801a""#,
            "1e+",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
}
