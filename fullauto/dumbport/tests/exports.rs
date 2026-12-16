//! Run against either build. Set CULEAN_TEST_CUDA=1 to require real launches.
use std::io::Write;
use std::process::{Command, Stdio};

const ID: &str = include_str!("exports/identity.ndjson");
const DISCARD: &str = include_str!("exports/discard.ndjson");
const DEP: &str = include_str!("exports/dependent.ndjson");
const LET: &str = include_str!("exports/let.ndjson");
const ORDER: &str = include_str!("exports/order.ndjson");
const LEVELS: &str = include_str!("exports/levels.ndjson");
const SWITCH: &str = include_str!("exports/switch.ndjson");

fn test_cuda() -> bool {
    std::env::var("CULEAN_TEST_CUDA").is_ok_and(|v| v == "1")
}

fn check(input: &str, options: &[&str], code: i32, reason: &str) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_culean"))
        .args(["-", if test_cuda() { "--cuda" } else { "--cpu" }])
        .args(options)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert_eq!(
        out.status.code(),
        Some(code),
        "{options:?} {stdout}{stderr}"
    );
    let stream = if code == 0 { &stdout } else { &stderr };
    assert!(
        stream.contains(reason),
        "{options:?} expected {reason:?}, got {stdout}{stderr}"
    );
    stdout
}

fn change(input: &str, from: &str, to: &str) -> String {
    let result = input.replacen(from, to, 1);
    assert_ne!(result, input);
    result
}

#[test]
fn proofs_and_applications() {
    for s in [
        ID,
        DISCARD,
        DEP,
        LET,
        include_str!("exports/beta.ndjson"),
        include_str!("exports/proofs.ndjson"),
    ] {
        check(s, &[], 0, "accept");
    }
    for (s, from, to, reason) in [
        (ID, r#""body":1"#, r#""body":2"#, "body has the wrong type"),
        (ID, r#""bvar":0"#, r#""bvar":9"#, "unbound variable"),
        (
            DISCARD,
            r#""arg":3"#,
            r#""arg":4"#,
            "argument type mismatch",
        ),
        (
            DEP,
            r#""type":10,"value""#,
            r#""type":11,"value""#,
            "body has the wrong type",
        ),
        (
            LET,
            r#""value":3"#,
            r#""value":4"#,
            "let value has the wrong type",
        ),
    ] {
        check(&change(s, from, to), &[], 1, reason);
    }
}

#[test]
fn substitutions_under_binders() {
    // The result of pick (P -> P) r is a function type only after
    // substituting its first two arguments. Compare its proof with p.
    let flush = include_str!("exports/flush.ndjson");
    check(flush, &[], 0, "accept");
    check(
        &change(flush, r#""fn":13,"arg":3"#, r#""fn":13,"arg":4"#),
        &[],
        1,
        "argument type mismatch",
    );
    // (fun (A : Type) (v w : A) => v) X x must reduce to fun _ => x.
    let partial = include_str!("exports/partial.ndjson");
    check(partial, &[], 0, "accept");
    check(
        &change(partial, r#""fn":10,"arg":3"#, r#""fn":10,"arg":4"#),
        &[],
        1,
        "body has the wrong type",
    );
}

#[test]
fn generated_recursor_and_iota() {
    // The field type in Wrapper.mk uses max 1 (v + 1). Instantiating v
    // with itself must keep that spelling in the generated recursor.
    let family = include_str!("exports/family.ndjson");
    check(family, &[], 0, "declarations=4 units=2");
    check(
        &change(family, r#""type":16"#, r#""type":0"#),
        &[],
        1,
        "invalid recursor",
    );
    check(SWITCH, &[], 0, "declarations=8 units=5");
    // Replaying a generated recursor requires the generated signature.
    // Wrapping it in a beta redex preserves conversion but changes syntax.
    let wrapped = change(
        SWITCH,
        r#"{"inductive":"#,
        r#"{"ie":33,"lam":{"type":5,"name":0,"body":17,"binderInfo":"default"}}
{"ie":34,"app":{"fn":33,"arg":4}}
{"inductive":"#,
    );
    check(
        &change(&wrapped, r#""type":17"#, r#""type":34"#),
        &[],
        1,
        "invalid recursor",
    );
    for (from, to, reason) in [
        (
            r#""fn":31,"arg":7"#,
            r#""fn":31,"arg":8"#,
            "body has the wrong type",
        ),
        (r#""rhs":20"#, r#""rhs":23"#, "invalid computation rule"),
        (r#""type":17"#, r#""type":5"#, "invalid recursor"),
        (r#""str":"rec""#, r#""str":"fake""#, "missing recursor"),
        (r#""k":false"#, r#""k":true"#, "invalid recursor"),
        (
            r#""numFields":0"#,
            r#""numFields":1"#,
            "invalid constructor",
        ),
    ] {
        check(&change(SWITCH, from, to), &[], 1, reason);
    }
}

#[test]
fn universe_and_replay() {
    let bounds = include_str!("exports/bounds.ndjson");
    check(bounds, &[], 0, "accept");
    // Raise the field from imax (v+1) v to imax (v+2) v.
    let too_high = change(
        bounds,
        r#"{"il":4,"imax":[3,1]}"#,
        r#"{"il":6,"succ":3}
{"il":4,"imax":[6,1]}"#,
    );
    check(
        &too_high,
        &[],
        1,
        "constructor field exceeds the inductive universe bound",
    );
    check(LEVELS, &[], 0, "accept");
    // Lean's level comparison does not absorb v into imax u v.
    for succ in [2, 4] {
        check(
            &change(LEVELS, r#""succ":3"#, &format!(r#""succ":{succ}"#)),
            &[],
            1,
            "body has the wrong type",
        );
    }
    check(
        &change(LEVELS, "[1,2],\"type\"", "[1],\"type\""),
        &[],
        1,
        "invalid universe",
    );
    check(ORDER, &[], 0, "accept");
    check(
        &change(ORDER, r#""value":0"#, r#""value":3"#),
        &[],
        1,
        "circular dependency",
    );
    check(
        &change(ORDER, r#""str":"alias""#, r#""str":"base""#),
        &[],
        1,
        "duplicate declaration",
    );
    check(
        &change(ORDER, r#""ie":2"#, r#""ie":3"#),
        &[],
        1,
        "duplicate index",
    );
    check(
        &ID.replace(r#""in":1"#, r#""in":4000000000"#)
            .replace(r#""name":1"#, r#""name":4000000000"#)
            .replace("[1]", "[4000000000]"),
        &[],
        0,
        "accept",
    );
}

#[test]
fn cannot_prove_with_unchecked_declarations() {
    for safety in ["unsafe", "partial"] {
        let independent = change(ORDER, r#""safe""#, &format!("\"{safety}\""));
        check(&independent, &[], 2, "unsupported declaration");
        let dependent = change(
            ORDER,
            r#""value":0,"hints":{"regular":1},"safety":"safe""#,
            &format!(r#""value":0,"hints":{{"regular":1}},"safety":"{safety}""#),
        );
        check(&dependent, &[], 1, "references unsafe or partial");
    }
    let spoof = change(DISCARD, r#""str":"P""#, r#""str":"Nat""#)
        .replace(r#""app":{"fn":5,"arg":3}"#, r#""natVal":"0""#);
    check(&spoof, &[], 2, "literal requires --assume-prelude");
    check(&spoof, &["--assume-prelude"], 1, "unavailable constant");
    let summary = check(SWITCH, &["--only", "Switch.rec"], 2, "");
    assert!(summary.contains("partial") && summary.contains("units=1"));
}

#[test]
fn opaque_hint_and_opaque_declaration() {
    let input = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"p"}}
{"in":3,"str":{"pre":0,"str":"alias"}}
{"in":4,"str":{"pre":0,"str":"target"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":2,"type":1,"levelParams":[],"isUnsafe":false}}
{"ie":2,"const":{"name":2,"us":[]}}
{"def":{"name":3,"type":0,"value":1,"levelParams":[],"all":[3],"hints":"opaque","safety":"safe"}}
{"ie":3,"const":{"name":3,"us":[]}}
{"thm":{"name":4,"type":3,"value":2,"levelParams":[],"all":[4]}}
"#;
    check(input, &[], 0, "accept");
    let opaque = input
        .replace(r#""def":"#, r#""opaque":"#)
        .replace(r#""hints":"opaque","safety":"safe""#, r#""isUnsafe":false"#);
    check(&opaque, &[], 1, "body has the wrong type");
}

#[test]
fn a_builtin_name_alone_cannot_identify_a_value() {
    let input = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Bool"}}
{"in":2,"str":{"pre":1,"str":"true"}}
{"in":3,"str":{"pre":0,"str":"u"}}
{"in":4,"str":{"pre":0,"str":"p"}}
{"in":5,"str":{"pre":0,"str":"claimed"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0,"levelParams":[3],"isUnsafe":false}}
{"ie":1,"const":{"name":2,"us":[0]}}
{"ie":2,"const":{"name":2,"us":[1]}}
{"axiom":{"name":4,"type":1,"levelParams":[],"isUnsafe":false}}
{"ie":3,"const":{"name":4,"us":[]}}
{"thm":{"name":5,"type":2,"value":3,"levelParams":[],"all":[5]}}
"#;
    check(input, &[], 1, "body has the wrong type");
}

#[test]
fn recursion_boundary() {
    // Each new domain adds one nested inference call. The body is closed.
    let mut input = String::from(
        r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"atLimit"}}
{"in":2,"str":{"pre":0,"str":"tooDeep"}}
{"in":3,"str":{"pre":0,"str":"after"}}
{"ie":0,"sort":0}
"#,
    );
    for i in 1..=128 {
        input.push_str(&format!("{{\"ie\":{i},\"forallE\":{{\"name\":0,\"type\":{},\"body\":0,\"binderInfo\":\"default\"}}}}\n", i-1));
    }
    for (name, ty) in [(1, 127), (2, 128), (3, 0)] {
        input.push_str(&format!("{{\"axiom\":{{\"name\":{name},\"type\":{ty},\"levelParams\":[],\"isUnsafe\":false}}}}\n"));
    }
    let verify = |options: &[&str]| {
        let summary = check(&input, options, 3, "tooDeep: recursion depth");
        assert!(
            summary.contains("passed=2 rejected=0 declined=0 errors=1"),
            "{options:?} {summary}"
        );
    };
    verify(&["--depth", "128", "--batch", "2"]);
    if test_cuda() {
        verify(&["--depth", "128", "--batch", "2", "--stack-kib", "32"]);
    }
}

#[test]
fn log_accounts_for_every_block_member_once() {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("switch-{}.tsv", std::process::id()));
    let options = ["--log", path.to_str().unwrap()];
    let summary = check(SWITCH, &options, 0, "accept");
    let data = std::fs::read_to_string(&path).unwrap();
    let rows: Vec<_> = data
        .lines()
        .skip(1)
        .map(|r| r.split('\t').collect::<Vec<_>>())
        .collect();
    assert_eq!(rows.len(), 8);
    assert_eq!(rows.iter().filter(|r| r[3] == "axiom").count(), 3);
    for row in &rows[1..4] {
        assert_eq!(row[1], rows[0][1]);
        assert_eq!(&row[3..], ["member", "0", "ok", "0", "0", "0"]);
    }
    let steps: u64 = rows.iter().map(|r| r[6].parse::<u64>().unwrap()).sum();
    assert!(summary.contains(&format!(" steps={steps} ")));
    check(SWITCH, &options, 3, "error");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), data);
    std::fs::remove_file(path).unwrap();
}

#[test]
fn exhausted_checks_leave_other_units_running() {
    for (arg, why) in [
        ("--depth", "recursion depth"),
        ("--steps", "work limit"),
        ("--scratch-kib", "scratch space"),
    ] {
        let summary = check(SWITCH, &[arg, "1", "--batch", "2"], 3, why);
        assert!(
            summary.contains("units=5") && !summary.contains("passed=0"),
            "{summary}"
        );
    }
}

#[cfg(not(feature = "cuda"))]
#[test]
fn no_silent_fallback() {
    check(ID, &["--cuda"], 3, "no CUDA support");
}
