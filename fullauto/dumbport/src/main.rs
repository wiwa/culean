mod image;
mod json;
mod order;
mod read;
mod run;

use image::{Failure, Read, AXIOM, RESULTS};
use run::Config;
use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use std::process::ExitCode;
use std::time::Instant;

const HELP: &str = "\
culean FILE [--cuda | --cpu] [--log NEW.tsv] [--only NAME]
  FILE is a Lean 4 export in NDJSON format 3.1.x, or - for stdin
  --assume-prelude  enable literals and primitives for official Init.Prelude inputs
  --depth N         recursive calls per path (default 128)
  --steps N         work budget per check (default 2000000)
  --scratch-kib N   working storage per check (default 1024)
  --batch N         maximum concurrent checks (default 2048)
  --stack-kib N     CUDA call stack request per thread (default 64)
  --only NAME       diagnose the unit containing NAME, never accept the export
  --log NEW.tsv     write one row per declaration, including block membership
Exit 0 accepted, 1 rejected, 2 incomplete, 3 error.";

fn io(e: std::io::Error) -> Failure {
    Failure(3, e.to_string())
}
fn usage(s: &str) -> Failure {
    Failure(3, format!("{s}\n{HELP}"))
}

fn execute() -> Read<u8> {
    let mut cfg = Config {
        gpu: cfg!(feature = "cuda") as u32,
        prelude: 0,
        depth: 128,
        steps: 2_000_000,
        scratch: 1024 * 256,
        batch: 2048,
        stack: 64 * 1024,
    };
    let (mut path, mut log, mut only) = (None, None, None);
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut next = || args.next().ok_or_else(|| usage("missing argument"));
        let mut number = |max| {
            next()?
                .parse::<u32>()
                .ok()
                .filter(|n| *n > 0 && *n <= max)
                .ok_or_else(|| usage("limit out of range"))
        };
        match arg.as_str() {
            "--help" | "-h" => {
                println!("{HELP}");
                return Ok(0);
            }
            "--cpu" => cfg.gpu = 0,
            "--cuda" => cfg.gpu = 1,
            "--assume-prelude" => cfg.prelude = 1,
            "--depth" => cfg.depth = number(4096)?,
            "--steps" => cfg.steps = number(u32::MAX)?,
            "--scratch-kib" => cfg.scratch = number(1024 * 1024)? * 256,
            "--batch" => cfg.batch = number(1 << 20)?,
            "--stack-kib" => cfg.stack = number(1024 * 1024)? * 1024,
            "--log" => log = Some(next()?),
            "--only" => only = Some(next()?),
            _ if path.is_none() && (arg == "-" || !arg.starts_with('-')) => path = Some(arg),
            _ => return Err(usage("unexpected argument")),
        }
    }
    let start = Instant::now();
    let mut im = match path.ok_or_else(|| usage("input required"))?.as_str() {
        "-" => read::read(std::io::stdin().lock())?,
        s => read::read(BufReader::with_capacity(
            1024 * 1024,
            File::open(s).map_err(io)?,
        ))?,
    };
    let total = im.decls.len();
    if let Some(name) = &only {
        let mut matches = im.labels.iter().enumerate().filter(|(_, s)| *s == name);
        let (index, _) = matches
            .next()
            .ok_or_else(|| Failure(3, "declaration not found".into()))?;
        if matches.next().is_some() {
            return Err(Failure(3, "ambiguous display name".into()));
        }
        im.units
            .retain(|u| (u.begin..u.end).contains(&(index as u32)));
    }
    if im.units.is_empty() {
        return Err(Failure(3, "empty work list".into()));
    }
    let read = start.elapsed();
    let start_check = Instant::now();
    let reports = run::check(&im, &cfg)?;
    let check = start_check.elapsed();
    let mut output = match log {
        Some(path) => Some(BufWriter::new(File::create_new(path).map_err(io)?)),
        None => None,
    };
    if let Some(w) = &mut output {
        writeln!(
            w,
            "index\tunit\tname\tkind\tstatus\treason\tsteps\tdepth\tbytes"
        )
        .map_err(io)?;
    }
    let mut counts = [0usize; 4];
    let mut failures = 0;
    let mut steps = 0u64;
    let mut axioms = 0;
    for (u, r) in im.units.iter().zip(&reports) {
        let (code, reason) = RESULTS[r.code as usize];
        counts[code as usize] += (u.end - u.begin) as usize;
        steps += r.steps as u64;
        if code != 0 {
            if failures < 10 {
                eprintln!(
                    "{}: {reason} (status {code}, {} steps, depth {})",
                    im.labels[r.at as usize], r.steps, r.depth
                )
            }
            failures += 1;
        }
        for i in u.begin..u.end {
            let d = &im.decls[i as usize];
            if d.tag == AXIOM {
                axioms += 1;
            }
            if let Some(w) = &mut output {
                let kind = if d.tag == AXIOM {
                    "axiom"
                } else if u.begin == i {
                    "head"
                } else {
                    "member"
                };
                write!(
                    w,
                    "{i}\t{}\t{}\t{kind}\t{code}\t{reason}\t",
                    u.begin, im.labels[i as usize]
                )
                .map_err(io)?;
                if i == u.begin {
                    writeln!(w, "{}\t{}\t{}", r.steps, r.depth, r.used * 4).map_err(io)?;
                } else {
                    writeln!(w, "0\t0\t0").map_err(io)?;
                }
            }
        }
    }
    if let Some(mut w) = output {
        w.flush().map_err(io)?;
    }
    let [passed, rejected, declined, errors] = counts;
    let status = if errors > 0 {
        3
    } else if rejected > 0 {
        1
    } else if declined > 0 || only.is_some() {
        2
    } else {
        0
    };
    println!("{} {} declarations={total} units={} passed={passed} rejected={rejected} declined={declined} errors={errors} axioms={axioms} steps={steps} read={:.3}s check={:.3}s",
        if cfg.gpu==1 {"cuda"} else {"cpu"},if only.is_some() {"partial"} else {["accept","reject","decline","error"][status as usize]},
        reports.len(),read.as_secs_f64(),check.as_secs_f64());
    Ok(status)
}

fn main() -> ExitCode {
    match execute() {
        Ok(code) => code.into(),
        Err(Failure(code, s)) => {
            eprintln!(
                "{}: {s}",
                ["ok", "reject", "decline", "error"][code as usize]
            );
            code.into()
        }
    }
}
