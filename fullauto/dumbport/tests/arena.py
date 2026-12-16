"""Compare a local Lean Kernel Arena build with the Rust driver. No downloads."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess


def run(binary, mode, path, options):
    try:
        proc = subprocess.run(
            [binary, path, mode, "--assume-prelude", *options],
            capture_output=True,
            text=True,
            timeout=60,
        )
    except subprocess.TimeoutExpired:
        return "timeout"
    if proc.returncode == 0 and " accept declarations=" in proc.stdout:
        return "accept"
    if proc.returncode == 1 and (" reject declarations=" in proc.stdout or proc.stderr.startswith("reject:")):
        return "reject"
    if proc.returncode == 2:
        return "decline"
    if proc.returncode == 3 and " error declarations=" in proc.stdout:
        for cause in ("work limit", "scratch space", "recursion depth"):
            if f": {cause} (status 3," in proc.stderr:
                return cause
    raise SystemExit(f"{path} {mode} returned {proc.returncode}\n{proc.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("tests", type=Path, help="Arena's _build/tests directory")
    parser.add_argument("--cuda", action="store_true", help="also run on the GPU")
    parser.add_argument("--batch", type=int, help="maximum checks per CUDA launch")
    parser.add_argument("--stack-kib", type=int, help="CUDA stack per thread in KiB")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--perf", action="store_true", help="select the 45 stress tests instead")
    selection.add_argument("--required", action="store_true", help="only the 186 prescribed verdicts")
    args = parser.parse_args()
    modes = {"--cpu": []}
    if args.cuda:
        modes["--cuda"] = []
    for flag, value in (("--batch", args.batch), ("--stack-kib", args.stack_kib)):
        if value is None:
            continue
        if not args.cuda:
            parser.error(f"{flag} requires --cuda")
        if value <= 0:
            parser.error(f"{flag} must be positive")
        modes["--cuda"].extend([flag, str(value)])

    folders = ("perf",) if args.perf else ("tutorial", "bugs", "other", "corner-cases")
    paths = [p for d in folders for p in sorted((args.tests / d).rglob("*.ndjson"))]
    count = 45 if args.perf else 216
    if len(paths) != count:
        raise SystemExit(f"expected {count} exports, found {len(paths)}")
    binary = args.binary.resolve()
    counts = Counter()
    failures = incomplete = checked = 0
    for path in paths:
        stats = json.loads(path.with_suffix(".stats.json").read_text(encoding="utf-8"))
        if hashlib.sha256(path.read_bytes()).hexdigest() != stats["sha256"]:
            raise SystemExit(f"checksum mismatch in {path}")
        expected = stats["outcome"]
        if expected not in ("accept", "reject", "either"):
            raise SystemExit(f"unexpected label {expected} in {path}")
        if args.required and expected == "either":
            continue
        checked += 1
        results = [run(binary, mode, path, options) for mode, options in modes.items()]
        for mode, result in zip(modes, results):
            counts[mode, expected, result] += 1
        unfinished = any(r not in ("accept", "reject") for r in results)
        mismatch = len(set(results)) > 1 or (not unfinished and expected not in (results[0], "either"))
        incomplete += unfinished
        failures += mismatch
        if mismatch or unfinished:
            print(path.relative_to(args.tests), expected, *results)
    for keys, n in sorted(counts.items()):
        print(*keys, n)
    if args.required and checked != 186:
        raise SystemExit(f"expected 186 required cases, found {checked}")
    print(f"{checked} inputs, {failures} mismatches, {incomplete} incomplete")
    return int(failures != 0 or incomplete != 0)


if __name__ == "__main__":
    raise SystemExit(main())
