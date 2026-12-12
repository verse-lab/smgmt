#!/usr/bin/env python3
"""Triage of ours' failures on Veil: standalone repros with traces, run, classified.

  1. dump the goals of the failing VCs (only those reach the solver; the others get `sorry`):
       python3 bench/veil/run_veil.py --configs ours --only <fails.txt> --goals goals \\
           --smt-timeout 10 --veil-timeout 10 --out <raw>
  2. python3 bench/veil/triage.py make --goals <raw>/ours/goals --only <fails.txt> --dir <dir>
     (bench/veil/mkrepro.py on each VC's primary goal `<vc>_0_WP` (else its first dumped goal),
     with traces, Veil's cvc5 options, `smt.timeout 10`)
  3. python3 bench/veil/triage.py run --dir <dir> [--jobs 4] [--timeout 900] [--trust]
     (`lake env lean` on each; `<name>.log` next to it; `--trust`: also `smt.trust true`)
  4. python3 bench/veil/triage.py classify --dir <dir> [--csv out.csv]

Classes (first that applies; trace lines of the *last* attempt matter less than any):
  proved-standalone   the repro is proved outside Veil (harness/environment difference)
  error               elaboration error in the repro, or an exception other than the ones below
  solver-sat          cvc5 says `sat` (facts dropped by the translation, or incomplete encoding)
  solver-timeout      cvc5 `unknown` at the time limit, in every attempt
  solver-unknown      cvc5 `unknown` before the time limit (gave up, e.g. finite model finding)
  recon-skolem        unsat; instances with solver skolems (`@quantifiers_skolemize_…`) dropped
  recon-unmapped      unsat; instances that could not be mapped back to Lean terms
  recon-noinst        unsat; a quantified core fact without any reported instance
  recon-replay-timeout unsat; all instances replayed, a `grind` stage hit `smt.reconstructTimeout`
  recon-grind         unsat; all instances replayed, `grind` fails
  lean-timeout        the Lean process ran out of wall-clock time
"""
from __future__ import annotations

import argparse
import csv
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def read_only(p: str) -> list[tuple[str, str]]:
    return [tuple(l.split()[:2]) for l in Path(p).read_text().splitlines()
            if l.strip() and not l.startswith("#")]


def cmd_make(a) -> None:
    out = Path(a.dir)
    out.mkdir(parents=True, exist_ok=True)
    missing = []
    for ex, vc in read_only(a.only):
        gd = Path(a.goals) / ex
        cands = [gd / f"{vc}_0_WP.lean", gd / f"{vc}_0_TR.lean", gd / f"{vc}_tr_0_TR.lean"]
        cands += sorted(gd.glob(f"{vc}_*.lean")) if gd.is_dir() else []
        src = next((c for c in cands if c.exists()), None)
        if src is None:
            missing.append((ex, vc))
            continue
        dst = out / f"{ex}__{vc}.lean"
        args = [sys.executable, str(HERE / "mkrepro.py"), str(src), str(dst),
                f"Veil {ex}, VC {vc}: ours fails (full 10 s run).",
                "--timeout", str(a.timeout), "--veil-args"]
        if not a.no_trace:
            args.append("--trace")
        r = subprocess.run(args, capture_output=True, text=True)
        if r.returncode != 0 or r.stdout.strip():
            print(f"{ex} {vc}: {r.stdout.strip()} {r.stderr.strip()[-300:]}")
    for ex, vc in missing:
        print(f"no goal dumped: {ex} {vc}")


def run_one(f: Path, timeout: int, trust: bool) -> None:
    src = f
    if trust:
        src = f.with_name(f.stem + ".trust.lean.tmp")
        src.write_text(f.read_text().replace("set_option smt.timeout", "set_option smt.trust true in\nset_option smt.timeout", 1))
    log = f.with_suffix(".trust.log" if trust else ".log")
    import time
    t0 = time.monotonic()
    try:
        r = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True,
                           text=True, timeout=timeout)
        txt, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        txt, rc = ((e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes)
                   else (e.stdout or "")), "timeout"
    wall = time.monotonic() - t0
    log.write_text(txt + f"\n[triage] rc={rc} wall={wall:.1f}s\n")
    if trust:
        src.unlink(missing_ok=True)
    print(f"{f.stem:70s} rc={rc} {wall:.1f}s", flush=True)


def cmd_run(a) -> None:
    fs = sorted(Path(a.dir).glob("*.lean"))
    if a.filter:
        fs = [f for f in fs if a.filter in f.name]
    with ThreadPoolExecutor(a.jobs) as pool:
        list(pool.map(lambda f: run_one(f, a.timeout, a.trust), fs))


def features(txt: str) -> dict:
    solver = re.findall(r"\[smgmt\] solver(?: \(no quantifier rewriting\))?: (\w+)", txt)
    limits = re.findall(r"solver \((\d+)ms limit\): (\d+)ms", txt)
    prof = re.search(r"\[smgmt\.profile\] total (\d+)ms", txt)
    return {
        "solver": solver,
        "full_timeout": any(int(t) >= 0.95 * int(l) for l, t in limits if int(l) >= 1000),
        "skolem": len(re.findall(r"solver-internal symbol", txt)),
        "cannot_normalise": len(re.findall(r"cannot normalise", txt)),
        "unmapped": len(re.findall(r"could not map back instance", txt)),
        "interrupted": len(re.findall(r"interrupted after \d+ms", txt)),
        "replayed": [int(x) for x in re.findall(r"replaying (\d+) instances", txt)],
        "dropped_facts": len(re.findall(r"\[smgmt\] dropping ", txt)),
        "normalized": "normalize:" in txt,
        "gc": re.findall(r"\[smgmt\] ground check of the instances: (\w+)", txt),
        "total_ms": int(prof.group(1)) if prof else None,
        "proved": bool(re.search(r"\[smgmt\] reconstructed with", txt)) or
        ("error:" not in txt and "rc=0" in txt),
        "errors": re.findall(r"error: (.*)", txt),
        "rc": m.groups() if (m := re.search(r"\[triage\] rc=(\S+) wall=([\d.]+)s", txt))
        else (None, None),
    }


def classify(ft: dict, txt: str) -> str:
    rc, _ = ft["rc"]
    if rc == "timeout":
        return "lean-timeout"
    if rc == "0" and not ft["errors"]:
        return "proved-standalone"
    errs = " ".join(ft["errors"])
    if "smt:" not in errs:
        return "error"
    if "unsat" not in ft["solver"]:
        if "sat" in ft["solver"]:
            return "solver-sat"
        return "solver-timeout" if ft["full_timeout"] else "solver-unknown"
    if ft["skolem"]:
        return "recon-skolem"
    if ft["unmapped"]:
        return "recon-unmapped"
    if "solver proved the goal" in errs and re.search(r"replaying 0 instances", txt) and \
            not re.search(r"instance of ", txt):
        return "recon-noinst"
    if ft["interrupted"]:
        return "recon-replay-timeout"
    return "recon-grind"


def cmd_classify(a) -> None:
    rows = []
    for log in sorted(Path(a.dir).glob("*.log" if not a.trust else "*.trust.log")):
        if not a.trust and log.name.endswith(".trust.log"):
            continue
        txt = log.read_text(errors="replace")
        ft = features(txt)
        name = log.name.split(".")[0]
        ex, vc = name.split("__", 1)
        rows.append({"example": ex, "vc": vc, "class": classify(ft, txt),
                     "solver": "/".join(ft["solver"]), "gc": "/".join(ft["gc"]),
                     "skolem": ft["skolem"], "unmapped": ft["unmapped"],
                     "interrupted": ft["interrupted"], "replayed": "/".join(map(str, ft["replayed"])),
                     "dropped_facts": ft["dropped_facts"], "cannot_normalise": ft["cannot_normalise"], "total_ms": ft["total_ms"],
                     "wall": ft["rc"][1], "error": (ft["errors"] or [""])[0][:200]})
    if a.csv:
        with open(a.csv, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
    from collections import Counter
    for k, v in Counter(r["class"] for r in rows).most_common():
        print(f"{v:4d} {k}")


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make")
    m.add_argument("--goals", required=True)
    m.add_argument("--only", required=True)
    m.add_argument("--dir", required=True)
    m.add_argument("--timeout", type=int, default=10)
    m.add_argument("--no-trace", action="store_true")
    r = sub.add_parser("run")
    r.add_argument("--dir", required=True)
    r.add_argument("--jobs", type=int, default=4)
    r.add_argument("--timeout", type=int, default=900)
    r.add_argument("--filter", default="")
    r.add_argument("--trust", action="store_true")
    c = sub.add_parser("classify")
    c.add_argument("--dir", required=True)
    c.add_argument("--csv", default="")
    c.add_argument("--trust", action="store_true")
    a = ap.parse_args()
    {"make": cmd_make, "run": cmd_run, "classify": cmd_classify}[a.cmd](a)


if __name__ == "__main__":
    main()
