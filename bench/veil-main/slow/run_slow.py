#!/usr/bin/env python3
"""Time the standalone goals of bench/veil-main/slow (mkslow.py) with smgmt and lean-smt on Lean
v4.35 and v4.37, one run at a time, each (goal, tool) --reps times (interleaved: rep 1 of every
(goal, tool), then rep 2, ...). Before every run, waits until no other benchmark runs (see BUSY).

Tools (`lake lean <file> -- -DElab.async=false` in the given workspace; all load the native
`precompileModules` plugins):
  smgmt435   <veil> (Veil main, smgmt v4.35.0 = 64e070e)        <id>.smgmt.lean
  smgmt437   <smgmt> (master)                                      <id>.smgmt.lean
  recon435   <veil> (lean-smt b8633e7)                             <id>.recon.lean
  trust435   <veil>                                                <id>.trust.lean
  recon437   bench/veil/veil (Veil bump-v4.37.0-rc1, lean-smt 78630e3)          <id>.recon.lean
  trust437   bench/veil/veil                                                   <id>.trust.lean

Output: bench-out/veil-main/slow/runs.jsonl (one line per run: tactic ms, theorem ms = tactic +
kernel check, process wall, smgmt's profile from SMT_PROFILE_LOG), logs/ per run.

  python3 bench/veil-main/slow/run_slow.py [--tools smgmt435,...] [--reps 3] [--filter substr]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
OUT = ROOT / "bench-out" / "veil-main" / "slow"
VEIL435 = Path(__import__("os").environ.get("VEIL", str(Path(__file__).resolve().parents[4] / "veil")))
TOOLS = {
    "smgmt435": (VEIL435, "smgmt"),
    "smgmt437": (ROOT, "smgmt"),
    "recon435": (VEIL435, "recon"),
    "trust435": (VEIL435, "trust"),
    "recon437": (ROOT / "bench" / "veil" / "veil", "recon"),
    "trust437": (ROOT / "bench" / "veil" / "veil", "trust"),
}
BUSY = r"[b]road(2)?\.py|[r]un_veil|[b]ench/run\.py|[i]so(_rev)?\.py|veil-main/[r]un\.py"


def busy() -> list[str]:
    p = subprocess.run(["pgrep", "-af", BUSY], capture_output=True, text=True)
    return [l for l in p.stdout.splitlines() if l.strip()]


def others() -> int:
    """Other running Lean / solver processes (between two of our runs, none of ours runs)."""
    p = subprocess.run(["pgrep", "-f", r"[b]in/lean |^cvc5|^z3|[l]ake build"], capture_output=True, text=True)
    return len(p.stdout.split())


def wait_quiet(max_others: int) -> tuple[float, int]:
    """Wait until no other benchmark runs and fewer than `max_others` other Lean/solver processes."""
    waited = 0
    while True:
        b, o = busy(), others()
        if not b and o < max_others:
            return os.getloadavg()[0], o
        if waited % 300 == 0:
            print(f"[wait] busy={len(b)} others={o} load={os.getloadavg()[0]:.1f}", flush=True)
        time.sleep(10)
        waited += 10


def goals(filt: str) -> list[str]:
    ids = sorted(p.name[:-len(".smgmt.lean")] for p in HERE.glob("*.smgmt.lean"))
    return [g for g in ids if not filt or any(f in g for f in filt.split(","))]


def run(gid: str, tool: str, rep: int, timeout: int, tag: str) -> dict:
    cwd, kind = TOOLS[tool]
    f = HERE / f"{gid}.{kind}.lean"
    logd = OUT / f"logs{tag}"
    logd.mkdir(parents=True, exist_ok=True)
    log = logd / f"{gid}.{tool}.{rep}.log"
    prof = logd / f"{gid}.{tool}.{rep}.profile.jsonl"
    prof.unlink(missing_ok=True)
    env = dict(os.environ, SMT_PROFILE_LOG=str(prof))
    load = os.getloadavg()[0]
    t0 = time.monotonic()
    with open(log, "w") as lf:
        p = subprocess.Popen(["lake", "lean", str(f), "--", "-DElab.async=false"], cwd=cwd, env=env,
                             stdout=lf, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, 9)
            p.wait()
            rc = "timeout"
    wall = time.monotonic() - t0
    out = log.read_text(errors="replace")
    m = re.search(r"TIMED_TACTIC (ok|fail) (\d+)", out)
    t0n = re.search(r"TIMED_T0 (\d+)", out)
    t1n = re.search(r"TIMED_T1 (\d+)", out)
    errs = [l for l in out.splitlines() if ": error:" in l]
    r = {"goal": gid, "tool": tool, "rep": rep, "rc": rc, "load1": round(load, 2),
         "ok": bool(m and m.group(1) == "ok" and not errs),
         "tactic_ms": int(m.group(2)) if m else None,
         "thm_ms": (int(t1n.group(1)) - int(t0n.group(1))) // 1000000 if t0n and t1n else None,
         "wall_s": round(wall, 2), "err": errs[0][:300] if errs else ""}
    if prof.exists():
        r["profile"] = [json.loads(l) for l in prof.read_text().splitlines() if l.strip()]
    return r


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tools", default=",".join(TOOLS))
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--filter", default="")
    ap.add_argument("--timeout", type=int, default=180)
    ap.add_argument("--max-others", type=int, default=2)
    ap.add_argument("--tag", default="", help="suffix of the output files (runs<tag>.jsonl)")
    a = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    res = OUT / f"runs{a.tag}.jsonl"
    for rep in range(1, a.reps + 1):
        for gid in goals(a.filter):
            for tool in a.tools.split(","):
                load, oth = wait_quiet(a.max_others)
                r = run(gid, tool, rep, a.timeout, a.tag)
                r["others"] = oth
                with open(res, "a") as h:
                    h.write(json.dumps(r) + "\n")
                print(f"{rep} {tool:9s} {gid[:70]:70s} ok={r['ok']!s:5s} tac={r['tactic_ms']} "
                      f"thm={r['thm_ms']} wall={r['wall_s']} load={load:.1f}", flush=True)


if __name__ == "__main__":
    main()
