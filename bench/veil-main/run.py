#!/usr/bin/env python3
"""Run Veil main's examples (`#check_invariants`) with both `veil.smt.backend`s.

Veil workspace: a sibling `veil` checkout (env VEIL) of branch `smgmt-pr` of https://github.com/verse-lab/veil
(Veil PR #227: adds `veil.smt.backend "smgmt" | "lean-smt"`
and `require smgmt` @ v4.35.0). For every (example, config) this writes a non-module copy of the
example to <out>/gen/<config>/<example>.lean (so that the bench prelude can be inserted) that

  * drops the module annotations (`module`, `public import`, `@[expose] public section`, ...),
  * sets `veil.smt.backend` (`lean-smt` / `smgmt`; for `smgmt` also
    `veil.smt.smgmtCounterexamples false`, so that smgmt is measured alone); Veil itself maps
    `veil.smt.timeout` to `smt.timeout` and passes its cvc5 options. With `--hook` (the first
    integration, before smgmt was a module library): imports `Smgmt.Core` and provides Veil's hook
    `veil_smgmt_call` as `veil_bench_wrap (smgmt)` (logs every call, dumps goals);
  * inserts bench/veil-main/Prelude.lean (timing wrapper, `#veil_bench_dump`),
  * comments out `#model_check` (explicit-state model checking, unrelated to the VCs),
  * dumps the per-VC results after every `#check_invariants` (`#veil_bench_dump`),

then runs it with `lake lean` in the Veil workspace, with a wall-clock limit.

Configs:
  leansmt        Veil as shipped (lean-smt; each file's `veil.smt.trust`, default true = trusted)
  leansmt-recon  lean-smt with `veil.smt.trust false` (lean-smt reconstructs)
  smgmt          `veil.smt.backend "smgmt"` (always reconstructs, kernel-checked)
  smgmt-proof, smgmt-instances  smgmt with `smt.reconstruction` forced (smgmt: the default, `auto`)

Every run also writes smgmt's per-call profile (`SMT_PROFILE_LOG`) to <out>/raw/<config>/<example>.profile.jsonl.

  python3 bench/veil-main/run.py --configs leansmt,smgmt --jobs 4 --threads 4 --veil-timeout 10
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
VEIL = Path(os.environ.get("VEIL", str(Path(__file__).resolve().parents[3] / "veil")))
PRELUDE = HERE / "Prelude.lean"
CONFIGS = ["leansmt", "leansmt-recon", "smgmt", "smgmt-proof", "smgmt-instances"]
CHECK_RE = re.compile(r"^(\s*)(#time\s+)?#check_invariants\b")


def examples(dirs: list[str]) -> list[Path]:
    out = []
    for d in dirs:
        for p in sorted((VEIL / d).rglob("*.lean")):
            if any(CHECK_RE.match(l) for l in p.read_text().splitlines()):
                out.append(p)
    return out


def ex_id(p: Path) -> str:
    return str(p.relative_to(VEIL).with_suffix("")).replace("/", "_")


def transform(src: str, config: str, veil_timeout: int | None, drop_manual: bool = False,
              args_hook: bool = False, wrap: bool = False) -> str:
    out: list[str] = []
    last_import = -1
    skipping = False
    for s in src.splitlines():
        # --drop-manual: comment out `prove_veil_invariant_goal` blocks (manual VC proofs; the
        # block ends at the next non-blank line at column 0), so that the backend must prove them
        if drop_manual and re.match(r"^prove_veil_invariant_goal\b", s):
            skipping = True
        elif skipping and s.strip() and not s[0].isspace():
            skipping = False
        if skipping:
            out.append("-- [veil-bench manual] " + s)
            continue
        if re.match(r"^module\s*$", s):
            continue
        s = re.sub(r"^public (meta )?import ", "import ", s)
        s = re.sub(r"^(private |meta )import ", "import ", s)
        if re.match(r"^@\[expose\] public (meta )?section\s*$", s) or re.match(r"^public (meta )?section\s*$", s):
            continue
        s = re.sub(r"^public (instance|class|def|theorem|abbrev|structure|inductive|opaque|axiom)\b", r"\1", s)
        if re.match(r"^\s*#model_check\b", s):
            s = "-- [veil-bench] " + s
        if config == "leansmt-recon" and re.match(r"^\s*set_option veil\.smt\.trust ", s):
            s = "-- [veil-bench] " + s
        if veil_timeout is not None and re.match(r"^\s*set_option veil\.smt\.timeout ", s):
            s = "-- [veil-bench] " + s
        out.append(s)
        if s.startswith("import "):
            last_import = len(out) - 1
        m = CHECK_RE.match(s)
        if m:
            out.append(m.group(1) + "#veil_bench_dump")
    pre = []
    if config.startswith("smgmt") and args_hook:
        pre.append("import Smgmt.Core")
    pre.append(PRELUDE.read_text())
    if config.startswith("smgmt"):
        pre += ['set_option veil.smt.backend "smgmt"',
                # measure smgmt alone: no lean-smt counterexample query after a failure
                "set_option veil.smt.smgmtCounterexamples false"]
        if config != "smgmt":
            pre.append(f'set_option smt.reconstruction "{config.removeprefix("smgmt-")}"')
        if args_hook:
            pre.append("macro_rules | `(tactic| veil_smgmt_call) => `(tactic| veil_bench_wrap (smgmt))")
    else:
        pre.append('set_option veil.smt.backend "lean-smt"')
    if config == "leansmt-recon":
        pre.append("set_option veil.smt.trust false")
    if wrap:
        # (for repros: when the wrapped call fails, Lean falls back to Veil's own elaborator of
        # `veil_smt`, which runs the backend a second time; do not use these times)
        pre.append("macro_rules | `(tactic| veil_smt) => `(tactic| veil_bench_wrap (veil_bench_stock_smt))")
    if veil_timeout is not None:
        pre.append(f"set_option veil.smt.timeout {veil_timeout}")
    # `import Smgmt.Core` must go with the imports; the rest after them
    imp = [p for p in pre if p.startswith("import ")]
    rest = [p for p in pre if not p.startswith("import ")]
    out[last_import + 1:last_import + 1] = imp + rest
    return "\n".join(out) + "\n"


def run_one(ex: Path, config: str, args) -> None:
    eid = ex_id(ex)
    out = Path(args.out)
    gen = out / "gen" / config / f"{eid}.lean"
    gen.parent.mkdir(parents=True, exist_ok=True)
    gen.write_text(transform(ex.read_text(), config, args.veil_timeout, args.drop_manual, args.hook, args.wrap))
    od = out / "raw" / config
    od.mkdir(parents=True, exist_ok=True)
    vcs, calls, log = od / f"{eid}.vcs.jsonl", od / f"{eid}.calls.jsonl", od / f"{eid}.log"
    for f in (vcs, calls):
        f.unlink(missing_ok=True)
    prof = od / f"{eid}.profile.jsonl"
    prof.unlink(missing_ok=True)
    env = dict(os.environ, VEIL_BENCH_OUT=str(vcs), VEIL_BENCH_LOG=str(calls),
               LEAN_NUM_THREADS=str(args.threads), SMT_PROFILE_LOG=str(prof))
    if args.goals:
        env["VEIL_BENCH_GOALS"] = str(od / "goals" / eid)
    if args.only:
        only = od / f"{eid}.only.txt"
        only.write_text("\n".join(args.sel.get(eid, [])) + "\n")
        env["VEIL_BENCH_ONLY"] = str(only)
    t0 = time.monotonic()
    with open(log, "w") as lf:
        lf.write(f"[veil-bench] config={config} veil_timeout={args.veil_timeout} "
                 f"threads={args.threads} only={args.only} drop_manual={args.drop_manual}\n")
        lf.flush()
        p = subprocess.Popen(["lake", "lean", str(gen)], cwd=VEIL, env=env, stdout=lf,
                             stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = p.wait(timeout=args.file_timeout)
            status = "ok" if rc == 0 else f"exit{rc}"
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, 9)
            p.wait()
            status = "timeout"
    wall = time.monotonic() - t0
    with open(log, "a") as lf:
        lf.write(f"\n[veil-bench] status={status} wall={wall:.2f}s\n")
    print(f"{config:14s} {eid:50s} {status:8s} {wall:8.1f}s", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--configs", default="leansmt,smgmt")
    ap.add_argument("--dirs", default="Examples", help="comma-separated dirs of the Veil workspace")
    ap.add_argument("--filter", default="", help="comma-separated substrings of example ids")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--threads", type=int, default=4, help="LEAN_NUM_THREADS = Veil's dischargers")
    ap.add_argument("--veil-timeout", type=int, default=None, help="veil.smt.timeout (s)")
    ap.add_argument("--goals", action="store_true", help="dump the goals of wrapped calls")
    ap.add_argument("--only", default="", help="file of `<example> <vc>` lines")
    ap.add_argument("--out", default=str(ROOT / "bench-out" / "veil-main"))
    ap.add_argument("--file-timeout", type=int, default=3600)
    ap.add_argument("--drop-manual", action="store_true",
                    help="comment out `prove_veil_invariant_goal` blocks (manual VC proofs)")
    ap.add_argument("--hook", action="store_true",
                    help="the first integration (Veil commit with the `veil_smgmt_call` hook, smgmt "
                    "e3bb2d0, not a module library): provide the hook as `veil_bench_wrap (smgmt)`, "
                    "which also logs every call and dumps its goal (--goals)")
    ap.add_argument("--wrap", action="store_true",
                    help="route `veil_smt` through `veil_bench_wrap` (call log, --goals, --only); "
                    "a failed call then runs twice (for repros, not for times)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    args.out = str(Path(args.out).resolve())
    exs = examples(args.dirs.split(","))
    if args.only:
        sel = [l.split("#")[0].split() for l in Path(args.only).read_text().splitlines()]
        args.sel = {}
        for x in sel:
            if x:
                args.sel.setdefault(x[0], []).append(x[1])
        exs = [e for e in exs if ex_id(e) in args.sel]
    if args.filter:
        keys = args.filter.split(",")
        exs = [e for e in exs if any(k in ex_id(e) for k in keys)]
    if args.list:
        for e in exs:
            print(ex_id(e))
        return
    configs = args.configs.split(",")
    for c in configs:
        assert c in CONFIGS, c
    if args.dry_run:
        for c in configs:
            for e in exs:
                g = Path(args.out) / "gen" / c / f"{ex_id(e)}.lean"
                g.parent.mkdir(parents=True, exist_ok=True)
                g.write_text(transform(e.read_text(), c, args.veil_timeout, args.drop_manual, args.hook, args.wrap))
        return
    work = [(e, c) for e in exs for c in configs]
    work.sort(key=lambda w: -w[0].stat().st_size)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda w: run_one(w[0], w[1], args), work))


if __name__ == "__main__":
    main()
