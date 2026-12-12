#!/usr/bin/env python3
"""Run Veil's examples (`#check_invariants`) with different VC dischargers.

Setup first: bench/veil/setup.sh. For every (example, config) this generates a non-module copy of
the example under bench/veil/veil/VeilBenchGen/<config>/ that

  * imports `VeilBench` (bench/veil/VeilBench.lean: Veil + the snapshot of our library),
  * routes `veil_smt` -- Veil's call of lean-smt, the final step of every invariant VC (also after
    the case splits of the TR-style fallback) -- through `veil_bench_wrap (<discharge tactic>)`,
    which times every call; `sat trace`/`unsat trace` queries always keep Veil's own `veil_smt`,
  * sets the config's options, and
  * dumps the per-VC results after `#check_invariants` (`#veil_bench_dump`),

then runs it with `lake lean` (which loads the native code of lean-cvc5) and a wall-clock limit.
`#model_check` commands (explicit-state model checking, which compiles C code and has nothing to
do with the VCs) are commented out. Each file's `veil.solver` setting is kept.

Configs:
  stock          Veil as shipped: each file's own `veil.smt.trust` setting (default true),
                 discharge with Veil's `veil_smt` (lean-smt, as Veil calls it).
  leansmt-trust  lean-smt, `veil.smt.trust true` (Veil's default mode) in every file
  leansmt-recon  lean-smt, `veil.smt.trust false` (lean-smt reconstructs proofs)
  ours           our `smt` (keyword `smgmt` here), reconstructing; `veil.smt.trust false`
  ours-trust     our `smt` with `smt.trust true` (no reconstruction, axiom `Smgmt.smtTrusted`)
  none           discharge with `sorry`: the cost of Veil's VC generation/preprocessing alone
  ours-distinct, ours-trust-distinct
                 (experiment) ours / ours-trust after unfolding lean-smt's `distinctN` facts
  ours-auto      = ours (a second name, to compare two library versions in one interleaved run:
                 give it its own workspace, `--workspace ours-auto=<copy of bench/veil/veil>`)

`--veil <dir>` runs every config in another copy of the workspace (`VEIL=<dir> setup.sh snapshot`),
`--workspace <config>=<dir>` (repeatable) one config.

For `ours*`, `--cvc5-args` (default: the options Veil and lean-smt give cvc5) are added to our own
cvc5 options with `set_option smt.solverArgs "…"` in the generated prelude (every solver call of the
tactic: main query, ground check, re-ask). `--cvc5-wrapper` instead runs cvc5 through
bench/veil/cvc5-args.sh (as `SMT_CVC5_PATH`), which adds them in front of our options (the old way;
equivalent, as none of the options overlap).

  python3 bench/veil/run_veil.py --configs stock,ours --jobs 4 --workers 1
  python3 bench/veil/run_veil.py --mini            # bench/veil/mini_vcs.txt, 10 s, see mini.sh
  python3 bench/veil/run_veil.py --interleave ...  # fair comparison: example-major work order, the
                                                   # configs of an example back to back (shuffled)
Outputs (<out>/<config>/<example>.{vcs,calls}.jsonl + .log, default bench-out/veil/raw) are
parsed by bench/veil/report.py.
"""
from __future__ import annotations

import argparse
import os
import random
import re
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
VEIL = HERE / "veil"
GEN = VEIL / "VeilBenchGen"
LIBCXX = HERE / "deps/libcxx/usr/lib/llvm-21/include/c++/v1"
MINI = HERE / "mini_vcs.txt"

CONFIGS = ["stock", "leansmt-trust", "leansmt-recon", "ours", "ours-trust", "none",
           "ours-distinct", "ours-trust-distinct", "ours-auto"]
# experiment: unfold lean-smt's `distinctN [c₁, …]` (Veil's enum distinctness axioms, which
# lean-smt translates to SMT `distinct` and which are opaque to us) before our tactic
UNFOLD_DISTINCT = ("(try simp only [distinctN_cons, VeilBench.distinctN_nil', List.forall_mem_cons, "
                   "List.not_mem_nil, false_implies, implies_true, and_true, true_and] at *); ")
CHECK_RE = re.compile(r"^(\s*)(#time\s+)?#check_invariants\b")
# what Veil passes (Veil/Frontend/DSL/Tactic.lean: finite-model-find = veil.smt.finiteModelFind,
# default true and set by no example; nl-ext-tplanes; enum-inst-interleave) plus lean-smt's own
# defaults (Smt/Reconstruct.lean: simplification none, enum-inst, enum-inst-interleave,
# cegqi-midpoint). We pass `--enum-inst` ourselves.
VEIL_CVC5_ARGS = ("--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint "
                  "--simplification=none")


def workspace(config: str, args) -> Path:
    return args.ws.get(config, VEIL)


def examples() -> list[Path]:
    """Examples with an active `#check_invariants` command."""
    out = []
    for p in sorted((VEIL / "Examples").rglob("*.lean")):
        if any(CHECK_RE.match(l) for l in p.read_text().splitlines()):
            out.append(p)
    return out


def ex_id(p: Path) -> str:
    return str(p.relative_to(VEIL / "Examples").with_suffix("")).replace("/", "_")


def prelude(config: str, smt_timeout: int, solver_args: str | None = None) -> list[str]:
    if config == "stock":
        inner, opts = "veil_bench_stock_smt", []
    elif config == "leansmt-trust":
        inner, opts = "veil_bench_stock_smt", ["set_option veil.smt.trust true"]
    elif config == "leansmt-recon":
        inner, opts = "veil_bench_stock_smt", ["set_option veil.smt.trust false"]
    elif config in ("ours", "ours-auto"):
        inner = "smgmt"
        opts = ["set_option veil.smt.trust false", f"set_option smt.timeout {smt_timeout}"]
    elif config == "ours-trust":
        inner = "smgmt"
        opts = ["set_option veil.smt.trust false", f"set_option smt.timeout {smt_timeout}",
                "set_option smt.trust true"]
    elif config in ("ours-distinct", "ours-trust-distinct"):
        inner = UNFOLD_DISTINCT + "smgmt"
        opts = ["set_option veil.smt.trust false", f"set_option smt.timeout {smt_timeout}"]
        if config == "ours-trust-distinct":
            opts.append("set_option smt.trust true")
    elif config == "none":
        inner, opts = "sorry", ["set_option veil.smt.trust false"]
    else:
        raise ValueError(config)
    if config.startswith("ours") and solver_args:
        opts.append(f'set_option smt.solverArgs "{solver_args}"')
    return opts + [f"macro_rules | `(tactic| veil_smt) => `(tactic| veil_bench_wrap ({inner}))"]


def transform(src: str, config: str, smt_timeout: int, veil_timeout: int | None,
              solver_args: str | None = None) -> str:
    out: list[str] = []
    last_import = -1
    for l in src.splitlines():
        s = l
        if re.match(r"^module\s*$", s):
            continue
        s = re.sub(r"^public (meta )?import ", "import ", s)
        s = re.sub(r"^private import ", "import ", s)
        if re.match(r"^@\[expose\] public section\s*$", s):
            continue
        s = re.sub(r"^public (instance|class|def|theorem|abbrev|structure)\b", r"\1", s)
        if re.match(r"^\s*#model_check\b", s):
            s = "-- [veil-bench] " + s
        if config != "stock" and re.match(r"^\s*set_option veil\.smt\.trust ", s):
            s = "-- [veil-bench] " + s
        if veil_timeout is not None and re.match(r"^\s*set_option veil\.smt\.timeout ", s):
            s = "-- [veil-bench] " + s
        out.append(s)
        if s.startswith("import "):
            last_import = len(out) - 1
        if CHECK_RE.match(s):
            out.append(CHECK_RE.match(s).group(1) + "#veil_bench_dump")
    pre = ["import VeilBench"] + prelude(config, smt_timeout, solver_args)
    if veil_timeout is not None:
        pre.append(f"set_option veil.smt.timeout {veil_timeout}")
    out[last_import + 1:last_import + 1] = pre
    return "\n".join(out) + "\n"


def loadavg() -> str:
    return " ".join(Path("/proc/loadavg").read_text().split()[:3])


_LOAD_LOCK = threading.Lock()


def log_load(args, eid: str, config: str, event: str, load: str) -> None:
    """One line per run start/end in <out>/load.tsv: time, event, example, config, 1/5/15-min load."""
    with _LOAD_LOCK, open(Path(args.out) / "load.tsv", "a") as f:
        f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%S')}\t{event}\t{eid}\t{config}\t{load}\n")


def run_one(ex: Path, config: str, args) -> tuple[str, str, str, float]:
    eid = ex_id(ex)
    veil = workspace(config, args)
    gen_dir = veil / "VeilBenchGen" / config.replace("-", "_")
    gen_dir.mkdir(parents=True, exist_ok=True)
    gen = gen_dir / f"{eid}.lean"
    gen.write_text(transform(ex.read_text(), config, args.smt_timeout, args.veil_timeout,
                             None if args.cvc5_wrapper else args.cvc5_args))
    od = Path(args.out) / config
    od.mkdir(parents=True, exist_ok=True)
    vcs, calls, log = od / f"{eid}.vcs.jsonl", od / f"{eid}.calls.jsonl", od / f"{eid}.log"
    for f in (vcs, calls):
        f.unlink(missing_ok=True)
    env = dict(os.environ, VEIL_BENCH_OUT=str(vcs), VEIL_BENCH_LOG=str(calls),
               VEIL_BENCH_WORKERS=str(args.workers), CPLUS_INCLUDE_PATH=str(LIBCXX))
    if config.startswith("ours") and args.cvc5_wrapper:
        env["SMT_CVC5_PATH"] = str(HERE / "cvc5-args.sh")
        env["VEIL_BENCH_CVC5_ARGS"] = args.cvc5_args
    if args.goals:
        env["VEIL_BENCH_GOALS"] = str(od / args.goals / eid)
    if args.only:
        only = od / f"{eid}.only.txt"
        only.write_text("\n".join(args.sel.get(eid, [])) + "\n")
        env["VEIL_BENCH_ONLY"] = str(only)
    load0 = loadavg()
    log_load(args, eid, config, "start", load0)
    t0 = time.monotonic()
    with open(log, "w") as lf:
        ca = args.cvc5_args if config.startswith("ours") else ""
        lf.write(f"[veil-bench] config={config} cvc5_args={ca!r} "
                 f"via={'wrapper' if args.cvc5_wrapper else 'smt.solverArgs'} "
                 f"smt_timeout={args.smt_timeout} veil_timeout={args.veil_timeout} "
                 f"workers={args.workers} only={args.only} load_start={load0!r}\n")
        lf.flush()
        lf.write(f"[veil-bench] workspace={veil}\n")
        lf.flush()
        p = subprocess.Popen(["lake", "lean", str(gen.relative_to(veil))], cwd=veil,
                             env=env, stdout=lf, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = p.wait(timeout=args.file_timeout)
            status = "ok" if rc == 0 else f"exit{rc}"
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, 9)
            p.wait()
            status = "timeout"
    wall = time.monotonic() - t0
    load1 = loadavg()
    log_load(args, eid, config, "end", load1)
    with open(log, "a") as lf:
        lf.write(f"\n[veil-bench] status={status} wall={wall:.2f}s load_end={load1!r}\n")
    print(f"{config:14s} {eid:40s} {status:8s} {wall:8.1f}s  load {load0} -> {load1}", flush=True)
    return eid, config, status, wall


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--configs", default="stock,leansmt-trust,leansmt-recon,ours,ours-trust,none")
    ap.add_argument("--filter", default="", help="comma-separated substrings of example ids")
    ap.add_argument("--jobs", type=int, default=4, help="example files run in parallel")
    ap.add_argument("--workers", type=int, default=1, help="Veil's concurrent dischargers per file")
    ap.add_argument("--smt-timeout", type=int, default=None,
                    help="our solver timeout (s); default 60 (Veil's), 10 with --mini")
    ap.add_argument("--veil-timeout", type=int, default=None,
                    help="set veil.smt.timeout (lean-smt's limit, s); default: Veil's (60)")
    ap.add_argument("--cvc5-args", default=VEIL_CVC5_ARGS, help="extra cvc5 options for ours*")
    ap.add_argument("--cvc5-wrapper", action="store_true", help="pass --cvc5-args through "
                    "bench/veil/cvc5-args.sh (SMT_CVC5_PATH) instead of `smt.solverArgs`")
    ap.add_argument("--goals", default="", help="directory: dump every wrapped goal there "
                    "(VEIL_BENCH_GOALS, <out>/<config>/<goals>/<example>/<discharger>.lean), for repros")
    ap.add_argument("--only", default="", help="file of `<example> <vc>` lines: run only these VCs "
                    "through the discharger (the others get `sorry`)")
    ap.add_argument("--mini", action="store_true",
                    help=f"= --only {MINI.name} (its examples only), and by default --smt-timeout 10 "
                    "--veil-timeout 10")
    ap.add_argument("--out", default=str(ROOT / "bench-out" / "veil" / "raw"))
    ap.add_argument("--file-timeout", type=int, default=3600)
    ap.add_argument("--interleave", action="store_true",
                    help="example-major work order: all configs of an example back to back (in a "
                    "random order per example, see --seed), so load affects every config alike; "
                    "default: config-major")
    ap.add_argument("--seed", type=int, default=0, help="seed of the --interleave config order")
    ap.add_argument("--veil", default=None, help="the Veil workspace of every config (default bench/veil/veil)")
    ap.add_argument("--workspace", action="append", default=[], metavar="CONFIG=DIR",
                    help="the Veil workspace of one config (e.g. another library version)")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--list", action="store_true")
    args = ap.parse_args()
    global VEIL, GEN
    if args.veil:
        VEIL = Path(args.veil).resolve()
        GEN = VEIL / "VeilBenchGen"
    args.ws = {c: Path(d).resolve() for c, d in (w.split("=", 1) for w in args.workspace)}
    args.out = str(Path(args.out).resolve())   # the Lean processes run in bench/veil/veil
    if args.mini:
        args.only = args.only or str(MINI)
        args.smt_timeout = args.smt_timeout or 10
        args.veil_timeout = args.veil_timeout or 10
    args.smt_timeout = args.smt_timeout or 60
    exs = examples()
    if args.only:
        # `<example> <vc>  # comment` lines
        sel = [l.split("#")[0].split() for l in Path(args.only).read_text().splitlines()]
        sel = [x for x in sel if x]
        args.sel = {}
        for e, v in sel:
            args.sel.setdefault(e, []).append(v)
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
                d = workspace(c, args) / "VeilBenchGen" / c.replace("-", "_")
                d.mkdir(parents=True, exist_ok=True)
                (d / f"{ex_id(e)}.lean").write_text(
                    transform(e.read_text(), c, args.smt_timeout, args.veil_timeout,
                              None if args.cvc5_wrapper else args.cvc5_args))
        return
    # longest files first (rough proxy: size), so the pool drains evenly
    if args.interleave:
        rng = random.Random(args.seed)
        work = []
        for e in sorted(exs, key=lambda e: -e.stat().st_size):
            cs = list(configs)
            rng.shuffle(cs)
            work.extend((e, c) for c in cs)
    else:
        work = [(e, c) for c in configs for e in exs]
        work.sort(key=lambda w: -w[0].stat().st_size)
    Path(args.out).mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda w: run_one(w[0], w[1], args), work))


if __name__ == "__main__":
    main()
