#!/usr/bin/env python3
"""Benchmark harness: ours (`smt`, Smgmt) vs. core `grind` vs. lean-smt vs. lean-auto.

Problems live in bench/problems.lean (marker format documented at the top of that file).
For every (problem, tool) one Lean file is generated and run with a wall-clock timeout.

  python3 bench/run.py                         # all tools, --mode hints
  python3 bench/run.py --tools grind,leansmt --filter 'lia_*,list_*' --timeout 10 --jobs 8
  python3 bench/run.py --mode default          # ours/grind: only definition hints
  python3 bench/run.py --dry-run --tools ours  # only generate files
  python3 bench/run.py --elab-check            # statements elaborate (with sorry) on both toolchains
  python3 bench/run.py --tools ours,ours-trust --interleave   # paired timing (same load)

Tools (`--tools`, default ours,grind,leansmt): ours, grind, leansmt (reconstructing), and
  ours-trust, leansmt-trust, auto-z3-trust, auto-cvc5-trust (trust the SMT solver: no proof
  reconstruction, the goal is closed by an axiom) and auto-duper (lean-auto + Duper, which
  reconstructs). lean-auto/Duper run in the sub-project bench/leanauto (Lean v4.36.0).
  ours-proof, ours-instances: ours with `smt.reconstruction` forced (ours itself: `auto`).

Success rule: exit code 0, no `error:` message and, for the classic tools, no "declaration uses
'sorry'" warning. Tools with `trust_axioms` (all trust tools, and auto-duper) instead get
`#print axioms bench_<id>` appended and are judged on the axioms the theorem really uses: `sorryAx`
is a failure unless it is that tool's documented trust axiom (lean-smt `+trust` closes the goal
with `admit`, i.e. `sorryAx`); then the generated file must not contain `sorry` itself, and error
recovery (which is the other source of `sorryAx`) always comes with an `error:` message. The trust
axioms are `Smgmt.smtTrusted` (ours-trust), `sorryAx` (leansmt-trust), `autoSMTSorry` (auto-*-trust).
This also covers preambles that `set_option warn.sorry false`.

Outputs: bench-out/results.csv and bench-out/summary.md (relative to the project root,
override with --out). Reported times are wall-clock minus a per-tool import-only baseline;
the process is killed after baseline + --timeout seconds. The wall clock stops at the end of the
file's last command (every file, the baseline included, ends with an `#eval` that prints
`IO.monoNanosNow`), not at the process exit: tearing down a Lean process's address space takes
~80 ms of kernel time after `exit_group`, or nothing when the kernel happens to do it in a worker
thread (the per-process futex hash of Linux 6.16+: if the process exits within ~10-20 ms of a
resize of that hash, i.e. of starting its 6th or 10th thread for the first time, the last
reference to the address space is dropped from an RCU callback, in a kworker). Which of the two
happens is a matter of timing per process, not of the proof.
"""
from __future__ import annotations

import argparse
import csv
import fnmatch
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent          # project root
BENCH = ROOT / "bench"
LEANSMT = BENCH / "leansmt"
LEANAUTO = BENCH / "leanauto"
PROBLEMS = BENCH / "problems.lean"


def toolchain_lean(version: str) -> list[str]:
    """Command for plain `lean` of a given elan toolchain (no lake)."""
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    p = elan_home / "toolchains" / f"leanprover--lean4---{version}" / "bin" / "lean"
    if p.exists():
        return [str(p)]
    return ["elan", "run", f"leanprover/lean4:{version}", "lean"]


# --------------------------------------------------------------------------- tool templates
# The ONE place where the per-tool invocation is defined.
#   header  : file prelude (imports)
#   tactic  : function (lemma_hints, def_hints, mode) -> tactic text
#   gen_dir : where generated files go;  cwd/cmd: how to run a file (path relative to cwd)


def _list(xs: list[str]) -> str:
    return ", ".join(xs)


def _ours_tactic(lemmas: list[str], defs: list[str], mode: str) -> str:
    hs = defs + lemmas if mode == "hints" else defs
    return f"smt [{_list(hs)}]" if hs else "smt"


def _grind_tactic(lemmas: list[str], defs: list[str], mode: str) -> str:
    hs = defs + lemmas if mode == "hints" else defs
    return f"grind [{_list(hs)}]" if hs else "grind"


def _leansmt_tactic(lemmas: list[str], defs: list[str], mode: str) -> str:
    # lean-smt has no lemma DB: always pass hints. `*` = all local Prop hypotheses
    # (without it lean-smt ignores the context). A definition name expands to its eq lemmas.
    return f"smt +mono [{_list(['*'] + defs + lemmas)}]"


def _leansmt_trust_tactic(lemmas: list[str], defs: list[str], mode: str) -> str:
    # `+trust`: lean-smt closes the goal with `admit` (sorryAx) when cvc5 says unsat
    return f"smt +mono +trust [{_list(['*'] + defs + lemmas)}]"


def _auto_tactic(lemmas: list[str], defs: list[str], mode: str) -> str:
    # lean-auto has no lemma DB: always pass hints (like lean-smt). `auto_bench` (bench/leanauto,
    # LeanAutoBench/Hints.lean) = `auto [*, lemmas] d[definitions]`, sorting the names itself.
    hs = list(dict.fromkeys(defs + lemmas))
    return f"auto_bench [{_list(hs)}]" if hs else "auto_bench"


# Duper's portfolio splits maxHeartbeats among its 3 instances; with the harness's default
# `maxHeartbeats 0` (unlimited) the first instance would get all the time. So auto-duper gets
# maxHeartbeats = this rate × --timeout (about 24k heartbeats/s were measured on lean-auto's
# preprocessing), i.e. the portfolio's instances share the wall-clock budget.
DUPER_HEARTBEATS_PER_S = 20_000


# lean-auto options as in lean-auto's own evaluation (Auto/EvaluateAuto/AutoConfig.lean, TestAuto)
_AUTO_COMMON = ('set_option auto.mono.ignoreNonQuasiHigherOrder true\n')


def _auto_smt_header(solver: str) -> str:
    return ("import LeanAutoBench.Hints\n" + _AUTO_COMMON +
            "set_option auto.native false\nset_option auto.tptp false\nset_option auto.smt true\n"
            f'set_option auto.smt.solver.name "{solver}"\nset_option auto.smt.trust true\n'
            # solver limit: effectively none, the harness's wall clock limits
            'set_option auto.smt.timeout 3600\nset_option auto.mono.mode "fol"\n')


_AUTO_DUPER_HEADER = ("import LeanAutoBench\n" + _AUTO_COMMON +
                      "set_option auto.smt false\nset_option auto.tptp false\nset_option auto.native true\n"
                      'set_option auto.mono.mode "hol"\n')


@dataclass
class Tool:
    name: str
    header: str
    tactic: object
    gen_dir: Path
    cwd: Path
    cmd: object  # function(relpath) -> argv
    # None: classic success rule. Otherwise: `#print axioms` is checked; these axioms are the
    # tool's documented trust axioms (`sorryAx` is rejected unless listed here). See the docstring.
    trust_axioms: tuple | None = None
    # if set and --heartbeats is 0: maxHeartbeats = heartbeats_per_s × --timeout
    heartbeats_per_s: int | None = None


TOOLS: dict[str, Tool] = {
    # `lake lean` (not `lake env lean`): loads the native code of the precompiled library
    # (`precompileModules`), as `lake build` and the editor do; `lake env lean` interprets it
    "ours": Tool(
        "ours", "import Smgmt\n", _ours_tactic, ROOT / "Bench" / "Gen", ROOT,
        lambda f: ["lake", "lean", f]),
    "grind": Tool(
        "grind", "", _grind_tactic, ROOT / "Bench" / "Gen", ROOT,
        lambda f: toolchain_lean("v4.37.0-rc1") + [f]),          # core only, no lake
    "leansmt": Tool(
        "leansmt", "import Smt\n", _leansmt_tactic, LEANSMT / "LeanSmtBench" / "Gen", LEANSMT,
        lambda f: ["lake", "lean", f]),                           # cvc5 FFI needs `lake lean`
    # ---- no reconstruction: trust the solver (see the docstring for the success rule)
    "ours-trust": Tool(
        "ours-trust", "import Smgmt\nset_option smt.trust true\n", _ours_tactic, ROOT / "Bench" / "Gen",
        ROOT, lambda f: ["lake", "lean", f], trust_axioms=("Smgmt.smtTrusted",)),
    "leansmt-trust": Tool(
        "leansmt-trust", "import Smt\n", _leansmt_trust_tactic, LEANSMT / "LeanSmtBench" / "Gen", LEANSMT,
        lambda f: ["lake", "lean", f], trust_axioms=("sorryAx",)),
    "auto-z3-trust": Tool(
        "auto-z3-trust", _auto_smt_header("z3"), _auto_tactic, LEANAUTO / "LeanAutoBench" / "Gen",
        LEANAUTO, lambda f: ["lake", "lean", f], trust_axioms=("autoSMTSorry",)),
    "auto-cvc5-trust": Tool(
        "auto-cvc5-trust", _auto_smt_header("cvc5"), _auto_tactic, LEANAUTO / "LeanAutoBench" / "Gen",
        LEANAUTO, lambda f: ["lake", "lean", f], trust_axioms=("autoSMTSorry",)),
    # ---- lean-auto with proof reconstruction by Duper (no trust axiom accepted)
    "auto-duper": Tool(
        "auto-duper", _AUTO_DUPER_HEADER, _auto_tactic, LEANAUTO / "LeanAutoBench" / "Gen",
        LEANAUTO, lambda f: ["lake", "lean", f], trust_axioms=(), heartbeats_per_s=DUPER_HEARTBEATS_PER_S),
}

# ---- variants of ours, for paired before/after comparisons (with --interleave):
#   ours-base  the same tactic built in another checkout: SMGMT_BASE=<dir> (e.g. a copy of the
#              project at the previous commit, built with `lake build Smgmt`); run with `lake lean`
#              (native code), or interpreted (`lake env lean`) with SMGMT_BASE_INTERP=1
#   ours-trust-base  ours-trust in that checkout (SMGMT_BASE)
#   ours-alt   ours with extra `set_option` lines: OURS_ALT_OPTS='set_option smt.normalizeFirst false'
#   ours-interp  ours with the library interpreted (`lake env lean`), as before `precompileModules`
if os.environ.get("SMGMT_BASE"):
    _base = Path(os.environ["SMGMT_BASE"]).resolve()
    TOOLS["ours-base"] = Tool("ours-base", "import Smgmt\n", _ours_tactic, _base / "Bench" / "Gen", _base,
                              (lambda f: ["lake", "env", "lean", f]) if os.environ.get("SMGMT_BASE_INTERP")
                              else (lambda f: ["lake", "lean", f]))
    TOOLS["ours-trust-base"] = Tool("ours-trust-base", "import Smgmt\nset_option smt.trust true\n", _ours_tactic,
                                    _base / "Bench" / "Gen", _base, lambda f: ["lake", "lean", f],
                                    trust_axioms=("Smgmt.smtTrusted",))
TOOLS["ours-alt"] = Tool("ours-alt", "import Smgmt\n" + "".join(
    l.strip() + "\n" for l in os.environ.get("OURS_ALT_OPTS", "").split(";") if l.strip()),
    _ours_tactic, ROOT / "Bench" / "Gen", ROOT, lambda f: ["lake", "lean", f])
TOOLS["ours-interp"] = Tool("ours-interp", "import Smgmt\n", _ours_tactic, ROOT / "Bench" / "Gen", ROOT,
                            lambda f: ["lake", "env", "lean", f])
# ---- ours with the proof-reconstruction route forced (`smt.reconstruction`; `ours` is the default,
#   `auto`): `--tools ours,ours-proof,ours-instances --interleave` compares the routes
for _route in ("proof", "instances"):
    TOOLS[f"ours-{_route}"] = Tool(f"ours-{_route}", f'import Smgmt\nset_option smt.reconstruction "{_route}"\n',
                                   _ours_tactic, ROOT / "Bench" / "Gen", ROOT, lambda f: ["lake", "lean", f])

# --------------------------------------------------------------------------- problem parsing


@dataclass
class Preamble:
    name: str
    uses: list[str]
    text: str
    # `-- @spec` (bench/ext_problems.lean): the registered fact set; in --mode default the tools
    # without a lemma database (NO_DB_TOOLS) get it as hints instead of the problem's @lemmas
    spec: list[str] = field(default_factory=list)


@dataclass
class Problem:
    id: str
    category: str
    uses: list[str]
    defs: list[str]
    lemmas: list[str]
    note: str
    statement: str
    line: int = 0
    proof: str = ""      # optional manual proof (tactic block), used by --elab-check


def _names(s: str) -> list[str]:
    return [x.strip() for x in s.split(",") if x.strip()]


def parse(path: Path) -> tuple[dict[str, Preamble], list[Problem]]:
    pre: dict[str, Preamble] = {}
    probs: list[Problem] = []
    cur = None  # (kind, dict)
    for lineno, raw in enumerate(path.read_text().splitlines(), 1):
        m = re.match(r"^-- @(\w+)\s*(.*?)\s*$", raw)
        if m:
            key, val = m.group(1), m.group(2)
            if key in ("preamble", "problem"):
                if cur is not None:
                    sys.exit(f"{path}:{lineno}: nested @{key}")
                cur = (key, {"name": val, "uses": [], "defs": [], "lemmas": [], "note": "",
                             "category": "", "body": [], "proof": None, "line": lineno, "spec": []})
            elif key == "proof":
                if cur is None or cur[0] != "problem" or cur[1]["proof"] is not None:
                    sys.exit(f"{path}:{lineno}: misplaced @proof")
                cur[1]["proof"] = []
            elif key == "end":
                if cur is None:
                    sys.exit(f"{path}:{lineno}: stray @end")
                kind, d = cur
                body = "\n".join(d["body"]).strip("\n")
                if kind == "preamble":
                    pre[d["name"]] = Preamble(d["name"], d["uses"], body, d["spec"])
                else:
                    if not re.fullmatch(r"[A-Za-z0-9_]+", d["name"]):
                        sys.exit(f"{path}:{d['line']}: bad problem id {d['name']!r}")
                    if not d["category"]:
                        sys.exit(f"{path}:{d['line']}: problem {d['name']} lacks @category")
                    proof = "\n".join(d["proof"] or []).strip("\n")
                    probs.append(Problem(d["name"], d["category"], d["uses"], d["defs"],
                                         d["lemmas"], d["note"], body, d["line"], proof))
                cur = None
            elif cur is None:
                sys.exit(f"{path}:{lineno}: @{key} outside a block")
            elif key in ("uses", "defs", "lemmas"):
                cur[1][key] += _names(val)
            elif key in ("only", "endonly", "spec") and cur[0] == "preamble":
                # tool/mode-specific sections of a preamble (see _select_sections)
                if key == "spec":
                    cur[1]["spec"] += _names(val)
                else:
                    cur[1]["body"].append(f"{_SECTION}{key} {val}")
            elif key in ("category", "note"):
                cur[1][key] = val
            else:
                sys.exit(f"{path}:{lineno}: unknown marker @{key}")
        elif cur is not None:
            (cur[1]["proof"] if cur[1]["proof"] is not None else cur[1]["body"]).append(raw)
    if cur is not None:
        sys.exit(f"{path}: unterminated block")
    ids = [p.id for p in probs]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        sys.exit(f"duplicate problem ids: {dup}")
    for p in probs:
        for u in p.uses:
            if u not in pre:
                sys.exit(f"problem {p.id}: unknown preamble {u}")
    return pre, probs


_SECTION = "\x00@"   # marks `-- @only GLOBS` / `-- @endonly` lines inside a preamble's text

# tools whose tactic has no lemma database: in --mode default they get the preambles' @spec
NO_DB_TOOLS = ("leansmt*", "auto-*")


def _select_sections(text: str, tool: str | None, mode: str | None) -> str:
    """Keep the `-- @only GLOB[:MODE], ...` sections that match (tool, mode); tool None (the
    elaboration check) drops every section."""
    out, keep = [], True
    for line in text.splitlines():
        if line.startswith(_SECTION):
            key, _, val = line[len(_SECTION):].partition(" ")
            if key == "endonly":
                keep = True
            else:
                keep = tool is not None and any(
                    fnmatch.fnmatch(tool, g.partition(":")[0]) and
                    (not g.partition(":")[2] or g.partition(":")[2] == mode) for g in _names(val))
            continue
        if keep:
            out.append(line)
    return "\n".join(out)


def hoist_imports(text: str) -> tuple[str, str]:
    """(import lines, rest): `import M` lines of preambles go to the top of the generated file."""
    imps = [l for l in text.splitlines() if l.startswith("import ")]
    rest = [l for l in text.splitlines() if not l.startswith("import ")]
    return "".join(l + "\n" for l in dict.fromkeys(imps)), "\n".join(rest)


def preamble_spec(pre: dict[str, Preamble], uses: list[str]) -> list[str]:
    """The @spec names of the used preambles (transitively), in order, without duplicates."""
    seen: list[str] = []

    def visit(n: str):
        for d in pre[n].uses:
            visit(d)
        for x in pre[n].spec:
            if x not in seen:
                seen.append(x)
    for u in uses:
        visit(u)
    return seen


def preamble_text(pre: dict[str, Preamble], uses: list[str], tool: str | None = None,
                  mode: str | None = None) -> str:
    order: list[str] = []

    def visit(n: str, stack: tuple = ()):
        if n in order:
            return
        if n in stack:
            sys.exit(f"preamble cycle at {n}")
        for d in pre[n].uses:
            visit(d, stack + (n,))
        order.append(n)

    for u in uses:
        visit(u)
    return "\n\n".join(_select_sections(pre[n].text, tool, mode) for n in order)


# --------------------------------------------------------------------------- generation


def render(tool: Tool, pre, prob: Problem, mode: str, heartbeats: int) -> str:
    imps, pt = hoist_imports(preamble_text(pre, prob.uses, tool.name, mode))
    parts = [imps + tool.header]
    parts.append(f"set_option maxHeartbeats {heartbeats}\n")
    if pt:
        parts.append(pt + "\n")
    lemmas = prob.lemmas
    spec = preamble_spec(pre, prob.uses)
    if mode == "default" and spec and any(fnmatch.fnmatch(tool.name, g) for g in NO_DB_TOOLS):
        lemmas = spec
    tac = tool.tactic(lemmas, prob.defs, mode)
    stmt = prob.statement.rstrip()
    parts.append(f"theorem bench_{prob.id} {stmt} := by\n  {tac}\n")
    if tool.trust_axioms is not None:
        parts.append(f"#print axioms bench_{prob.id}\n")
    parts.append(END_MARK_CMD)
    return "\n".join(parts)


# the last command of every generated file: the time at which the file is done (`run_file`)
END_MARK = "BENCH_END_NS"
END_MARK_CMD = f'#eval show IO Unit from do IO.println s!"{END_MARK} {{← IO.monoNanosNow}}"\n'


def gen_path(tool: Tool, mode: str, pid: str) -> Path:
    # tools sharing a gen_dir (ours, grind, ours-trust; the auto-* tools) get separate subdirectories.
    return tool.gen_dir / tool.name / mode / f"P_{pid}.lean"


def write_if_changed(path: Path, text: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


# --------------------------------------------------------------------------- running


@dataclass
class Result:
    id: str
    category: str
    tool: str
    mode: str
    status: str          # ok | fail | timeout
    time: float          # net (minus baseline)
    raw: float
    message: str = ""


SORRY_WARNING = re.compile(r"declaration uses ['`]sorry['`]")   # v4.37: 'sorry', v4.36: `sorry`


def axioms_used(out: str) -> list[str] | None:
    """Axioms reported by `#print axioms` (None if there is no such output)."""
    if re.search(r"does not depend on any axioms", out):
        return []
    m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    return None if m is None else [a.strip() for a in m.group(1).split(",") if a.strip()]


def trust_check(tool: Tool, path: Path, out: str) -> str:
    """'' if the axioms used are acceptable for `tool` (see the docstring), else the reason."""
    axs = axioms_used(out)
    if axs is None:
        return "no `#print axioms` output"
    if "sorryAx" in axs:
        if "sorryAx" not in tool.trust_axioms:
            return "proof uses sorryAx"
        # the token `sorry` (not e.g. `set_option warn.sorry false`), outside comments
        src = re.sub(r"--[^\n]*|/-.*?-/", "", path.read_text(), flags=re.S)
        if re.search(r"(?<![\w.])sorry\b", src):
            return "the generated file contains `sorry`"
    return ""


def run_file(tool: Tool, path: Path, limit: float, save: Path | None = None) -> tuple[str, float, str]:
    rel = os.path.relpath(path, tool.cwd)
    t0 = time.monotonic()
    proc = subprocess.Popen(tool.cmd(rel), cwd=tool.cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)   # also kills solver children
        except ProcessLookupError:
            pass
        out, _ = proc.communicate()
        if save is not None:
            save.parent.mkdir(parents=True, exist_ok=True)
            save.write_text(out or "")
        return "timeout", time.monotonic() - t0, ""
    dt = time.monotonic() - t0
    if save is not None:
        save.parent.mkdir(parents=True, exist_ok=True)
        save.write_text(out)
    # (`IO.monoNanosNow` and `time.monotonic` are both CLOCK_MONOTONIC)
    ends = re.findall(rf"^{END_MARK} (\d+)$", out, flags=re.M)
    if ends:
        dt = min(dt, max(0.0, int(ends[-1]) / 1e9 - t0))
    status = "ok"
    msg = ""
    classic = tool.trust_axioms is None
    if proc.returncode != 0 or re.search(r"(^|\n)[^\n]*error(\([^)\n]*\))?:", out) or (classic and SORRY_WARNING.search(out)):
        status = "fail"
        lines = [l for l in out.splitlines()
                 if re.search(r"error(\([^)]*\))?:", l) or (classic and "sorry" in l)]
        first = lines[0] if lines else f"exit {proc.returncode}: " + (out.strip().splitlines() or [""])[0]
        # strip "path:line:col: " prefix
        msg = re.sub(r"^.*?:\d+:\d+:\s*", "", first).strip()[:300]
    elif not classic and path.name != "Baseline.lean":
        why = trust_check(tool, path, out)
        if why:
            status, msg = "fail", why
    return status, dt, msg


def baseline(tool: Tool, mode: str, heartbeats: int, reps: int = 2) -> float:
    path = tool.gen_dir / tool.name / mode / "Baseline.lean"
    write_if_changed(path, tool.header + f"set_option maxHeartbeats {heartbeats}\n" + END_MARK_CMD)
    times = []
    for _ in range(reps):
        st, dt, msg = run_file(tool, path, 300)
        if st != "ok":
            sys.exit(f"baseline for {tool.name} failed: {st} {msg}")
        times.append(dt)
    return min(times)


# --------------------------------------------------------------------------- reporting


def write_csv(results: list[Result], path: Path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["id", "category", "tool", "mode", "status", "time_s", "raw_time_s", "message"])
        for r in results:
            w.writerow([r.id, r.category, r.tool, r.mode, r.status, f"{r.time:.3f}",
                        f"{r.raw:.3f}", r.message])


def write_summary(results: list[Result], probs: list[Problem], tools: list[str], mode: str,
                  timeout: float, baselines: dict[str, float], path: Path):
    cats = list(dict.fromkeys(p.category for p in probs))
    by = {(r.id, r.tool): r for r in results}
    L = [f"# Benchmark summary (mode `{mode}`, timeout {timeout:g}s)\n"]
    L.append("Baselines (import-only file, subtracted): " +
             ", ".join(f"{t} {baselines[t]:.2f}s" for t in tools) + "\n")
    # per category
    L.append("## Solved per category\n")
    L.append("| category | #problems | " + " | ".join(tools) + " |")
    L.append("|---|---:|" + "---:|" * len(tools))
    for c in cats + ["**total**"]:
        ps = [p for p in probs if c == "**total**" or p.category == c]
        row = [c, str(len(ps))]
        for t in tools:
            row.append(str(sum(1 for p in ps if by.get((p.id, t)) and by[(p.id, t)].status == "ok")))
        L.append("| " + " | ".join(row) + " |")
    # time
    L.append("\n## Time on solved problems (net of baseline)\n")
    L.append("| tool | solved | fail | timeout | median s | total s |")
    L.append("|---|---:|---:|---:|---:|---:|")
    for t in tools:
        rs = [r for r in results if r.tool == t]
        ok = [r.time for r in rs if r.status == "ok"]
        L.append(f"| {t} | {len(ok)} | {sum(r.status == 'fail' for r in rs)} | "
                 f"{sum(r.status == 'timeout' for r in rs)} | "
                 f"{statistics.median(ok) if ok else 0:.2f} | {sum(ok):.2f} |")
    # unique
    L.append("\n## Solved uniquely\n")
    for t in tools:
        uniq = [p.id for p in probs
                if by.get((p.id, t)) and by[(p.id, t)].status == "ok"
                and all(not (by.get((p.id, u)) and by[(p.id, u)].status == "ok")
                        for u in tools if u != t)]
        L.append(f"- **{t}** ({len(uniq)}): " + (", ".join(f"`{u}`" for u in uniq) or "—"))
    nobody = [p.id for p in probs
              if not any(by.get((p.id, t)) and by[(p.id, t)].status == "ok" for t in tools)]
    L.append(f"- **none** ({len(nobody)}): " + (", ".join(f"`{u}`" for u in nobody) or "—"))
    # matrix
    L.append("\n## Per problem\n")
    L.append("| id | category | " + " | ".join(tools) + " |")
    L.append("|---|---|" + "---|" * len(tools))
    for p in probs:
        cells = []
        for t in tools:
            r = by.get((p.id, t))
            if r is None:
                cells.append("")
            elif r.status == "ok":
                cells.append(f"ok {r.time:.2f}")
            elif r.status == "timeout":
                cells.append("TO")
            else:
                cells.append("fail: " + r.message[:60].replace("|", "\\|"))
        L.append(f"| `{p.id}` | {p.category} | " + " | ".join(cells) + " |")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(L) + "\n")


# --------------------------------------------------------------------------- elaboration check


def elab_check(pre, probs: list[Problem], scratch: Path, tag: str = "",
               proof_heartbeats: int | None = None) -> int:
    """All statements with `sorry` on v4.37.0-rc1 (plain lean) and v4.36.0 (lake lean, with Smt);
    the manual `@proof`s (sorry-free) on v4.37.0-rc1."""
    bad = 0

    def mk(ps, with_proof):
        owner: list[tuple[int, str]] = []   # (first line, id)
        imps, ptext = hoist_imports(preamble_text(pre, list(pre)))
        text = imps + "set_option linter.unusedVariables false\n\n" + ptext + "\n\n"
        for p in ps:
            owner.append((text.count("\n") + 1, p.id))
            body = p.proof if with_proof else "  sorry"
            if with_proof and proof_heartbeats is not None:
                text += f"set_option maxHeartbeats {proof_heartbeats} in\n"
            text += f"theorem bench_{p.id} {p.statement.rstrip()} := by\n{body}\n\n"
        return text, owner

    with_pf = [p for p in probs if p.proof]
    targets = [
        ("v4.37.0-rc1", scratch / f"ElabCheck37{tag}.lean", None, "", mk(probs, False)),
        ("v4.36.0", LEANSMT / "LeanSmtBench" / "Gen" / f"ElabCheck36{tag}.lean", LEANSMT, "import Smt\n",
         mk(probs, False)),
        ("v4.37.0-rc1", scratch / f"ProofCheck37{tag}.lean", None, "", mk(with_pf, True)),
    ]
    for ver, path, cwd, hdr, (text, owner) in targets:
        path.parent.mkdir(parents=True, exist_ok=True)
        off = hdr.count("\n")
        path.write_text(hdr + text)
        cmd = (["lake", "lean", os.path.relpath(path, cwd)] if cwd else toolchain_lean(ver) + [str(path)])
        out = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True).stdout
        proofs = "ProofCheck" in path.name
        errs = [l for l in out.splitlines() if "error" in l or (proofs and "sorry" in l)]
        for e in errs:
            m = re.search(r":(\d+):\d+:", e)
            ln = int(m.group(1)) - off if m else 0
            pid = next((i for (l0, i) in reversed(owner) if l0 <= ln), "<preamble>")
            print(f"[{ver}] {pid}: {e}")
            bad += 1
        print(f"[{ver}] {len(owner)} {'manual proofs' if proofs else 'statements'}, "
              f"{len(errs)} errors ({path})")
    return bad


# --------------------------------------------------------------------------- main


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tools", default="ours,grind,leansmt")
    ap.add_argument("--filter", default="*", help="comma-separated globs on problem id or category")
    ap.add_argument("--timeout", type=float, default=20.0, help="per-problem seconds (net of baseline)")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--mode", choices=["hints", "default"], default="hints")
    ap.add_argument("--heartbeats", type=int, default=0, help="maxHeartbeats (0 = unlimited; wall clock limits)")
    ap.add_argument("--out", default=str(ROOT / "bench-out"))
    ap.add_argument("--problems", default=str(PROBLEMS))
    ap.add_argument("--dry-run", action="store_true", help="only generate files")
    ap.add_argument("--no-baseline", action="store_true")
    ap.add_argument("--elab-check", action="store_true")
    ap.add_argument("--proof-heartbeats", type=int, default=None,
                    help="with --elab-check: maxHeartbeats for the manual proofs (default: Lean's)")
    ap.add_argument("--ours-opts", default="",
                    help="`;`-separated `set_option` lines added to the header of every ours* tool, e.g. "
                         "'set_option trace.smgmt true' (diagnostic runs; traces cost time)")
    ap.add_argument("--save-output", action="store_true",
                    help="keep each file's output in <out>/raw/<tool>/<id>.out")
    ap.add_argument("--list", action="store_true", help="list problems and exit")
    ap.add_argument("--interleave", action="store_true",
                    help="run problem-major (all tools on a problem, then the next problem) instead of "
                         "tool-major, so that the tools see the same machine load (paired timing); "
                         "the tools of a problem start in --tools order, and with --jobs 2 the first "
                         "of a pair measured ~8 ms slower: swap the order to check")
    a = ap.parse_args()

    pre, probs = parse(Path(a.problems))
    globs = _names(a.filter)
    probs = [p for p in probs if any(fnmatch.fnmatch(p.id, g) or fnmatch.fnmatch(p.category, g) for g in globs)]
    if a.list:
        for p in probs:
            print(f"{p.id:28} {p.category:8} defs={p.defs} lemmas={p.lemmas}")
        print(f"{len(probs)} problems")
        return
    if a.elab_check:
        scratch = Path(os.environ.get("BENCH_SCRATCH", "/tmp"))
        # a non-default problems file gets its own check files (concurrent runs do not collide)
        tag = "" if Path(a.problems).resolve() == PROBLEMS else "_" + Path(a.problems).stem
        sys.exit(1 if elab_check(pre, probs, scratch, tag, a.proof_heartbeats) else 0)

    tools = _names(a.tools)
    for t in tools:
        if t not in TOOLS:
            sys.exit(f"unknown tool {t}; known: {list(TOOLS)}")
    if a.ours_opts:
        extra = "".join(l.strip() + "\n" for l in a.ours_opts.split(";") if l.strip())
        for t in tools:
            if t.startswith("ours"):
                TOOLS[t].header += extra

    def heartbeats(tool: Tool) -> int:
        if a.heartbeats == 0 and tool.heartbeats_per_s:
            return int(tool.heartbeats_per_s * a.timeout)
        return a.heartbeats

    jobs: list[tuple[Tool, Problem, Path]] = []
    for t in tools:
        tool = TOOLS[t]
        for p in probs:
            path = gen_path(tool, a.mode, p.id)
            write_if_changed(path, render(tool, pre, p, a.mode, heartbeats(tool)))
            jobs.append((tool, p, path))
    if a.interleave:
        order = {p.id: i for i, p in enumerate(probs)}
        jobs.sort(key=lambda j: order[j[1].id])   # stable: tool order within a problem
    print(f"generated {len(jobs)} files for {len(probs)} problems x {tools} (mode {a.mode})")
    if a.dry_run:
        for t in tools:
            print(" ", TOOLS[t].gen_dir / t / a.mode)
        return

    base = {t: (0.0 if a.no_baseline else baseline(TOOLS[t], a.mode, a.heartbeats)) for t in tools}
    print("baselines: " + ", ".join(f"{t}={v:.2f}s" for t, v in base.items()), flush=True)

    results: list[Result] = []

    def work(job):
        tool, p, path = job
        save = Path(a.out) / "raw" / tool.name / f"{p.id}.out" if a.save_output else None
        st, raw, msg = run_file(tool, path, base[tool.name] + a.timeout, save)
        r = Result(p.id, p.category, tool.name, a.mode, st, max(0.0, raw - base[tool.name]), raw, msg)
        print(f"{tool.name:8} {p.id:28} {st:7} {r.time:6.2f}s {msg[:80]}", flush=True)
        return r

    with ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        results = list(ex.map(work, jobs))

    out = Path(a.out)
    write_csv(results, out / "results.csv")
    write_summary(results, probs, tools, a.mode, a.timeout, base, out / "summary.md")
    print(f"wrote {out / 'results.csv'} and {out / 'summary.md'}")


if __name__ == "__main__":
    main()
