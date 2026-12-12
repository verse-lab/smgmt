#!/usr/bin/env python3
"""Summary of the extensibility benchmark (bench/ext_problems.lean).

Reads the results of a previous run, bench-out/ext/{hints,default}/results.csv (for each mode:
`python3 bench/run.py --problems bench/ext_problems.lean --mode <mode> --timeout 20 --jobs 4
--out bench-out/ext/<mode>`), and writes bench-out/ext/summary.md: solved
counts per group and per teaching mechanism (`@note mech=…`) for every tool, in --mode hints
("H") and --mode default ("R", registered), and the per-problem matrix. Text after the line
`<!-- manual -->` in an existing summary.md is kept (hand-written analysis).
"""
from __future__ import annotations

import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "bench"))
import run  # noqa: E402

OUT = ROOT / "bench-out" / "ext"
MARK = "<!-- manual -->"
TOOLS = ["ours", "ours-trust", "grind", "leansmt", "leansmt-trust", "auto-z3-trust",
         "auto-cvc5-trust", "auto-duper"]
MODES = [("hints", "H"), ("default", "R")]


def load(mode: str) -> dict[tuple[str, str], dict]:
    p = OUT / mode / "results.csv"
    if not p.exists():
        return {}
    with p.open() as f:
        return {(r["id"], r["tool"]): r for r in csv.DictReader(f)}


def main():
    _, probs = run.parse(ROOT / "bench" / "ext_problems.lean")
    res = {m: load(m) for m, _ in MODES}
    tools = [t for t in TOOLS if any((p.id, t) in res[m] for p in probs for m, _ in MODES)]
    mech = {p.id: (re.search(r"mech=(\w+)", p.note) or [None, "?"])[1] for p in probs}

    def ok(pid, t, m):
        r = res[m].get((pid, t))
        return r is not None and r["status"] == "ok"

    def table(title, key, keys):
        L = [f"## {title}\n", "H = `--mode hints` (every tool gets the problem's @lemmas); "
             "R = `--mode default` (registered: `@[smt]` + handlers / `@[grind]`; lean-smt and "
             "lean-auto get the group's @spec as hints).\n",
             "| " + key + " | # | " + " | ".join(f"{t} H/R" for t in tools) + " |",
             "|---|---:|" + "---:|" * len(tools)]
        for k in keys + ["**total**"]:
            ps = [p for p in probs if k == "**total**" or (p.category if key == "group" else mech[p.id]) == k]
            cells = []
            for t in tools:
                h = sum(ok(p.id, t, "hints") for p in ps)
                r = sum(ok(p.id, t, "default") for p in ps)
                cells.append(f"{h}/{r}")
            L.append(f"| {k} | {len(ps)} | " + " | ".join(cells) + " |")
        return L

    groups = list(dict.fromkeys(p.category for p in probs))
    mechs = list(dict.fromkeys(mech[p.id] for p in probs))
    L = ["# Extensibility benchmark (bench/ext_problems.lean)\n",
         f"{len(probs)} problems in {len(groups)} groups; timeout 20 s, 4 jobs "
         "(bench/run.py --mode hints / --mode default).\n"]
    L += table("Solved per group", "group", groups) + [""]
    L += table("Solved per teaching mechanism (kind of knowledge)", "mech", mechs) + [""]
    L.append("## Per problem (ok / TO / fail: first error)\n")
    L.append("| id | mech | " + " | ".join(f"{t} {s}" for t in tools for _, s in MODES) + " |")
    L.append("|---|---|" + "---|" * (len(tools) * len(MODES)))
    for p in probs:
        cells = []
        for t in tools:
            for m, _ in MODES:
                r = res[m].get((p.id, t))
                if r is None:
                    cells.append("")
                elif r["status"] == "ok":
                    cells.append(f"ok {float(r['time_s']):.1f}")
                elif r["status"] == "timeout":
                    cells.append("TO")
                else:
                    cells.append("fail: " + r["message"][:50].replace("|", "\\|"))
        L.append(f"| `{p.id}` | {mech[p.id]} | " + " | ".join(cells) + " |")
    text = "\n".join(L) + "\n"
    old = (OUT / "summary.md").read_text() if (OUT / "summary.md").exists() else ""
    if MARK in old:
        text += "\n" + MARK + old.split(MARK, 1)[1]
    (OUT / "summary.md").write_text(text)
    print(f"wrote {OUT / 'summary.md'}")


if __name__ == "__main__":
    main()
