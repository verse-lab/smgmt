#!/usr/bin/env python3
"""Summarise bench-out/veil-main/slow/runs*.jsonl (run_slow.py): per goal and tool the median
(min-max) theorem time (tactic + kernel check), and for smgmt the profile by phase.

  python3 bench/veil-main/slow/report_slow.py [--runs bench-out/veil-main/slow/runs.jsonl] [--phases]
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "bench-out" / "veil-main" / "slow"
TOOLS = ["recon435", "trust435", "recon437", "trust437", "smgmt435", "smgmt437"]


def phase(label: str) -> str:
    l = re.sub(r"^\[[^\]]*\] ", "", label)
    if l.startswith(("split goal", "preprocess", "normalize")):
        return "split/preprocess/normalize"
    if l.startswith(("elab facts", "lemma candidates", "mono", "relevance", "full problem", "translate")):
        return "facts+mono+translate"
    if l.startswith("solver (") or l.startswith("solver ("):
        return "solver"
    if l.startswith(("solver, no quantifier", "cvc5 on the z3 core", "z3 proof of the core")):
        return "solver re-asks"
    if l.startswith("ground check"):
        return "ground check"
    if l.startswith("map back"):
        return "map back"
    if "grind" in l or "simp" in l or l.startswith("("):
        return "grind stages"
    return "other"


def load(paths: list[Path]) -> list[dict]:
    rs = []
    for p in paths:
        rs += [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
    return rs


def med(xs):
    return statistics.median(xs) if xs else None


def fmt(xs) -> str:
    if not xs:
        return "-"
    return f"{med(xs)/1000:.2f} ({min(xs)/1000:.2f}-{max(xs)/1000:.2f})"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", default=str(OUT / "runs.jsonl"))
    ap.add_argument("--phases", action="store_true")
    ap.add_argument("--metric", default="thm_ms", help="thm_ms (tactic + kernel) or tactic_ms")
    a = ap.parse_args()
    rs = load([Path(p) for p in a.runs.split(",")])
    by = defaultdict(list)
    fails = defaultdict(int)
    for r in rs:
        if r["ok"] and r.get(a.metric) is not None:
            by[(r["goal"], r["tool"])].append(r[a.metric])
        else:
            fails[(r["goal"], r["tool"])] += 1
    goals = sorted({r["goal"] for r in rs})
    tools = [t for t in TOOLS if any(r["tool"] == t for r in rs)]
    print(f"metric: {a.metric}, s: median (min-max) over the successful runs; `!k` = k failed runs\n")
    print("| goal | " + " | ".join(tools) + " |")
    print("|---|" + "---|" * len(tools))
    tot = defaultdict(float)
    for g in goals:
        cells = []
        for t in tools:
            c = fmt(by[(g, t)])
            if fails[(g, t)]:
                c += f" !{fails[(g, t)]}"
            cells.append(c)
            if by[(g, t)]:
                tot[t] += med(by[(g, t)])
        print(f"| {g} | " + " | ".join(cells) + " |")
    print("| **sum of medians** | " + " | ".join(f"{tot[t]/1000:.1f}" for t in tools) + " |")
    if a.phases:
        print("\nsmgmt profile (median over runs of the per-run phase sums, s; n = solver calls)\n")
        for t in [t for t in tools if t.startswith("smgmt")]:
            print(f"### {t}\n")
            names = ["split/preprocess/normalize", "facts+mono+translate", "solver", "solver re-asks",
                     "ground check", "map back", "grind stages", "other"]
            print("| goal | total | " + " | ".join(names) + " | n solver | subgoals |")
            print("|---|---|" + "---|" * (len(names) + 2))
            for g in goals:
                runs = [r for r in rs if r["goal"] == g and r["tool"] == t and r.get("profile")]
                if not runs:
                    continue
                sums = defaultdict(list)
                for r in runs:
                    acc = defaultdict(float)
                    ns = sg = 0
                    for p in r["profile"]:
                        for lab, ms in p["items"]:
                            acc[phase(lab)] += ms
                            ns += phase(lab) in ("solver", "solver re-asks", "ground check")
                            sg += lab == "preprocess"
                        acc["total"] += p["total"]
                    for k, v in acc.items():
                        sums[k].append(v)
                    sums["n"].append(ns)
                    sums["sg"].append(sg)
                cells = [f"{med(sums[k])/1000:.2f}" if sums[k] else "0" for k in ["total"] + names]
                print(f"| {g} | " + " | ".join(cells) + f" | {med(sums['n']):.0f} | {med(sums['sg']):.0f} |")
            print()


if __name__ == "__main__":
    main()
