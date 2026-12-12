#!/usr/bin/env python3
"""Summarise bench/veil-main/run.py results: per-VC status/time per config, the totals table, and
the VCs proved by one config but not the other.

  python3 bench/veil-main/report.py [--raw bench-out/veil-main/raw] [--configs leansmt,smgmt]
      [--csv out.csv]

A VC (a primary VC with its TR-style alternative `<vc>_tr`) is proved if the primary or its
alternative is `proven`; `by` is the discharger that succeeded (`…_FRAME` = `veil_frame`, no SMT;
`…_WP` / `…_TR` = the backend). Time: Veil's totalTime of the primary plus its alternative (ms).
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent


def load(raw: Path, config: str) -> dict:
    """{(example, vc): {status, by, ms, err}}, plus {example: file status}."""
    res, files = {}, {}
    for f in sorted((raw / config).glob("*.log")):
        ex = f.name[:-4]
        last = f.read_text(errors="replace").rstrip().splitlines()[-1]
        files[ex] = last.split("status=")[1].split()[0] if "status=" in last else "?"
        vf = raw / config / f"{ex}.vcs.jsonl"
        if not vf.exists():
            continue
        vcs = [json.loads(l) for l in vf.read_text().splitlines() if l.strip()]
        vcs = [v for v in vcs if "summary" not in v]
        byid = {(v["name"], v["id"]): v for v in vcs}
        prim = [v for v in vcs if v["alternativeFor"] is None]
        for p in prim:
            alts = [v for v in vcs if v["alternativeFor"] == p["id"] and v["name"] == p["name"] + "_tr"]
            group = [p] + alts
            proved = any(v["status"] == "proven" for v in group)
            by, err = "", ""
            for v in group:
                for d in v["dischargers"]:
                    r = d["result"]
                    if r.get("status") == "proven" and not by:
                        by = d["name"].rsplit("_", 1)[-1] + ("(i)" if d["isInteractive"] else "")
                    if r.get("status") in ("error", "unknown", "disproven") and not err and \
                            not d["name"].endswith("_FRAME"):
                        err = r.get("status") + ": " + " | ".join(r.get("exceptions", []))[:300]
            ms = sum((v["totalTime"] or 0) for v in group)
            status = "proven" if proved else (p["status"] or "none")
            key = (ex, p["name"])
            # a name can repeat (several #check_invariants): keep the last
            res[key] = {"status": status, "by": by, "ms": ms, "err": "" if proved else err}
    return res, files


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--raw", default=str(ROOT / "bench-out" / "veil-main" / "raw"))
    ap.add_argument("--configs", default="leansmt,smgmt")
    ap.add_argument("--csv", default="")
    args = ap.parse_args()
    raw = Path(args.raw)
    cfgs = args.configs.split(",")
    data = {c: load(raw, c) for c in cfgs}
    exs = sorted(set().union(*[set(data[c][1]) for c in cfgs]))
    print(f"| example | " + " | ".join(f"{c} proved | {c} s" for c in cfgs) + " |")
    print("|---|" + "---|---|" * len(cfgs))
    tot = {c: [0, 0, 0.0] for c in cfgs}
    for ex in exs:
        row = [ex.replace("Examples_", "")]
        for c in cfgs:
            r, files = data[c]
            vs = [v for (e, _), v in r.items() if e == ex]
            n, p = len(vs), sum(v["status"] == "proven" for v in vs)
            ms = sum(v["ms"] for v in vs)
            tot[c][0] += p; tot[c][1] += n; tot[c][2] += ms
            fs = files.get(ex, "-")
            row += [f"{p}/{n}" + ("" if fs in ("ok", "exit1") else f" ({fs})"), f"{ms/1000:.1f}"]
        print("| " + " | ".join(row) + " |")
    print("| **total** | " + " | ".join(f"**{tot[c][0]}/{tot[c][1]}** | {tot[c][2]/1000:.0f}" for c in cfgs) + " |")
    if len(cfgs) >= 2:
        a, b = cfgs[0], cfgs[1]
        ra, rb = data[a][0], data[b][0]
        for x, y, rx, ry in ((a, b, ra, rb), (b, a, rb, ra)):
            diff = [k for k in rx if rx[k]["status"] == "proven" and k in ry and ry[k]["status"] != "proven"]
            print(f"\n{x} proves, {y} does not: {len(diff)}")
            for k in diff:
                print(f"  {k[0]} {k[1]}  [{x} by {rx[k]['by']} {rx[k]['ms']}ms]  {y}: {ry[k]['err'][:200]}")
    if args.csv:
        with open(args.csv, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["example", "vc"] + [f"{c}_{x}" for c in cfgs for x in ("status", "by", "ms")])
            keys = sorted(set().union(*[set(data[c][0]) for c in cfgs]))
            for k in keys:
                row = list(k)
                for c in cfgs:
                    v = data[c][0].get(k, {})
                    row += [v.get("status", ""), v.get("by", ""), v.get("ms", "")]
                w.writerow(row)


if __name__ == "__main__":
    main()
