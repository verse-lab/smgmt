#!/usr/bin/env python3
"""Summarise bench-out/veil/raw (from bench/veil/run_veil.py) into results.csv + summary.md.

A *VC* is a primary induction VC of `#check_invariants` (one per (action, invariant clause), plus
`doesNotThrow`), as listed in Veil's own report. Its outcome is Veil's effective status (the
best of the primary VC and its active alternatives, e.g. the TR-style fallback of a WP VC). Its
time is Veil's own per-VC time (sum over its dischargers: VC generation, simplification and the
solver step); `discharge_ms` is the time of the solver step alone (the `veil_solve` calls, timed by
`veil_bench_wrap`). A VC is an *SMT VC* if Veil (stock) handed at least one goal of it to the
solver; the others are closed by Veil's preprocessing (`veil_frame`, `simp`) and never reach
lean-smt, so they say nothing about the discharger.

  python3 bench/veil/report.py [--raw bench-out/veil/raw] [--out bench-out/veil]
"""
from __future__ import annotations

import argparse
import csv
import json
import re
import statistics
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
ORDER = ["proven", "disproven", None, "error", "timeout", "unknown"]
CONFIG_ORDER = ["stock", "leansmt-trust", "leansmt-recon", "ours", "ours-trust",
                "ours-distinct", "ours-trust-distinct", "ours-auto", "none"]
LABEL = {
    "stock": "Veil stock (lean-smt, as shipped)",
    "leansmt-trust": "lean-smt, trusted (`veil.smt.trust true`)",
    "leansmt-recon": "lean-smt, reconstructing (`veil.smt.trust false`)",
    "ours": "ours `smt`, reconstructing",
    "ours-trust": "ours `smt`, trusted (`smt.trust true`)",
    "none": "`sorry` (VC generation + preprocessing only)",
    "ours-distinct": "ours `smt`, reconstructing, `distinctN` unfolded (experiment)",
    "ours-trust-distinct": "ours `smt`, trusted, `distinctN` unfolded (experiment)",
    "ours-auto": "ours `smt`, reconstructing (second library version, own workspace)",
}


def load_jsonl(p: Path) -> list[dict]:
    if not p.exists():
        return []
    out = []
    for l in p.read_text().splitlines():
        try:
            out.append(json.loads(l))
        except json.JSONDecodeError:
            pass
    return out


def file_status(log: Path) -> tuple[str, float | None]:
    if not log.exists():
        return "missing", None
    m = re.search(r"\[veil-bench\] status=(\S+) wall=([\d.]+)s", log.read_text(errors="replace"))
    return (m.group(1), float(m.group(2))) if m else ("running?", None)


CLASS_PRIO = ["reconstruction", "timeout", "unknown", "sat", "heartbeats", "error"]


def call_class(msg: str, ms: float, limit_ms: float) -> str:
    """Failure class of one failed discharge call, from its error message (ours) or time."""
    if "reconstruction failed" in msg:
        return "reconstruction"          # ours: the solver said unsat, the replay failed
    if "solver returned `sat`" in msg:
        return "sat"
    if "solver returned `unknown`" in msg:
        return "timeout" if ms >= 0.95 * limit_ms else "unknown"
    if "heartbeats" in msg:
        return "heartbeats"
    return "error"


def log_limits(log: Path) -> dict:
    m = re.search(r"smt_timeout=(\d+) veil_timeout=(\S+)", log.read_text(errors="replace")[:2000]) \
        if log.exists() else None
    if not m:
        return {"ours": 60_000, "leansmt": 60_000}
    vt = 60 if m.group(2) == "None" else int(m.group(2))
    return {"ours": int(m.group(1)) * 1000, "leansmt": vt * 1000}


def vc_rows(config: str, ex: str, raw: Path) -> tuple[list[dict], dict]:
    vcs = load_jsonl(raw / config / f"{ex}.vcs.jsonl")
    calls = load_jsonl(raw / config / f"{ex}.calls.jsonl")
    fstat, wall = file_status(raw / config / f"{ex}.log")
    limit = log_limits(raw / config / f"{ex}.log")["ours" if config.startswith("ours") else "leansmt"]
    only_f = raw / config / f"{ex}.only.txt"
    only = set(only_f.read_text().split()) if only_f.exists() else None
    summ = next((v for v in vcs if v.get("summary")), {})
    vcs = [v for v in vcs if not v.get("summary")]
    by_id = {v["id"]: v for v in vcs}
    calls_by = defaultdict(list)
    for c in calls:
        calls_by[c["discharger"]].append(c)
    rows = []
    for v in vcs:
        if v["alternativeFor"] is not None or v["isDormant"]:
            continue
        if only is not None and v["name"] not in only:
            continue
        group = [v] + [a for a in vcs if a["alternativeFor"] == v["id"] and not a["isDormant"]]
        statuses = [g["status"] for g in group]
        status = next((s for s in ORDER if s in statuses), v["status"])
        dnames = [d["name"] for g in group for d in g["dischargers"]]
        interactive = any(d["isInteractive"] for g in group for d in g["dischargers"])
        cs = [c for n in dnames for c in calls_by.get(n, [])]
        fail_msgs = [c["msg"] for c in cs if not c["ok"]]
        classes = {call_class(c["msg"], c["ms"], limit) for c in cs if not c["ok"]}
        if not classes and status != "proven":
            # lean-smt reports sat/unknown through Veil's status; no failed call = failed earlier
            classes = {{"disproven": "sat", "unknown": "unknown"}.get(status or "", "veil-error")}
        if not config.startswith("ours") and status == "disproven":
            classes = {"sat"}
        fclass = next((k for k in CLASS_PRIO + ["veil-error"] if k in classes), "")
        exc = [e for g in group for d in g["dischargers"]
               for e in d["result"].get("exceptions", [])]
        meta = v["metadata"].get("data", {})
        styles = "+".join(sorted({g["metadata"].get("data", {}).get("style", "?") for g in group}))
        rows.append({
            "config": config, "example": ex, "vc": v["name"], "action": meta.get("action", ""),
            "property": meta.get("property", ""), "styles": styles, "status": status or "none",
            "veil_ms": sum((g["totalTime"] or 0) for g in group),
            "discharge_ms": round(sum(c["ms"] for c in cs), 1),
            "calls": len(cs), "calls_ok": sum(c["ok"] for c in cs), "interactive": interactive,
            "sorry": v["proofHasSorry"],
            "fail_class": fclass if status != "proven" else "",
            "msg": ((fail_msgs or exc or [""])[0])[:300].replace("\n", " ")
            if status != "proven" else "",
        })
    return rows, {"file_status": fstat, "wall": wall, "waited": summ.get("waitedMs")}


def outcome(r: dict | None, fstat: str) -> str:
    if r is None:
        return "timeout" if fstat == "timeout" else "error"
    if r["status"] == "proven":
        return "proved"
    if r["status"] == "timeout" or r["fail_class"] == "timeout":
        return "timeout"
    return "failed"


def p90(xs: list[float]) -> float | None:
    if not xs:
        return None
    ys = sorted(xs)
    return ys[min(len(ys) - 1, int(0.9 * len(ys)))]


def fmt_s(ms: float | None) -> str:
    return "-" if ms is None else f"{ms / 1000:.2f}"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--raw", default=str(ROOT / "bench-out/veil/raw"))
    ap.add_argument("--out", default=str(ROOT / "bench-out/veil"))
    ap.add_argument("--mini", action="store_true", help="(only VCs listed in the runs' .only.txt "
                    "files are counted, which is automatic; accepted for symmetry with run_veil.py)")
    args = ap.parse_args()
    raw, out = Path(args.raw), Path(args.out)
    configs = [c for c in CONFIG_ORDER if (raw / c).is_dir()]
    exs = sorted({p.name.split(".")[0] for c in configs for p in (raw / c).glob("*.log")})
    rows: dict[tuple[str, str], dict[str, dict]] = defaultdict(dict)   # (ex, vc) -> config -> row
    finfo: dict[tuple[str, str], dict] = {}
    for c in configs:
        for ex in exs:
            rs, fi = vc_rows(c, ex, raw)
            finfo[(c, ex)] = fi
            for r in rs:
                rows[(ex, r["vc"])][c] = r
    ref = "stock" if "stock" in configs else configs[0]
    # an SMT VC: stock handed at least one goal of it to the solver (and no interactive proof)
    smt_vc = {k for k, v in rows.items()
              if ref in v and v[ref]["calls"] > 0 and not v[ref]["interactive"]}
    all_vc = {k for k, v in rows.items() if not any(r["interactive"] for r in v.values())}

    out.mkdir(parents=True, exist_ok=True)
    fields = ["config", "example", "vc", "action", "property", "smt_vc", "outcome", "status",
              "styles", "veil_ms", "discharge_ms", "calls", "calls_ok", "interactive", "sorry",
              "fail_class", "file_status", "msg"]
    with open(out / "results.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for (ex, vc) in sorted(rows):
            for c in configs:
                r = rows[(ex, vc)].get(c)
                fs = finfo[(c, ex)]["file_status"]
                base = r or {"config": c, "example": ex, "vc": vc, "status": "missing"}
                w.writerow({**{k: base.get(k, "") for k in fields}, "config": c,
                            "smt_vc": (ex, vc) in smt_vc, "outcome": outcome(r, fs),
                            "file_status": fs})

    md = ["# Veil `#check_invariants` VCs: lean-smt vs. ours", ""]

    def table(keys: set, title: str) -> None:
        md.extend([f"## {title} ({len(keys)} VCs)", "",
                   "| config | proved | failed | timeout | success | median VC time (s) | "
                   "total VC time (s) | median solver step (s) | total solver step (s) | "
                   "failure classes |",
                   "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|"])
        for c in configs:
            if c == "none":
                continue
            oc = defaultdict(int)
            fc = defaultdict(int)
            t_vc, t_d = [], []
            for k in keys:
                r = rows[k].get(c)
                o = outcome(r, finfo[(c, k[0])]["file_status"])
                oc[o] += 1
                if o != "proved":
                    fc[(r or {}).get("fail_class") or "no result"] += 1
                if o == "proved":
                    t_vc.append(r["veil_ms"])
                    t_d.append(r["discharge_ms"])
            n = len(keys)
            med = lambda xs: statistics.median(xs) if xs else None
            md.append(f"| {LABEL[c]} | {oc['proved']} | {oc['failed'] + oc['error']} | "
                      f"{oc['timeout']} | {100 * oc['proved'] / max(n, 1):.1f}% | "
                      f"{fmt_s(med(t_vc))} | {fmt_s(sum(t_vc))} | {fmt_s(med(t_d))} | "
                      f"{fmt_s(sum(t_d))} | "
                      + ", ".join(f"{k} {v}" for k, v in sorted(fc.items())) + " |")
        md.append("")

    table(smt_vc, "SMT VCs (stock hands them to lean-smt)")
    table(all_vc, "All VCs (including those Veil's preprocessing closes)")
    md.extend(["Times are over proved VCs only (each config's own set).", ""])

    # common-solved comparison
    if "none" in configs:
        t = [rows[k]["none"]["veil_ms"] for k in smt_vc if "none" in rows[k]]
        if t:
            md.extend([f"Baseline `sorry` config (Veil's VC generation + preprocessing, no solver): "
                       f"median {fmt_s(statistics.median(t))} s, total {fmt_s(sum(t))} s over "
                       f"{len(t)} SMT VCs.", ""])
    both = [k for k in smt_vc if all(outcome(rows[k].get(c), finfo[(c, k[0])]["file_status"])
                                       == "proved" for c in configs if c != "none")]
    if both:
        md.extend([f"## SMT VCs proved by every config ({len(both)})", "",
                   "| config | median VC (s) | p90 VC (s) | total VC (s) | median solver step (s) | "
                   "p90 solver step (s) | max solver step (s) | total solver step (s) |",
                   "|---|---:|---:|---:|---:|---:|---:|---:|"])
        for c in configs:
            if c == "none":
                continue
            t_vc = [rows[k][c]["veil_ms"] for k in both if c in rows[k]]
            t_d = [rows[k][c]["discharge_ms"] for k in both if c in rows[k]]
            md.append(f"| {LABEL[c]} | {fmt_s(statistics.median(t_vc))} | {fmt_s(p90(t_vc))} | "
                      f"{fmt_s(sum(t_vc))} | {fmt_s(statistics.median(t_d))} | {fmt_s(p90(t_d))} | "
                      f"{fmt_s(max(t_d))} | {fmt_s(sum(t_d))} |")
        md.append("")
    # time spent on the VCs a config fails (solver step: all its discharge calls)
    tf = []
    for c in configs:
        if c == "none":
            continue
        t = [rows[k][c]["discharge_ms"] for k in smt_vc if c in rows[k]
             and outcome(rows[k][c], finfo[(c, k[0])]["file_status"]) != "proved"]
        if t:
            tf.append(f"| {LABEL[c]} | {len(t)} | {fmt_s(statistics.median(t))} | {fmt_s(p90(t))} | "
                      f"{fmt_s(max(t))} | {fmt_s(sum(t))} |")
    if tf:
        md.extend(["## Time to fail (solver step of failed SMT VCs, all its calls)", "",
                   "| config | failed VCs | median (s) | p90 (s) | max (s) | total (s) |",
                   "|---|---:|---:|---:|---:|---:|"] + tf + [""])

    md.extend(["## Per example (SMT VCs proved / SMT VCs; file wall time in s)", "",
               "| example | SMT VCs | " + " | ".join(configs) + " |",
               "|---|---:|" + "---:|" * len(configs)])
    for ex in exs:
        keys = [k for k in smt_vc if k[0] == ex]
        cells = []
        for c in configs:
            fi = finfo[(c, ex)]
            p = sum(outcome(rows[k].get(c), fi["file_status"]) == "proved" for k in keys)
            st = "" if fi["file_status"] == "ok" else f" ({fi['file_status']})"
            cells.append(f"{p} / {fmt_s(fi['wall'] * 1000 if fi['wall'] else None)}{st}")
        md.append(f"| {ex} | {len(keys)} | " + " | ".join(cells) + " |")
    md.append("")

    for c in configs:
        if c == "none":
            continue
        fails = [(k, rows[k].get(c)) for k in sorted(smt_vc)
                 if outcome(rows[k].get(c), finfo[(c, k[0])]["file_status"]) != "proved"]
        if not fails:
            continue
        cls = defaultdict(int)
        for _, r in fails:
            cls[(r or {}).get("fail_class") or "no result"] += 1
        md.extend([f"## Failures: {LABEL[c]} ({len(fails)})", "",
                   ", ".join(f"{k}: {v}" for k, v in sorted(cls.items())), "",
                   "| example | VC | class | message |", "|---|---|---|---|"])
        for (ex, vc), r in fails:
            msg = (r or {}).get("msg", "").replace("|", "\\|")[:160]
            md.append(f"| {ex} | {vc} | {(r or {}).get('fail_class', '')} | {msg} |")
        md.append("")
    (out / "summary.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()
