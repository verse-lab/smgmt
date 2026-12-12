#!/usr/bin/env python3
"""Merge the reconstructing and the trust-mode/lean-auto results into <final>/COMPARISON.md.

  python3 bench/trust_report.py [--final bench-out/final] [--notes notes.md]

Reads the results of previous `bench/run.py` runs: <final>/<suite>/results.csv (ours, grind,
leansmt) and <final>/<suite>-trust/results.csv (ours-trust, leansmt-trust, auto-*). `--notes` is a
hand-written markdown file appended at the end (discussion of the failure classes).
"""
from __future__ import annotations

import argparse
import csv
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITES = [  # (dir, title, problems, settings)
    ("main-hints", "own suite, hints (`bench/problems.lean`)", "--mode hints --timeout 20"),
    ("main-default", "own suite, default lemma DBs (only `ours` differs from hints)", "--mode default --timeout 20"),
    ("xeval", "lean-smt's + grind's test suites (`bench/xeval_problems.lean`)", "--mode hints --timeout 20"),
    ("smtlib", "SMT-LIB 2024 UFLIA (`bench/smtlib_problems.lean`)", "--mode default --timeout 30"),
    ("scaling", "scaling families (`bench/scaling_problems.lean`)", "--mode hints --timeout 60"),
]
TOOLS = ["ours", "ours-trust", "grind", "leansmt", "leansmt-trust",
         "auto-z3-trust", "auto-cvc5-trust", "auto-duper"]
RECON = {"ours": "ours-trust", "leansmt": "leansmt-trust"}
DESC = {
    "ours": "smgmt `smt`, reconstruction by `grind` replay",
    "ours-trust": "smgmt `smt`, `smt.trust` (axiom `Smgmt.smtTrusted`)",
    "grind": "core `grind` (no SMT solver)",
    "leansmt": "lean-smt `smt +mono`, cvc5 proof reconstruction",
    "leansmt-trust": "lean-smt `smt +mono +trust` (`sorryAx`)",
    "auto-z3-trust": "lean-auto, z3, `auto.smt.trust` (`autoSMTSorry`)",
    "auto-cvc5-trust": "lean-auto, cvc5, `auto.smt.trust` (`autoSMTSorry`)",
    "auto-duper": "lean-auto + Duper (`auto.native`), reconstructing",
}


NOTES = """
## Notes

**How the no-reconstruction modes are invoked** (`bench/run.py`, `TOOLS`):

* `ours-trust`: `set_option smt.trust true` + the same `smt [hints]` call. Same pipeline (also the
  cheap first attempt); at the first `unsat` the goal is closed by the axiom `Smgmt.smtTrusted`
  (`Smgmt/Trust.lean`) instead of being replayed with `grind`.
* `leansmt-trust`: `smt +mono +trust [*, hints]` (lean-smt's `Config.trust`): cvc5 runs without
  proof production and the goal is closed by `admit` (`sorryAx`, so Lean warns "declaration uses
  `sorry`"; the harness accepts that only for this tool and only without errors and without a
  `sorry` in the file).
* `auto-z3-trust` / `auto-cvc5-trust`: lean-auto (v4.36.0, the revision lean-smt pins), options as in
  lean-auto's own evaluation (`Auto/EvaluateAuto/AutoConfig.lean`): `auto.smt true`,
  `auto.smt.trust true` (goal closed by the axiom `autoSMTSorry`), `auto.smt.solver.name "z3"|"cvc5"`
  (the binary is spawned by name, i.e. from `PATH`), `auto.mono.mode "fol"`,
  `auto.mono.ignoreNonQuasiHigherOrder true`, `auto.native false`, `auto.tptp false`,
  `auto.smt.timeout 3600` (the wall clock limits). lean-auto uses only the goal and its binders
  unless given `*`; definitions must go into `d[..]` (their equations; `u[..]` would unfold them) and
  lemmas into `[..]`. The wrapper `auto_bench [names]` (`bench/leanauto/LeanAutoBench/Hints.lean`)
  builds `auto [*, lemmas] d[definitions]` from the flat hint list (inductive predicates → their
  constructors). Like lean-smt, lean-auto has no lemma DB, so it always gets the hints.
* `auto-duper`: lean-auto's native mode with `Auto.Native.solverFunc` rebound to Duper's portfolio
  (`LeanAutoBench/Duper.lean`, Duper `v4.36.0`, which needs only lean-auto and batteries, no
  Mathlib), `auto.mono.mode "hol"`, `maxHeartbeats` = 20000 × timeout (the portfolio splits it among
  its 3 instances). This is the only lean-auto mode that produces a kernel-checked proof.
* lean-auto's TPTP backends (zipperposition, E, vampire) are not installed: skipped.

**Timing caveat.** While the trust-mode runs were made, an unrelated benchmark used 4–7 cores of the
16-core machine (load 4–11), whereas the `ours`/`grind`/`leansmt` runs were made earlier. Absolute
times of the new tools are therefore inflated (e.g. `ours-trust` has a higher median than `ours`
although it does strictly less), so compare them across rows with care. The time ratios in the
reconstruction-loss table come from the paired re-runs (both modes interleaved, same load) and are
the reliable numbers. Solved counts are affected only for problems near the time limit.

**lean-auto failure classes** (one example each):

1. *A symbol is abstracted without its meaning, the solver says `sat`* (most "no `unsat`" failures):
   `lsmt_bool_cong` (`p == q → f p == f q` on `Bool`: `==` is an uninterpreted `BEq.beq`),
   `gt_cutsat_div_1_L6` (`2 ∣ a`: `∣` uninterpreted), `gt_funext_lambda_parents_L10` (`f (fun x =>
   k x a) = f (fun x => k x b)` from `a = b`: the lambdas become unrelated constants).
2. *lean-auto's own preprocessing does not finish on large problems*: 16 of the 21 SMT-LIB
   timeouts of `auto-z3-trust` still time out with the solver disabled
   (`auto.smt.solver.name "none"`), e.g. `smtlib_boogie_StrictReadOnly_D_ctor` (≈270 hypotheses,
   139 quantified); the other 5 (`smtlib_sledgehammer_*`) are solver timeouts.
3. *Solver timeouts on quantified problems*: the xeval timeouts (`gt_list3_L19`, `gt_list_erase_L11`,
   …) translate in about 2 s; z3/cvc5 then search until the limit (no `unsat`).
4. *Higher-order values*: z3 answers `unknown` on `scale_frame_32…256`
   (`upd : (Int → Int) → Int → Int → (Int → Int)`); cvc5 proves them.
5. *cvc5 only*: lean-auto cannot read cvc5's answer ("Tried to read from handle containing non
   UTF-8 data"), e.g. `lsmt_bool_out_arity_5` (11 xeval problems).
6. *Duper*: no arithmetic theory, so it saturates on anything needing linear arithmetic
   (`lia_tsub_cancel`, most of the SMT-LIB/scaling problems), and runs out of heartbeats/time on
   larger first-order problems (`euf_mono`); it solves pure EUF/list-lemma goals
   (`list_rev_append`, `euf_left_inverse`).
"""


def load(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with path.open() as f:
        return list(csv.DictReader(f))


def classify(msg: str, status: str) -> str:
    if status == "timeout":
        return "wall-clock timeout"
    m = msg
    rules = [
        (r"maximum number of heartbeats|Duper encountered a \(deterministic\) timeout|Duper was terminated",
         "heartbeat limit (lean-auto preprocessing or Duper search)"),
        (r"Duper failed to solve|Duper saturated", "Duper saturated (no arithmetic theory / incomplete)"),
        (r"Auto failed to find proof", "solver gave no `unsat` (mostly `sat`: symbol abstracted without its meaning)"),
        (r"non UTF-8", "solver output unreadable (cvc5 printed non-UTF-8)"),
        (r"[Mm]onomorphization|mono", "monomorphization failed"),
        (r"Unexpected|unexpected|not supported|unsupported|Unsupported|cannot|Cannot|not implemented",
         "translation not supported"),
        (r"proof uses sorryAx|contains `sorry`", "sorry"),
        (r"[Uu]nknown (identifier|constant)|invalid lemma|proposition expected", "hint not accepted"),
    ]
    for pat, cls in rules:
        if re.search(pat, m):
            return cls
    return "other error"


def fmt_ratio(x: float | None) -> str:
    return "—" if x is None else f"{x:.2f}×"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--final", default=str(ROOT / "bench-out" / "final"))
    ap.add_argument("--notes", default=None)
    ap.add_argument("--paired-ids", nargs=2, metavar=("SUITE", "TOOL"),
                    help="only print the ids solved by both TOOL and TOOL-trust in SUITE")
    a = ap.parse_args()
    final = Path(a.final)
    L = ["# Reconstruction vs. trusting the solver\n",
         "Generated by `bench/trust_report.py` from `<suite>/results.csv` (ours, grind, leansmt) and",
         "`<suite>-trust/results.csv` (the rest).",
         "All runs `--jobs 4` on the same machine; times are wall-clock net of an import-only baseline,",
         "medians/totals over solved problems. Trust tools count only if the theorem's axioms (`#print",
         "axioms`) contain nothing but the standard axioms, the problem's own axioms and the tool's trust",
         "axiom (see the docstring of `bench/run.py`).\n",
         "| tool | what |", "|---|---|"]
    L += [f"| `{t}` | {DESC[t]} |" for t in TOOLS]
    L.append("")
    fail_classes: dict[str, Counter] = defaultdict(Counter)
    examples: dict[tuple[str, str], str] = {}
    loss_rows = []
    for d, title, settings in SUITES:
        rows = load(final / d / "results.csv") + load(final / f"{d}-trust" / "results.csv")
        if not rows:
            continue
        by = {(r["id"], r["tool"]): r for r in rows}
        ids = list(dict.fromkeys(r["id"] for r in rows))
        present = [t for t in TOOLS if any(r["tool"] == t for r in rows)]
        groups = [("all", ids)]
        if d == "xeval":
            groups += [("`lsmt_*`", [i for i in ids if i.startswith("lsmt_")]),
                       ("`gt_*`", [i for i in ids if i.startswith("gt_")])]
        L.append(f"## {title}\n")
        L.append(f"{len(ids)} problems, `{settings}`.\n")
        hdr = "| tool | " + " | ".join(
            f"solved ({g}, {len(gi)})" for g, gi in groups) + " | median s | total s |"
        L.append(hdr)
        L.append("|---|" + "---:|" * (len(groups) + 2))
        for t in present:
            cells = []
            for _, gi in groups:
                cells.append(str(sum(1 for i in gi if by.get((i, t), {}).get("status") == "ok")))
            ok = [float(by[(i, t)]["time_s"]) for i in ids if by.get((i, t), {}).get("status") == "ok"]
            med = statistics.median(ok) if ok else 0.0
            L.append(f"| `{t}` | " + " | ".join(cells) + f" | {med:.2f} | {sum(ok):.1f} |")
        L.append("")
        for t in present:
            if t.startswith("auto"):
                for i in ids:
                    r = by.get((i, t))
                    if r and r["status"] != "ok":
                        c = classify(r["message"], r["status"])
                        fail_classes[t][c] += 1
                        examples.setdefault((t, c), f"`{i}`: {r['message'][:140]}")
        for rt, tt in RECON.items():
            if rt in present and tt in present:
                s_r = {i for i in ids if by.get((i, rt), {}).get("status") == "ok"}
                s_t = {i for i in ids if by.get((i, tt), {}).get("status") == "ok"}
                both = sorted(s_r & s_t)
                if a.paired_ids:
                    if d == a.paired_ids[0] and rt == a.paired_ids[1]:
                        print(",".join(both))
                    continue
                # times: from the paired re-run (`--interleave`, same load) if there is one
                pr = load(final / f"{d}-paired-{rt}" / "results.csv")
                pby = {(r["id"], r["tool"]): r for r in pr} if pr else by
                both_t = [i for i in both if pby.get((i, rt), {}).get("status") == "ok"
                          and pby.get((i, tt), {}).get("status") == "ok"]
                tr = sum(float(pby[(i, rt)]["time_s"]) for i in both_t)
                tt_ = sum(float(pby[(i, tt)]["time_s"]) for i in both_t)
                ratios = [max(float(pby[(i, rt)]["time_s"]), 0.01) / max(float(pby[(i, tt)]["time_s"]), 0.01)
                          for i in both_t]
                loss_rows.append((d, rt, len(s_r), len(s_t), len(s_t) - len(s_r), len(s_r - s_t),
                                  sorted(s_t - s_r), len(both_t), tr / tt_ if tt_ > 0 else None,
                                  statistics.median(ratios) if ratios else None, bool(pr)))
    if a.paired_ids:
        return
    L.append("## Reconstruction loss (ours vs. lean-smt)\n")
    L.append("loss = solved(trust) − solved(reconstructing). \"recon only\" = solved only with "
             "reconstruction (trust run timed out or was slower; noise). Time ratio = reconstructing / trust "
             "on the problems both modes solve: ratio of the totals, and median of per-problem ratios "
             "(net times floored at 0.01 s). \"paired\": the times come from a re-run of exactly these "
             "problems with both modes interleaved (`run.py --interleave`, `<suite>-paired-<tool>/`), so "
             "both see the same machine load; otherwise from the separate runs above.\n")
    L.append("| suite | tool | solved recon | solved trust | **loss** | recon only | both | total-time ratio | median ratio | paired |")
    L.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---|")
    for (d, t, sr, st, loss, ronly, lost, both, tot, med, paired) in loss_rows:
        L.append(f"| {d} | `{t}` | {sr} | {st} | **{loss}** | {ronly} | {both} | {fmt_ratio(tot)} | "
                 f"{fmt_ratio(med)} | {'yes' if paired else 'no'} |")
    L.append("\nProblems lost to reconstruction (solved by trust only):\n")
    for (d, t, sr, st, loss, ronly, lost, both, tot, med, _) in loss_rows:
        if lost:
            L.append(f"- {d}, `{t}` ({len(lost)}): " + ", ".join(f"`{x}`" for x in lost))
    L.append("\n## lean-auto failure classes (all suites)\n")
    L.append("Classified from the first error message; one example each.\n")
    L.append("| tool | class | count | example |")
    L.append("|---|---|---:|---|")
    for t in TOOLS:
        for c, n in fail_classes.get(t, Counter()).most_common():
            ex = examples[(t, c)].replace("|", "\\|")
            L.append(f"| `{t}` | {c} | {n} | {ex} |")
    L.append(NOTES)
    if a.notes:
        L.append("\n" + Path(a.notes).read_text())
    out = final / "COMPARISON.md"
    out.write_text("\n".join(L) + "\n")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
