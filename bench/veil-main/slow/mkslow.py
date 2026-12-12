#!/usr/bin/env python3
"""Standalone (Veil-free) copies of the goals listed in vcs.txt, for timing smgmt and lean-smt on
the same statement on Lean v4.35 and v4.37 (bench/veil-main/slow/run_slow.py).

Source: the goals dumped by `veil_bench_wrap` in a previous 10 s run of bench/veil-main/run.py
--hook (GOALS: bench-out/veil-main/raw-10s/smgmt/goals; the goal
handed to the discharger, closed over its local context). The statement is transformed as in
bench/veil/mkrepro.py (drop Veil's state-representation binders, `st.x` -> `st_x`, the leading
binder group becomes the theorem's parameters, `OfNat.ofNat n` -> `n`) but keeps `distinctN [...]` (lean-smt's definition;
for smgmt copied into the file, as in bench/veil-main/mkrepro_distinct.py). Per goal:

Each file first introduces as many binders as the discharger's local context had (`hyps` in
GOALS/../<example>.calls.jsonl, minus the dropped binders): `veil_intro <n>`.

  <id>.smgmt.lean   `import Smgmt.Core`; `smgmt` with Veil's smgmt options
                    (smt.timeout 10, smt.reconstructTimeout 10000, Veil's cvc5 options)
  <id>.recon.lean   `import Smt`; lean-smt as Veil calls it with `veil.smt.trust false`
  <id>.trust.lean   the same with `trust := true` (lean-smt's default in Veil)

lean-smt gets every `Prop` hypothesis (not `Nonempty`/`Inhabited`) as Veil's `getPropsInContext`
does, `(model := true) (timeout := some 10)` and Veil's extra cvc5 options. Each file prints
`TIMED_TACTIC <ok|fail> <ms>` (the tactic) and `TIMED_T0`/`TIMED_T1` (monotonic ns around the
whole theorem: tactic + kernel check; run with -DElab.async=false).

  python3 bench/veil-main/slow/mkslow.py
"""
import json
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
GOALS = ROOT / "bench-out" / "veil-main" / "raw-10s" / "smgmt" / "goals"
mk = runpy.run_path(str(HERE.parent.parent / "veil" / "mkrepro.py"), run_name="mkrepro_lib")
drop_binder = mk["drop_binder"]
VEIL_ARGS = mk["VEIL_ARGS"]

DEFS = """
def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)
"""

TIMED = """
open Lean Elab Tactic in
elab "timed " t:tacticSeq : tactic => do
  let t0 ← IO.monoNanosNow
  try
    evalTactic t
    IO.println s!"TIMED_TACTIC ok {((← IO.monoNanosNow) - t0) / 1000000}"
  catch e =>
    IO.println s!"TIMED_TACTIC fail {((← IO.monoNanosNow) - t0) / 1000000}"
    throw e

-- Introduce binders until the local context has `n` (non-auxiliary) declarations: the dumped
-- goal was closed over Veil's local context of that size, the rest of it is the goal proper.
open Lean Elab Tactic Meta in
elab "veil_intro " n:num : tactic => do
  let g ← getMainGoal
  let have_ := (← g.getDecl).lctx.foldl (fun k d => if d.isImplementationDetail then k else k + 1) 0
  let (_, g) ← g.introNP (n.getNat - have_)
  replaceMainGoal [g]
"""

LEANSMT = """
-- lean-smt as Veil's `mkVeilSmtTactic` calls it: every `Prop` hypothesis (not `Nonempty` /
-- `Inhabited`) by name, Veil's cvc5 options. The hypotheses are renamed `vh<i>` (the binder
-- names of the dumped goal may repeat).
set_option hygiene false in
open Lean Elab Tactic Meta in
elab "veil_like_smt " tr:ident : tactic => do
  let g ← getMainGoal
  let decls := (← g.getDecl).lctx.decls.toList.filterMap id
  let mut g := g
  let mut ids : Array Ident := #[]
  let mut i := 0
  for d in decls do
    if d.isImplementationDetail then continue
    let keep ← g.withContext do
      let ty ← whnf d.type
      if ty.isAppOf ``Nonempty || ty.isAppOf ``Inhabited then return false
      isProp ty
    if keep then
      let n := Name.mkSimple s!"vh{i}"
      g ← g.rename d.fvarId n
      ids := ids.push (mkIdent n)
      i := i + 1
  replaceMainGoal [g]
  let eb := mkIdent (if tr.getId == `true then `false else `true)
  -- (one line: the configuration items must be to the right of `smt`)
  evalTactic (← `(tactic| open Classical in smt (trust := $tr) (embedBool := $eb) (model := true) (timeout := some 10) (extraSolverOptions := [("finite-model-find", "true"), ("nl-ext-tplanes", "true"), ("enum-inst-interleave", "true")]) [$[$ids:ident],*]))
"""


def statement(src: Path) -> tuple[str, str, str, int]:
    text = src.read_text()
    name = re.search(r"theorem (\S+) :", text).group(1)
    body = text.split(":\n", 1)[1].rsplit(":= by", 1)[0]
    body, n = re.subn(r"∀ \(ρ σ ([^:]*): Type\)", r"∀ (\1: Type)", body, count=1)
    dropped = 2 * n
    for b in ["χ", "χ_rep", "χ_rep_lawful", "σ_sub", "ρ_sub"]:
        b2 = drop_binder(body, b)
        dropped += b2 != body
        body = b2
    body = re.sub(r"\b([a-z][\w']*)\.([A-Za-z_][A-Za-z0-9_]*)", r"\1_\2", body)
    body = re.sub(r"\b([A-Z][A-Za-z0-9_]*_Enum)\.([A-Za-z_][A-Za-z0-9_]*)", r"\1_\2", body)
    # `OfNat.ofNat 0` (printed with pp.coercions false) re-elaborates to a nested
    # `OfNat.ofNat (OfNat.ofNat 0)`; the literal `0` elaborates to Veil's term
    body = re.sub(r"\bOfNat\.ofNat (\d+)\b", r"(\1)", body)
    params = ""
    b = body.lstrip()
    if b.startswith("∀ "):
        depth = 0
        for i, c in enumerate(b):
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif c == "," and depth == 0:
                params, body = b[2:i], b[i + 1:]
                break
    left = sorted(set(re.findall(r"\b[A-Z]\w*\.State\b|\bVeil\.\w+|\bIsSub\w+", body + params)))
    if left:
        print(f"warning: {src.name} still mentions {left}")
    return name, params, body.strip(), dropped


def theorem(name: str, params: str, body: str, tac: str) -> str:
    return ("#eval show IO Unit from do IO.println s!\"TIMED_T0 {← IO.monoNanosNow}\"\n\n"
            f"theorem {name}\n  {params} :\n{body}\n := by\n  timed\n    {tac}\n\n"
            "#eval show IO Unit from do IO.println s!\"TIMED_T1 {← IO.monoNanosNow}\"\n")


def main() -> None:
    for line in (HERE / "vcs.txt").read_text().splitlines():
        line = line.split("#")[0].split()
        if not line:
            continue
        ex, disch = line[0], line[1]
        name, params, body, dropped = statement(GOALS / ex / f"{disch}.lean")
        calls = [json.loads(l) for l in (GOALS.parent / f"{ex}.calls.jsonl").read_text().splitlines()]
        nctx = [c["hyps"] for c in calls if c["discharger"] == disch][0] - dropped
        gid = f"{ex.removeprefix('Examples_')}__{disch}"
        head = f"/-! goal of Veil discharger `{disch}` ({ex}), from the goals of the 10 s run -/\n"
        common = "\nset_option linter.unusedVariables false\nopen Classical\n"
        (HERE / f"{gid}.smgmt.lean").write_text(
            "import Smgmt.Core\n" + head + DEFS + TIMED + common +
            f'set_option smt.solverArgs "{VEIL_ARGS}"\nset_option smt.timeout 10\n'
            "set_option smt.reconstructTimeout 10000\n\n" +
            theorem(name, params, body, f"veil_intro {nctx}\n    smgmt"))
        for mode, tr in (("recon", "false"), ("trust", "true")):
            (HERE / f"{gid}.{mode}.lean").write_text(
                "import Smt\n" + head + TIMED + LEANSMT + common + "\n" +
                theorem(name, params, body, f"veil_intro {nctx}\n    veil_like_smt {tr}"))
        print(gid)


if __name__ == "__main__":
    main()
