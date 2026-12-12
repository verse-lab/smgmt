#!/usr/bin/env python3
"""bench/veil/mkrepro.py, but keeping Veil's `distinctN [...]` facts (lean-smt's definitions are
copied into the repro, in the root namespace, as in smgmt's Tests/Foreign.lean), so that smgmt
sees them as in Veil (`Smgmt/Foreign.lean`). Same arguments as bench/veil/mkrepro.py."""
import re
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
mod = runpy.run_path(str(HERE.parent / "veil" / "mkrepro.py"), run_name="mkrepro_lib")
main = mod["main"]
main.__globals__["expand_distinct"] = lambda body: body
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
if __name__ == "__main__":
    main()
    dst = Path(sys.argv[2])
    s = dst.read_text()
    s = s.replace("import Smgmt\n", "import Smgmt\n" + DEFS, 1)
    dst.write_text(s)
