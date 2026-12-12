#!/usr/bin/env python3
"""Generate bench/scaling_problems.lean: parametric problem families of size n.

  python3 bench/gen_scaling.py                       # default sizes
  python3 bench/gen_scaling.py --sizes 1,2,4 --out /tmp/x.lean
  python3 bench/gen_scaling.py --sizes 64,128,256 --deep-from 64 --out bench/scaling_problems_deep.lean

Problem ids are `scale_<family>_<n>`, the category is the family name. The file uses the marker
format of bench/problems.lean, so `bench/run.py --problems bench/scaling_problems.lean` runs it.

Every instance is TRUE BY CONSTRUCTION (the reason is given in each family's docstring) and
carries a manual `@proof` (a generated, size-linear tactic script), which
`run.py --elab-check` checks on v4.37.0-rc1. So no instance is false, whatever the tools say.
"""
from __future__ import annotations

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SIZES = [1, 2, 4, 8, 16, 32, 64, 128, 256]


def block(pid: str, cat: str, stmt: str, proof: str, uses=(), defs=(), lemmas=(), note=""):
    L = [f"-- @problem {pid}", f"-- @category {cat}"]
    if uses:
        L.append("-- @uses " + ", ".join(uses))
    if defs:
        L.append("-- @defs " + ", ".join(defs))
    if lemmas:
        L.append("-- @lemmas " + ", ".join(lemmas))
    if note:
        L.append("-- @note " + note)
    L.append(stmt.rstrip())
    L.append("-- @proof")
    # big instances exceed the default heartbeat / recursion limits in the manual proof
    L.append("  set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in")
    L.append(proof.rstrip())
    L.append("-- @end")
    return "\n".join(L)


def wrap_binders(names: list[str], ty: str, per_line: int = 16) -> str:
    """`(a b c : T)` groups, at most `per_line` names each, one group per line."""
    out = []
    for i in range(0, len(names), per_line):
        out.append(f"({' '.join(names[i:i + per_line])} : {ty})")
    return "\n    ".join(out)


# ------------------------------------------------------------------------------------ families


def chain(n: int):
    """Loop-counter style chain x0 < x1 < ... < xn over Nat, in three syntactic forms
    (`x_i < x_{i+1}`, `x_i + 1 ≤ x_{i+1}`, and with truncated subtraction `x_{i+1} - x_i ≥ 1`,
    which over Nat is equivalent to x_i < x_{i+1}).
    TRUE: each step adds at least 1, so x_n ≥ x_0 + n, hence x_n - x_0 ≥ n (no truncation since
    x_0 ≤ x_n) and x_0 < x_n (n ≥ 1)."""
    xs = [f"x{i}" for i in range(n + 1)]
    hyps = []
    for i in range(n):
        a, b = xs[i], xs[i + 1]
        form = [f"{a} < {b}", f"{b} - {a} ≥ 1", f"{a} + 1 ≤ {b}"][i % 3]
        hyps.append(f"(h{i} : {form})")
    stmt = (wrap_binders(xs, "Nat") + "\n    " + "\n    ".join(hyps) +
            f" :\n    {xs[n]} - {xs[0]} ≥ {n} ∧ {xs[0]} < {xs[n]}")
    return stmt, "  omega", {}


def frame(n: int):
    """Heap h : Int → Int, n writes `upd H a v` at addresses base+1, ..., base+n (all distinct),
    with `upd` uninterpreted and only the two read-over-write axioms as (∀) hypotheses.
    Goal: an address p < base is unchanged (frame), and the first written cell base+1 still holds
    v1 (it is overwritten by none of the later writes, whose addresses are base+k, k ≥ 2).
    TRUE: the axioms are exactly the read-over-write laws; base+k ≠ p and base+k ≠ base+1 for
    k ≥ 2 are linear facts. Needs n instances of hupd2 for the first conjunct, n-1 of hupd2 and
    one of hupd1 for the second."""
    vs = [f"v{i}" for i in range(1, n + 1)]
    H = "h"
    for i in range(1, n + 1):
        H = f"(upd {H} (base + {i}) v{i})" if i < n else f"upd {H} (base + {i}) v{i}"
    stmt = ("(upd : (Int → Int) → Int → Int → (Int → Int))\n"
            "    (hupd1 : ∀ (h : Int → Int) (a v : Int), upd h a v a = v)\n"
            "    (hupd2 : ∀ (h : Int → Int) (a v b : Int), a ≠ b → upd h a v b = h b)\n"
            "    (h : Int → Int) (base p : Int) (hp : p < base)\n    " +
            wrap_binders(vs, "Int") +
            f" :\n    ({H}) p = h p ∧\n    ({H}) (base + 1) = v1")
    proof = ("  constructor\n"
             "  · simp (disch := omega) only [hupd2]\n"
             "  · simp (disch := omega) only [hupd2, hupd1]")
    return stmt, proof, {}


def heap(n: int):
    """Same as `frame`, but the heap is an abstract type `Heap` with reader `rd : Heap → Int → Int`
    (no function-typed values; lean-smt cannot translate `Int → Int` arguments).
    TRUE: as for `frame`, with the read-over-write axioms stated for `rd`/`upd`."""
    vs = [f"v{i}" for i in range(1, n + 1)]
    H = "h"
    for i in range(1, n + 1):
        H = f"(upd {H} (base + {i}) v{i})" if i < n else f"upd {H} (base + {i}) v{i}"
    stmt = ("(Heap : Type) (rd : Heap → Int → Int) (upd : Heap → Int → Int → Heap)\n"
            "    (hupd1 : ∀ (h : Heap) (a v : Int), rd (upd h a v) a = v)\n"
            "    (hupd2 : ∀ (h : Heap) (a v b : Int), a ≠ b → rd (upd h a v) b = rd h b)\n"
            "    (h : Heap) (base p : Int) (hp : p < base)\n    " +
            wrap_binders(vs, "Int") +
            f" :\n    rd ({H}) p = rd h p ∧\n    rd ({H}) (base + 1) = v1")
    proof = ("  constructor\n"
             "  · simp (disch := omega) only [hupd2]\n"
             "  · simp (disch := omega) only [hupd2, hupd1]")
    return stmt, proof, {}


def append(n: int):
    """L1 = xs1, L_k = L_{k-1} ++ xs_k, reversed when k is even (a buffer that is extended and
    flipped n-1 times). Goal: an element of xs1 is in L_n, and |L_n| = Σ |xs_k|.
    TRUE: append and reverse preserve membership of all elements and lengths add up
    (List.mem_append, List.mem_reverse, List.length_append, List.length_reverse; ~n instances each)."""
    xs = [f"xs{i}" for i in range(1, n + 1)]
    L = "xs1"
    for k in range(2, n + 1):
        L = f"({L} ++ xs{k})"
        if k % 2 == 0:
            L = f"{L}.reverse"
    total = " + ".join(f"xs{i}.length" for i in range(1, n + 1))
    stmt = (wrap_binders(xs, "List Int") + " (x : Int) (hx : x ∈ xs1) :\n"
            f"    x ∈ {L} ∧\n    ({L}).length = {total}")
    lemmas = ["List.mem_append", "List.mem_reverse", "List.length_append", "List.length_reverse"]
    proof = ("  constructor\n"
             "  · simp only [List.mem_append, List.mem_reverse, hx, true_or]\n"
             "  · simp only [List.length_append, List.length_reverse] <;> omega")
    return stmt, proof, {"lemmas": lemmas}


def unroll(n: int):
    """User-defined recursive sum `usum` on an explicit list literal [x1, ..., xn] of variables,
    i.e. a fully unrolled n-iteration accumulation loop.
    TRUE: n unfoldings of the two defining equations of `usum` give x1 + (x2 + (... + 0))."""
    xs = [f"x{i}" for i in range(1, n + 1)]
    stmt = (wrap_binders(xs, "Int") + " :\n"
            f"    usum [{', '.join(xs)}] = {' + '.join(xs)}")
    return stmt, "  simp only [usum]; omega", {"uses": ["usum"], "defs": ["usum"]}


def noise(n: int):
    """Small true goal (f a + f (a+1) ≥ 0 from ∀ x, f x ≥ 0) plus n irrelevant hypotheses over the
    same symbols f, g, a: ∀-quantified ones (`g (x+i) ≤ f x + i`, `f x = g y → g (x+i) = f (y+i)`)
    and ground ones (`f (a+i) ≥ g (a-i)`), cycling through the three forms.
    TRUE: the goal follows from hf alone (2 instances). The noise is also consistent (f = g = 0
    satisfies every noise hypothesis, as i ≥ 1), so no tool can win by finding a contradiction."""
    hyps = []
    for i in range(1, n + 1):
        form = [f"∀ x, g (x + {i}) ≤ f x + {i}",
                f"∀ x y, f x = g y → g (x + {i}) = f (y + {i})",
                f"f (a + {i}) ≥ g (a - {i})"][i % 3]
        hyps.append(f"(n{i} : {form})")
    stmt = ("(f g : Int → Int) (a : Int) (hf : ∀ x, f x ≥ 0)\n    " + "\n    ".join(hyps) +
            " :\n    f a + f (a + 1) ≥ 0")
    return stmt, "  have := hf a; have := hf (a + 1); omega", {}


def cases(n: int):
    """Unrolled loop computing the running maximum m_k = if m_{k-1} < x_k then x_k else m_{k-1}
    (SSA: one equation per iteration), with x_k ≤ B for all k. Goal: m_n ≤ B, x1 ≤ m_n, x_n ≤ m_n.
    TRUE: by induction on k, m_k = max(x1..xk); every `if` must be split (~n case splits; the
    invariant x1 ≤ m_k ∧ m_k ≤ B is preserved by both branches)."""
    xs = [f"x{i}" for i in range(1, n + 1)]
    ms = [f"m{i}" for i in range(1, n + 1)]
    hyps = ["(hb1 : x1 ≤ B)", "(e1 : m1 = x1)"]
    for k in range(2, n + 1):
        hyps.append(f"(hb{k} : x{k} ≤ B) (e{k} : m{k} = if m{k-1} < x{k} then x{k} else m{k-1})")
    stmt = ("(B : Int) " + wrap_binders(xs, "Int") + "\n    " + wrap_binders(ms, "Int") +
            "\n    " + "\n    ".join(hyps) + f" :\n    m{n} ≤ B ∧ x1 ≤ m{n} ∧ x{n} ≤ m{n}")
    P = ["  have c1 : m1 ≤ B ∧ x1 ≤ m1 := by omega"]
    for k in range(2, n + 1):
        P.append(f"  have c{k} : m{k} ≤ B ∧ x1 ≤ m{k} := by rw [e{k}]; split <;> omega")
    if n == 1:
        P.append("  omega")
    else:
        P.append(f"  have : x{n} ≤ m{n} := by rw [e{n}]; split <;> omega")
        P.append("  omega")
    return stmt, "\n".join(P), {}


def quant(n: int):
    """Inference chain over n+1 predicates: P_i x → P_{i+1} (x + 1), and P0 a.
    Goal: P_n (a + n). TRUE: n modus-ponens steps; E-matching must go n levels deep
    (instance i is triggered by the term P_i (a + i) produced by instance i-1)."""
    ps = [f"P{i}" for i in range(n + 1)]
    hyps = [f"(h{i} : ∀ x, P{i} x → P{i+1} (x + 1))" for i in range(n)]
    stmt = (wrap_binders(ps, "Int → Prop") + " (a : Int) (ha : P0 a)\n    " +
            "\n    ".join(hyps) + f" :\n    P{n} (a + {n})")
    P = ["  have q0 : P0 (a + 0) := by simpa using ha"]
    for i in range(1, n + 1):
        P.append(f"  have q{i} : P{i} (a + {i}) := by "
                 f"have := h{i-1} _ q{i-1}; rwa [show a + {i-1} + 1 = a + {i} by omega] at this")
    P.append(f"  exact q{n}")
    return stmt, "\n".join(P), {}


FAMILIES = {
    "chain": chain, "frame": frame, "heap": heap, "append": append, "unroll": unroll,
    "noise": noise, "cases": cases, "quant": quant,
}

PREAMBLES = """\
-- @preamble deep
-- Only for statements whose nesting depth exceeds the default maxRecDepth (n >= 256, frame and
-- append): without it the *statement* does not elaborate. It also applies to the tactic run.
set_option maxRecDepth 100000
-- @end

-- @preamble usum
def usum : List Int → Int
  | [] => 0
  | x :: xs => x + usum xs
-- @end
"""

HEADER = """\
/-
GENERATED by bench/gen_scaling.py -- do not edit. Scaling families (size n), marker format as in
bench/problems.lean; ids `scale_<family>_<n>`, category = family.
Every instance is true by construction (see the family docstrings in gen_scaling.py) and has a
manual size-linear `@proof`, checked by `python3 bench/run.py --problems bench/scaling_problems.lean
--elab-check`.
-/
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", default=",".join(map(str, DEFAULT_SIZES)))
    ap.add_argument("--families", default=",".join(FAMILIES))
    ap.add_argument("--out", default=str(ROOT / "bench" / "scaling_problems.lean"))
    ap.add_argument("--deep-from", type=int, default=10**9,
                    help="use preamble `deep` (maxRecDepth 100000) for every instance with n >= this "
                         "(default: only where the statement needs it)")
    a = ap.parse_args()
    sizes = [int(s) for s in a.sizes.split(",") if s.strip()]
    parts = [HEADER, PREAMBLES]
    count = 0
    for fam in a.families.split(","):
        fn = FAMILIES[fam]
        parts.append(f"-- {'=' * 70} {fam}\n-- " + fn.__doc__.strip().replace("\n", "\n--") + "\n")
        for n in sizes:
            stmt, proof, extra = fn(n)
            if (fam in ("frame", "heap", "append") and n >= 256) or n >= a.deep_from:
                extra = dict(extra, uses=extra.get("uses", []) + ["deep"],
                             note="uses preamble `deep` (maxRecDepth 100000)")
            parts.append(block(f"scale_{fam}_{n}", fam, stmt, proof, **extra))
            count += 1
    Path(a.out).write_text("\n\n".join(parts) + "\n")
    print(f"wrote {a.out}: {count} problems")


if __name__ == "__main__":
    main()
