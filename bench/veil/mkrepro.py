#!/usr/bin/env python3
"""Turn a goal dumped by `veil_bench_wrap` (VEIL_BENCH_GOALS) into a standalone repro for our project.

Drops Veil's state-representation binders (ρ σ χ χ_rep χ_rep_lawful σ_sub ρ_sub; the goal handed
to the solver does not use them), renames dotted binder names (`st.round` -> `st_round`), and
writes `import Smgmt` + the theorem, closed by `smt`. Run the result with the cvc5 options Veil
uses: `SMT_CVC5_PATH=bench/veil/cvc5-args.sh VEIL_BENCH_CVC5_ARGS="--finite-model-find ..."
lake env lean <file>`.

  python3 bench/veil/mkrepro.py <goal.lean> <out.lean> "<comment>" [--timeout 10] [--solver-args "…"]
         [--trace]

`--solver-args` writes `set_option smt.solverArgs "…"` into the file (then no wrapper is needed;
`--veil-args` = Veil's cvc5 options, as in run_veil.py). lean-smt's `distinctN [c₁, …, cₙ]` (Veil's
enum distinctness facts; not available outside Veil) becomes the conjunction of the pairwise
disequalities `cᵢ ≠ cⱼ` -- what VeilBench's term handler gives the solver and its `@[smt_replay]`
rules give `grind`.
"""
import argparse
import re


def drop_binder(body: str, name: str) -> str:
    """Remove the bracketed binder `(name : …)` / `[name : …]` (balanced)."""
    m = re.search(r"[\(\[]" + re.escape(name) + r" :", body)
    if not m:
        return body
    open_c = body[m.start()]
    close_c = ")" if open_c == "(" else "]"
    depth, i = 0, m.start()
    while i < len(body):
        c = body[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                break
        i += 1
    assert body[i] == close_c
    j = i + 1
    while j < len(body) and body[j] in " \n":
        j += 1
    return body[:m.start()] + body[j:]


def split_top(s: str) -> list[str]:
    """Split at top-level commas."""
    out, depth, cur = [], 0, ""
    for c in s:
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        if c == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        out.append(cur.strip())
    return out


def expand_distinct(body: str) -> str:
    """`distinctN [a, b, c]` ↦ `(a ≠ b ∧ a ≠ c ∧ b ≠ c)` (`True` for < 2 elements)."""
    while True:
        m = re.search(r"\bdistinctN\s*\[", body)
        if not m:
            return body
        i = m.end() - 1
        depth = 0
        for j in range(i, len(body)):
            if body[j] in "([{":
                depth += 1
            elif body[j] in ")]}":
                depth -= 1
                if depth == 0:
                    break
        xs = split_top(body[i + 1:j])
        ne = [f"{a} ≠ {b}" for k, a in enumerate(xs) for b in xs[k + 1:]]
        rep = "(" + " ∧ ".join(ne) + ")" if ne else "True"
        body = body[:m.start()] + rep + body[j + 1:]


VEIL_ARGS = ("--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint "
             "--simplification=none")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("comment")
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--solver-args", default=None)
    ap.add_argument("--veil-args", action="store_true", help="--solver-args <Veil's cvc5 options>")
    ap.add_argument("--trace", action="store_true",
                    help="enable trace.smgmt, trace.smgmt.reconstruct, trace.smgmt.normalize, trace.smgmt.profile")
    a = ap.parse_args()
    src, dst, comment = a.src, a.dst, a.comment
    sargs = VEIL_ARGS if a.veil_args else a.solver_args
    text = open(src).read()
    name = re.search(r"theorem (\S+) :", text).group(1)
    body = text.split(":\n", 1)[1].rsplit(":= by", 1)[0]
    body = re.sub(r"∀ \(ρ σ ([^:]*): Type\)", r"∀ (\1: Type)", body, count=1)
    for b in ["χ", "χ_rep", "χ_rep_lawful", "σ_sub", "ρ_sub"]:
        body = drop_binder(body, b)
    body = re.sub(r"\b([a-z][\w']*)\.([A-Za-z_][A-Za-z0-9_]*)", r"\1_\2", body)
    # enum constructor binders of capitalised enum types (`EnactorPC_Enum.Receive`)
    body = re.sub(r"\b([A-Z][A-Za-z0-9_]*_Enum)\.([A-Za-z_][A-Za-z0-9_]*)", r"\1_\2", body)
    body = expand_distinct(body)
    # `OfNat.ofNat 0` (printed with pp.coercions false) re-elaborates to a nested
    # `OfNat.ofNat (OfNat.ofNat 0)`: print the plain literal (as bench/veil-main/slow/mkslow.py)
    body = re.sub(r"\bOfNat\.ofNat (\d+)\b", r"(\1)", body)
    # the leading binder group (sorts, state fields) becomes the theorem's parameters: our `smt`
    # mishandles an existential goal over a sort that is a local introduced in the proof
    # (repros/minimal.lean (2))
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
    leftovers = sorted(set(re.findall(r"\b[A-Z]\w*\.State\b|\bVeil\.\w+", body)))
    with open(dst, "w") as f:
        opts = f"set_option smt.timeout {a.timeout} in\n"
        if sargs:
            opts = f'set_option smt.solverArgs "{sargs}" in\n' + opts
        if a.trace:
            opts = ("set_option trace.smgmt true in\nset_option trace.smgmt.reconstruct true in\n"
                    "set_option trace.smgmt.normalize true in\nset_option trace.smgmt.profile true in\n") + opts
        f.write(f"import Smgmt\n/-! {comment}\n(goal of Veil discharger `{name}`) -/\n\nset_option linter.unusedVariables false\n"
                # Veil elaborates `if ∃ …` etc. with `Classical.propDecidable`
                f"open Classical\n\n"
                f"{opts}theorem {name}\n  {params} :\n{body.strip()}\n := by\n  intros\n  smt\n")
    if leftovers:
        print("warning: still mentions", leftovers)


if __name__ == "__main__":
    main()
