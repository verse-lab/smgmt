#!/usr/bin/env python3
"""Convert SMT-LIB 2 benchmarks (UF + linear integer arithmetic, quantified) into problem
entries for bench/run.py (marker format: see the top of bench/problems.lean).

  python3 -I bench/smtlib2lean.py FILE.smt2 ...            # print entries to stdout
  python3 -I bench/smtlib2lean.py --stats DIR > stats.tsv  # convert everything, one TSV row
                                                           #  per file (ok / skip reason)

The input is untrusted text: it is only tokenized and parsed, never executed.

Translation (one theorem per file; the goal is `False`):
  * `(declare-sort S 0)`       -> binder `(S : Type)`, plus `[Nonempty S]` unless some declared
                                  constant has sort S
  * `(declare-fun f (A B) R)`  -> binder `(f : A → B → R)`; `Bool` becomes `Prop`
  * `(assert t)`               -> hypothesis binder `(hK : t)`
  * `define-fun` (with or without arguments) and `let` are inlined (macro expansion);
    files whose inlined size explodes are skipped
  * `ite` on terms -> `if c then a else b` (needs `open Classical`, preamble `smtlib_classical`);
    `ite` on formulas -> `(c → a) ∧ (¬c → b)`
  * `=` on Bool -> `↔`; n-ary `=`, `distinct`, `<`... are expanded pairwise/chained
  * `div`/`mod` only with a non-zero numeral divisor (SMT-LIB's div/mod are Euclidean, as Lean's
    `Int./`/`%` (`Int.ediv`/`Int.emod`) for a non-zero divisor); `abs x` -> `((Int.natAbs x : Nat) : Int)`
  * annotations `(! t :named n :pattern ...)` -> `t`
Skipped: Real/Array/BitVec/datatypes, parametric sorts, push/pop, unknown symbols, status != unsat.
"""
from __future__ import annotations

import os
import re
import sys
from dataclasses import dataclass

sys.setrecursionlimit(100000)


class Skip(Exception):
    pass


# --------------------------------------------------------------------------- s-expressions


class Sym(str):
    pass


class Kw(str):
    pass


class Str(str):
    pass


class Dec(str):      # decimal / hex / binary literal (not supported in terms)
    pass


TOKEN = re.compile(r'\s+|;[^\n]*|(\()|(\))|\|([^|]*)\||"((?:[^"]|"")*)"|([^\s()|";]+)')


def parse_sexprs(text: str) -> list:
    stack: list[list] = [[]]
    pos = 0
    n = len(text)
    while pos < n:
        m = TOKEN.match(text, pos)
        if not m:
            raise Skip(f"lex error at {pos}")
        pos = m.end()
        if m.group(1):
            stack.append([])
        elif m.group(2):
            if len(stack) == 1:
                raise Skip("unbalanced )")
            e = stack.pop()
            stack[-1].append(e)
        elif m.group(3) is not None:
            stack[-1].append(Sym(m.group(3)))
        elif m.group(4) is not None:
            stack[-1].append(Str(m.group(4)))
        elif m.group(5):
            t = m.group(5)
            if t.startswith(":"):
                stack[-1].append(Kw(t))
            elif re.fullmatch(r"[0-9]+", t):
                stack[-1].append(int(t))
            elif re.fullmatch(r"[0-9]+\.[0-9]+|#x[0-9a-fA-F]+|#b[01]+", t):
                stack[-1].append(Dec(t))
            else:
                stack[-1].append(Sym(t))
    if len(stack) != 1:
        raise Skip("unbalanced (")
    return stack[0]


# --------------------------------------------------------------------------- names

LEAN_RESERVED = set("""
at by do else end export fun from have if import in instance let match mut namespace open
show then theorem universe variable where with section structure class inductive def example
abbrev axiom opaque deriving extends macro syntax local private protected partial unsafe
noncomputable calc suffices obtain nomatch nofun return for unless try catch finally break
continue mutual attribute set_option sorry this Type Prop Sort forall exists fun λ
Int Nat True False Not And Or Iff Eq Ne ite dite Nonempty Classical Decidable decide id
Bool true false rfl HEq Exists Function natAbs termination_by decreasing_by omit include
""".split())


class Namer:
    def __init__(self):
        self.used: set[str] = set(LEAN_RESERVED)
        self.counter = 0

    @staticmethod
    def clean(s: str) -> str:
        c = re.sub(r"[^A-Za-z0-9_]", "_", s)
        c = re.sub(r"_+", "_", c)
        if not c or not c[0].isalpha():
            c = "s" + c
        return c

    def fresh(self, s: str) -> str:
        base = self.clean(s)
        if re.fullmatch(r"h[0-9]+", base):   # hypothesis names
            base = base + "_"
        name = base
        k = 1
        while name in self.used:
            name = f"{base}_{k}"
            k += 1
        self.used.add(name)
        return name

    def bound(self, s: str) -> str:
        """Bound variable: a globally unique name (no capture when inlining lets/macros)."""
        self.counter += 1
        return self.fresh(f"{self.clean(s)}_{self.counter}")


# --------------------------------------------------------------------------- translation

INT, BOOL = "Int", "Bool"


@dataclass
class Fun:
    lean: str
    args: list[str]
    ret: str


@dataclass
class Macro:
    params: list[tuple[str, str]]   # (smt name, sort)
    ret: str
    body: object


@dataclass
class Expr:          # let-bound / bound variable / inlined value
    text: str
    sort: str


def balanced(op: str, xs: list[str], unit: str) -> str:
    """`x1 op x2 op ...` as a balanced tree (a flat chain of hundreds of conjuncts exceeds Lean's
    maxRecDepth)."""
    if not xs:
        return unit
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 8:
        return "(" + f" {op} ".join(xs) + ")"
    k = len(xs) // 2
    return f"({balanced(op, xs[:k], unit)} {op} {balanced(op, xs[k:], unit)})"


class Translator:
    def __init__(self, max_bytes: int):
        self.namer = Namer()
        self.sorts: dict[str, str] = {}     # smt sort name -> lean name
        self.funs: dict[str, Fun] = {}
        self.macros: dict[str, Macro] = {}
        self.decls: list[tuple[str, str]] = []  # (kind, text) in order
        self.hyps: list[str] = []
        self.status = None
        self.source = ""
        self.uses_ite = False
        self.nquant = 0
        self.max_bytes = max_bytes
        self.size = 0

    # --- sorts
    def sort(self, s) -> str:
        if isinstance(s, list):
            raise Skip(f"parametric/indexed sort {render(s)[:40]}")
        if s in ("Int", "Bool"):
            return str(s)
        if s in self.sorts:
            return self.sorts[s]
        if s in ("Real", "Array", "String", "RegLan", "RoundingMode", "Float32", "Float64"):
            raise Skip(f"sort {s}")
        raise Skip(f"unknown sort {s}")

    def lean_sort(self, s: str) -> str:
        return "Prop" if s == BOOL else s

    # --- terms; returns (text, sort). `env` maps smt symbols to Expr.
    def term(self, t, env: dict) -> tuple[str, str]:
        r = self._term(t, env)
        self.size += len(r[0])
        if self.size > self.max_bytes:
            raise Skip("inlined term too large")
        return r

    def _term(self, t, env):
        if isinstance(t, int) and not isinstance(t, bool):
            return str(t), INT
        if isinstance(t, Dec):
            raise Skip(f"non-integer literal {t}")
        if isinstance(t, (Kw, Str)):
            raise Skip(f"unexpected token {t}")
        if isinstance(t, Sym):
            if t in env:
                e = env[t]
                return e.text, e.sort
            if t == "true":
                return "True", BOOL
            if t == "false":
                return "False", BOOL
            if t in self.funs:
                f = self.funs[t]
                if f.args:
                    raise Skip(f"partial application of {t}")
                return f.lean, f.ret
            if t in self.macros:
                m = self.macros[t]
                if m.params:
                    raise Skip(f"partial application of macro {t}")
                return self.term(m.body, {})
            raise Skip(f"unknown symbol {t}")
        if not t:
            raise Skip("empty application")
        head, args = t[0], t[1:]
        if isinstance(head, list):
            raise Skip(f"indexed/qualified head {render(head)[:40]}")
        if head == "!":
            return self.term(args[0], env)
        if head in ("forall", "exists"):
            return self.quant(head, args, env)
        if head == "let":
            env2 = dict(env)
            for b in args[0]:
                txt, s = self.term(b[1], env)
                if not re.fullmatch(r"[A-Za-z0-9_.']+|-?[0-9]+|\(.*\)", txt):
                    txt = f"({txt})"
                env2[b[0]] = Expr(txt, s)
            return self.term(args[1], env2)
        if head == "match":
            raise Skip("match")
        a = [self.term(x, env) for x in args]
        txt = [x[0] for x in a]
        srt = [x[1] for x in a]
        if head == "not":
            return f"(¬ {txt[0]})", BOOL
        if head == "and":
            return balanced("∧", txt, "True"), BOOL
        if head == "or":
            return balanced("∨", txt, "False"), BOOL
        if head == "=>":
            return "(" + " → ".join(txt) + ")", BOOL   # → is right associative, as SMT-LIB =>
        if head == "xor":
            acc = txt[0]
            for x in txt[1:]:
                acc = f"(¬ ({acc} ↔ {x}))"
            return acc, BOOL
        if head in ("=", "distinct"):
            if len(set(srt)) != 1:
                raise Skip("ill-sorted =")
            op = "↔" if srt[0] == BOOL else "="
            if head == "=":
                parts = [f"({x} {op} {y})" for x, y in zip(txt, txt[1:])]
            else:
                parts = [(f"(¬ ({x} ↔ {y}))" if op == "↔" else f"({x} ≠ {y})")
                         for i, x in enumerate(txt) for y in txt[i + 1:]]
            if srt[0] == INT and all(re.fullmatch(r"-?[0-9]+|\(-[0-9]+\)", x) for x in txt):
                parts = [p.replace("(", "((", 1).replace(f" {op}", f" : Int) {op}", 1) for p in parts]
            return balanced("∧", parts, "True"), BOOL
        if head in ("<", "<=", ">", ">="):
            op = {"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[head]
            parts = [f"({x} {op} {y})" for x, y in zip(txt, txt[1:])]
            if all(re.fullmatch(r"-?[0-9]+|\(-[0-9]+\)", x) for x in txt):
                parts = [p.replace("(", "((", 1).replace(f" {op}", f" : Int) {op}", 1) for p in parts]
            return balanced("∧", parts, "True"), BOOL
        if head == "ite":
            c, x, y = txt
            if srt[1] == BOOL:
                return f"(({c} → {x}) ∧ ((¬ {c}) → {y}))", BOOL
            self.uses_ite = True
            return f"(if {c} then {x} else {y})", srt[1]
        if head == "+":
            return balanced("+", txt, "0"), INT
        if head == "*":
            return "(" + " * ".join(txt) + ")", INT
        if head == "-":
            if len(txt) == 1:
                if isinstance(args[0], int):
                    return f"(-{args[0]})", INT
                return f"(- {txt[0]})", INT
            return "(" + " - ".join(txt) + ")", INT
        if head in ("div", "mod"):
            if len(args) != 2 or not isinstance(args[1], int) or args[1] == 0:
                raise Skip(f"{head} with non-numeral divisor")
            return f"({txt[0]} {'/' if head == 'div' else '%'} {txt[1]})", INT
        if head == "abs":
            return f"(((Int.natAbs {txt[0]} : Nat) : Int))", INT
        if head in self.funs:
            f = self.funs[head]
            if len(args) != len(f.args):
                raise Skip(f"arity mismatch for {head}")
            return "(" + f.lean + " " + " ".join(txt) + ")", f.ret
        if head in self.macros:
            m = self.macros[head]
            if len(args) != len(m.params):
                raise Skip(f"arity mismatch for {head}")
            env2 = {p: Expr(x if re.fullmatch(r"[A-Za-z0-9_.']+|-?[0-9]+|\(.*\)", x) else f"({x})", s)
                    for (p, _), x, s in zip(m.params, txt, srt)}
            return self.term(m.body, env2)
        if head in ("select", "store", "to_real", "to_int", "is_int", "/"):
            raise Skip(f"operator {head}")
        raise Skip(f"unknown function {head}")

    def quant(self, q, args, env):
        self.nquant += 1
        env2 = dict(env)
        bs = []
        for b in args[0]:
            s = self.sort(b[1])
            nm = self.namer.bound(b[0])
            env2[b[0]] = Expr(nm, s)
            bs.append(f"({nm} : {self.lean_sort(s)})")
        body, s = self.term(args[1], env2)
        if s != BOOL:
            raise Skip("non-Bool quantifier body")
        sym = "∀" if q == "forall" else "∃"
        return f"({sym} {' '.join(bs)}, {body})", BOOL

    # --- commands
    def command(self, c):
        if not isinstance(c, list) or not c:
            raise Skip("bad command")
        h = c[0]
        if h == "set-info":
            if c[1] == ":status":
                self.status = str(c[2])
            elif c[1] == ":source":
                self.source = str(c[2])
        elif h in ("set-logic", "set-option", "check-sat", "exit", "get-model", "get-value",
                   "get-info", "get-proof", "get-unsat-core", "get-assignment"):
            pass
        elif h == "declare-sort":
            if len(c) > 2 and c[2] != 0:
                raise Skip("parametric declare-sort")
            nm = self.namer.fresh(c[1])
            self.sorts[c[1]] = nm
            self.decls.append(("sort", nm))
        elif h in ("declare-fun", "declare-const"):
            name = c[1]
            if h == "declare-const":
                args, ret = [], self.sort(c[2])
            else:
                args, ret = [self.sort(s) for s in c[2]], self.sort(c[3])
            if name in self.funs or name in self.macros:
                raise Skip(f"redeclared {name}")
            nm = self.namer.fresh(name)
            self.funs[name] = Fun(nm, args, ret)
            ty = " → ".join(self.lean_sort(s) for s in args + [ret])
            self.decls.append(("fun", f"({nm} : {ty})"))
        elif h == "define-fun":
            name, params, ret, body = c[1], c[2], c[3], c[4]
            ps = [(p[0], self.sort(p[1])) for p in params]
            self.macros[name] = Macro(ps, self.sort(ret), body)
        elif h == "assert":
            txt, s = self.term(c[1], {})
            if s != BOOL:
                raise Skip("non-Bool assertion")
            self.hyps.append(txt)
        elif h in ("push", "pop", "reset", "reset-assertions", "check-sat-assuming"):
            raise Skip(h)
        elif h in ("declare-datatypes", "declare-datatype", "define-sort", "define-fun-rec",
                   "define-funs-rec"):
            raise Skip(h)
        else:
            raise Skip(f"command {h}")


def render(e) -> str:
    if isinstance(e, list):
        return "(" + " ".join(render(x) for x in e) + ")"
    return str(e)


@dataclass
class Converted:
    statement: str
    nasserts: int
    nquant: int
    nsymbols: int
    uses_ite: bool
    source: str
    status: str


def convert(text: str, max_bytes: int = 3_000_000) -> Converted:
    cmds = parse_sexprs(text)
    tr = Translator(max_bytes)
    # status first (cheap rejection)
    for c in cmds:
        if isinstance(c, list) and c[:2] == ["set-info", ":status"]:
            tr.status = str(c[2])
    if tr.status != "unsat":
        raise Skip(f"status {tr.status}")
    for c in cmds:
        tr.command(c)
    if not tr.hyps:
        raise Skip("no assertions")
    sort_consts = {f.ret for f in tr.funs.values() if not f.args}
    lines = []
    for kind, d in tr.decls:
        if kind == "sort":
            lines.append(f"    ({d} : Type)" + ("" if d in sort_consts else f" [Nonempty {d}]"))
        else:
            lines.append("    " + d)
    for i, h in enumerate(tr.hyps, 1):
        lines.append(f"    (h{i} : {h})")
    stmt = "\n".join(lines) + " :\n    False"
    return Converted(stmt, len(tr.hyps), tr.nquant, len(tr.funs), tr.uses_ite,
                     re.sub(r"\s+", " ", tr.source).strip(), tr.status)


def entry(pid: str, category: str, conv: Converted, note: str) -> str:
    out = [f"-- @problem {pid}", f"-- @category {category}"]
    if conv.uses_ite:
        out.append("-- @uses smtlib_classical")
    out.append(f"-- @note {note}")
    out.append(conv.statement)
    out.append("-- @end")
    return "\n".join(out) + "\n"


PREAMBLE = """-- @preamble smtlib_classical
open Classical
-- @end
"""


# Suite selection: (family, bucket) -> how many. Bucket by #asserts + #quantifiers (after
# inlining): small <= 60 < medium <= 300 < large. Files whose Lean statement exceeds MAX_LEAN
# bytes are not selected. Within a cell, picks go round-robin over sub-directories (Isabelle
# theory / Tokeneer module / ...) in a seeded random order.
QUOTA = {
    "small": {"sledgehammer": 8, "boogie": 5, "tokeneer": 4, "grasshopper": 4, "spec_sharp": 3,
              "psyco": 2, "RicartAgrawala": 1},
    "medium": {"simplify": 5, "simplify2": 5, "tokeneer": 5, "grasshopper": 6, "sledgehammer": 5,
               "boogie": 3},
    "large": {"boogie": 5, "simplify2": 4, "sledgehammer": 6, "tokeneer": 4, "sexpr": 2,
              "grasshopper": 2, "simplify": 2},
}
MAX_LEAN = 450_000
SEED = 2024


def bucket(nasserts: int, nquant: int) -> str:
    n = nasserts + nquant
    return "small" if n <= 60 else ("medium" if n <= 300 else "large")


def build_suite(root: str, stats: str, out: str):
    import csv
    import random
    rows = [r for r in csv.DictReader(open(stats), delimiter="\t") if r["result"] == "ok"]
    rng = random.Random(SEED)
    chosen = []
    for bk, quota in QUOTA.items():
        for fam, k in quota.items():
            cell = [r for r in rows if r["family"] == fam and int(r["lean_bytes"]) <= MAX_LEAN
                    and bucket(int(r["nasserts"]), int(r["nquant"])) == bk]
            cell.sort(key=lambda r: r["path"])
            rng.shuffle(cell)
            groups: dict[str, list] = {}
            for r in cell:
                groups.setdefault(os.path.dirname(r["path"]), []).append(r)
            order = list(groups.values())
            picks = []
            while len(picks) < k and any(order):
                for g in order:
                    if g and len(picks) < k:
                        picks.append(g.pop())
            if len(picks) < k:
                print(f"warning: {bk}/{fam}: only {len(picks)} of {k}", file=sys.stderr)
            chosen += [(bk, r) for r in picks]
    used: set[str] = set()
    parts = [HEADER, PREAMBLE]
    for bk, r in chosen:
        rel = r["path"]
        base = Namer.clean(os.path.basename(rel)[:-5])[-36:].strip("_")
        sub = os.path.dirname(rel).split(os.sep)[1:]
        tag = {"instantiated": "inst", "uninstantiated": "uninst"}.get(sub[0], sub[0])[:20] \
            if sub and r["family"] in ("sledgehammer", "grasshopper") else ""
        pid = f"smtlib_{Namer.clean(r['family'])}_" + (f"{Namer.clean(tag)}_" if tag else "") + base
        k = 1
        while pid in used:
            k += 1
            pid = f"smtlib_{Namer.clean(r['family'])}_{base}_{k}"
        used.add(pid)
        with open(os.path.join(root, rel), encoding="utf-8", errors="replace") as fh:
            cv = convert(fh.read())
        note = (f"family={r['family']} file=UFLIA/{rel} asserts={cv.nasserts} "
                f"quants={cv.nquant} symbols={cv.nsymbols} bytes={r['bytes']}")
        parts.append(entry(pid, bk, cv, note))
    with open(out, "w") as fh:
        fh.write("\n".join(parts))
    print(f"wrote {len(chosen)} problems to {out}", file=sys.stderr)


HEADER = """/-
SMT-LIB benchmarks (logic UFLIA, release 2024 non-incremental, https://zenodo.org/records/11061097),
all `(set-info :status unsat)`, converted by bench/smtlib2lean.py (see its docstring for the
translation and `QUOTA` for the selection). Every assertion is a hypothesis; the goal is `False`.
Category = size bucket by #asserts + #quantifiers: small (<= 60), medium (<= 300), large.
Generated file: regenerate with
  python3 -I bench/smtlib2lean.py --stats UFLIA_DIR > stats.tsv
  python3 -I bench/smtlib2lean.py --build-suite UFLIA_DIR stats.tsv bench/smtlib_problems.lean
-/
"""


def main():
    args = sys.argv[1:]
    if args and args[0] == "--build-suite":
        build_suite(args[1], args[2], args[3])
        return
    if args and args[0] == "--stats":
        root = args[1]
        print("path\tfamily\tbytes\tresult\tnasserts\tnquant\tnsyms\tite\tlean_bytes")
        for dp, _, fs in os.walk(root):
            for f in sorted(fs):
                if not f.endswith(".smt2"):
                    continue
                p = os.path.join(dp, f)
                rel = os.path.relpath(p, root)
                fam = rel.split(os.sep)[0]
                b = os.path.getsize(p)
                with open(p, encoding="utf-8", errors="replace") as fh:
                    text = fh.read()
                if "(set-info :status unsat)" not in text:
                    print(f"{rel}\t{fam}\t{b}\tskip: status not unsat\t\t\t\t\t")
                    continue
                try:
                    cv = convert(text)
                    print(f"{rel}\t{fam}\t{b}\tok\t{cv.nasserts}\t{cv.nquant}\t{cv.nsymbols}\t"
                          f"{int(cv.uses_ite)}\t{len(cv.statement)}")
                except Skip as e:
                    print(f"{rel}\t{fam}\t{b}\tskip: {str(e)[:80]}\t\t\t\t\t")
                except RecursionError:
                    print(f"{rel}\t{fam}\t{b}\tskip: too deep\t\t\t\t\t")
        return
    for p in args:
        with open(p, encoding="utf-8", errors="replace") as fh:
            cv = convert(fh.read())
        print(entry("smtlib_" + Namer.clean(os.path.basename(p)[:-5]), "smtlib", cv,
                    f"{p} asserts={cv.nasserts} quants={cv.nquant}"))


if __name__ == "__main__":
    main()
