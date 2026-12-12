"""Generate grind-tests problem entries from the (data-only) Lean test files."""
import re, sys, json, math, random
from pathlib import Path
SRC = Path(sys.argv[1]); OUT = Path(sys.argv[2]); NSAMPLE = int(sys.argv[3]) if len(sys.argv) > 3 else 150

BAD_FILE = re.compile(r"(ac_|ring|field|bitvec|bv_|_fin|fin_|hom_|interactive|trace|suggest|question|lint|attrs|erase_attr|try_|eval_suggest|module|semiring|char|string|array|vector|hashmap|treemap|ExtTreeSet|rat|linarith|order|norm_sym|pattern|commring|noncomm|spoly|som1|grobner|euclid|kronecker|power|pow_|intmodule|smul|indexmap|big_poly|heartbeats|threshold|lax|uint|int64|sint|usize|float)", re.I)
# manual topic exclusions (category theory, fields/modules, instance canonicalization, bitwise, dependent Option.pmap, universes)
EXCL = {"grind_cat.lean", "grind_cat2.lean", "grind_clean_den.lean", "grind_diseq_cancel_var_bug.lean", "grind_9485.lean",
        "grind_10489.lean", "grind_15615.lean", "grind_intcast_natcast.lean", "grind_9562.lean", "grind_9828.lean",
        "grind_arith_nonstd_insts.lean", "grind_cutsat_instances.lean", "grind_omega_tests.lean", "grind_issue_9187.lean",
        "grind_16101.lean", "grind_9907.lean", "grind_universe_polymorphism.lean", "grind_prop_inst.lean", "grind_eq.lean",
        "grind_nat_bitwise.lean", "grind_11498.lean", "grind_11697_a.lean", "grind_11697_b.lean", "grind_safeShiftLeft.lean",
        "grind_13167.lean", "grind_over_applied_nestedProof.lean", "grind_sort_intern.lean", "grind_congr.lean"}
BAD_STMT = re.compile(r"(CommRing|Ring\b|Field|Semiring|IntModule|NatModule|LinearOrder|Preorder|PartialOrder|Ordered|IsCharP|NoNatZeroDivisors|Lean\.Grind|Grind\.|BitVec|\bFin\b|Array|#\[|#v\[|Vector|String|Char\b|\bRat\b|Float|UInt|Int8|Int16|Int32|Int64|ISize|USize|HashMap|TreeMap|Std\.|Real|\^|sorry|Lean\.|Meta\.|IO\b|StateM|Id\.|Sym\.|\bDiv\b|Inv\b|Monad|\bdo\b|HEq|≍|Subtype|Quot|Setoid|\bSet\b|Multiset|Finset|Sigma|Σ|PSigma|Thunk|ByteArray|Nat\.fold|Std|\bOrd\b|compare|Ordering|panic|Hashable|toArray|Function\.|WellFounded|Acc\b|cast\b|▸|Sort\b|Type\s+[uv1-9_*]|ULift|PLift|NeZero|IntCast|NatCast|&&&|\|\|\||<<<|>>>|•|\{\s*\w+\s*//)")
OK_INST = re.compile(r"^\[(Inhabited|Nonempty|DecidableEq|BEq|LawfulBEq)\b")
IMPORT = re.compile(r"^(public\s+)?(meta\s+)?import\b")
DROP_OPT = re.compile(r"^set_option\s+(trace\.|grind\.|pp\.|diagnostics|profiler|maxHeartbeats)")

def split_cmds(lines):
    cmds = []; cur = []; start = 0; depth = 0
    for i, l in enumerate(lines):
        top = depth == 0 and bool(l) and not l[0].isspace() and not l.startswith(("|", ")", "]", "}", "⟩", ":", "→", "∧", "∨", "=", "+", "*", "-/", "<;>", "·"))
        if depth == 0 and l.startswith("--"): top = True
        if top and cur:
            cmds.append((start, cur)); cur = []
        if not cur: start = i + 1
        cur.append(l)
        depth = max(0, depth + len(re.findall(r"/-", l)) - len(re.findall(r"-/", l)))
    if cur: cmds.append((start, cur))
    out = []
    for st, c in cmds:
        if out and re.fullmatch(r"@\[[^\]]*\]\s*", "\n".join(out[-1][1])):
            out[-1] = (out[-1][0], out[-1][1] + c)
        else:
            out.append((st, c))
    return out

ATTR_GRIND = re.compile(r"@\[([^\]]*)\]")
def grind_attr_names(c):
    """names a command contributes to grind's attribute set (attribute [grind] X / @[grind] decl / grind_pattern T)."""
    head = c[0]; txt = "\n".join(c)
    m = re.match(r"^(?:local\s+|scoped\s+)?attribute\s*\[([^\]]*)\]\s*(.*)$", head)
    if m:
        if re.search(r"(^|,|\s)-\s*grind", m.group(1)):
            return [], m.group(2).split()
        if "grind" in m.group(1) and not re.search(r"\b(cases|ext)\b", m.group(1)):
            ns = m.group(2).split("--")[0].split()
            if ns and ns[-1] == "in": ns = ns[:-1]
            return ns, []
        return [], []
    m = re.match(r"^grind_pattern\s+(?:\[[^\]]*\]\s*)?(\S+)", head)
    if m: return [m.group(1)], []
    m = re.match(r"^@\[([^\]]*)\]\s*(?:(?:private|protected|noncomputable|partial|public)\s+)*(def|abbrev|theorem|lemma|opaque|axiom|instance|inductive|structure)\s+([^\s:({\[]+)", txt.replace("\n", " "))
    if m and "grind" in m.group(1) and m.group(2) not in ("inductive", "structure"):
        return [m.group(3)], []
    return [], []

def strip_grind_attr(txt):
    return txt  # attributes kept: grind runs with its native setup; names also given as hints

def stmt_end(rest):
    """index of the top-level `:=` (or of a pattern-matching `|` line) ending a declaration header."""
    depth = 0; i = 0; n = len(rest); bar = -1; seen_match = False
    while i < n:
        ch = rest[i]
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif depth == 0 and rest.startswith(":=", i):
            return bar if bar >= 0 else i
        elif depth == 0 and re.match(r"\bmatch\b", rest[i:i+6]) and (i == 0 or not rest[i-1].isalnum()): seen_match = True
        elif depth == 0 and ch == "\n" and bar < 0 and not seen_match and re.match(r"\n\s*\|", rest[i:]): bar = i
        i += 1
    return bar

def binder_names(sig):
    """explicit names bound by the leading binder groups of a signature (before the top-level `:`)."""
    names = []; depth = 0; i = 0; grp = ""; opener = ""
    while i < len(sig):
        ch = sig[i]
        if depth == 0 and ch == ":": break
        if ch in "([{⦃⟨":
            if depth == 0: grp = ""; opener = ch
            else: grp += ch
            depth += 1
        elif ch in ")]}⦄⟩":
            depth -= 1
            if depth == 0:
                if opener != "[" and ":" in grp:
                    for nm in grp.split(":", 1)[0].split():
                        if nm != "_" and re.fullmatch(r"[^\W\d][\w'!?₀-₉]*", nm): names.append(nm)
            else: grp += ch
        elif depth > 0: grp += ch
        i += 1
    return names

AXN = [0]
def axiomize(c):
    """theorem/lemma (or def/instance := sorry) in a preamble -> axiom (statements of the test suite).
    A theorem becomes `axiom T_xax sig` + `theorem T sig := by apply T_xax <;> assumption`, so grind attributes still apply."""
    txt = "\n".join(c)
    m = re.match(r"^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*)(theorem|lemma)\s+(\S+)(.*)$", txt, re.S)
    if m:
        if "fail_if_success" in txt: return None
        rest = m.group(4)
        k = stmt_end(rest)
        if k < 0: return None
        sig = rest[:k].rstrip()
        mods, name = m.group(1), m.group(3)
        priv = "private " if "private" in mods else ""
        ax = name.split(".")[-1] + "_xax"
        if "." in name: ax = name.rsplit(".", 1)[0] + "." + ax
        named = " ".join(f"({b} := {b})" for b in binder_names(sig))
        return (f"{priv}axiom {ax}{sig}\n{mods}theorem {name}{sig} := by\n"
                f"  first | exact {ax} {named} | exact {ax} | (apply {ax} <;> assumption)")
    m = re.match(r"^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*)(def|abbrev|opaque)\s+(.*?)\s*:=\s*sorry\s*$", txt, re.S)
    if m and "where" not in txt:
        return m.group(1) + "axiom " + m.group(3)
    m = re.match(r"^((?:@\[[^\]]*\]\s*)?)instance\s*(\w*)\s*:\s*(.*?)\s*:=\s*sorry\s*$", txt, re.S)
    if m and "where" not in txt:
        AXN[0] += 1
        return f"@[instance] axiom {m.group(2) or 'xax_inst_' + str(AXN[0])} : {m.group(3)}"
    if re.search(r"\bsorry\b", txt): return None
    return txt

def preamble_cmd(c, nxt_is_target):
    head = c[0]
    txt = "\n".join(c)
    if head.startswith(("--", "/-", "#", "module", "import", "public import", "public meta", "meta ")): return None
    if re.match(r"^(?:@\[[^\]]*\]\s*)?example\b", head): return None
    if head.startswith("set_option"):
        if head.rstrip().endswith(" in") or re.search(r"\sin$", head): return None
        return None if DROP_OPT.match(head) else txt
    if re.match(r"^open\b.*\sin\s*$", head):
        return head[:-3].rstrip() if nxt_is_target else None
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:public\s+)?section\b(.*)$", head)
    if m: return "section" + m.group(1)
    txt = re.sub(r"^public\s+", "", txt)
    txt = re.sub(r"^(@\[[^\]]*\]\s*)public\s+", r"\1", txt)
    if re.search(r"\bsorry\b", txt) or re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\b", txt):
        return axiomize(txt.splitlines())
    return txt

rows = []
for f in sorted(SRC.glob("grind_*.lean")):
    if BAD_FILE.search(f.name) or f.name in EXCL: continue
    lines = f.read_text(errors="replace").splitlines()
    cmds = split_cmds(lines)
    if any(IMPORT.match(c[0]) for _, c in cmds): continue
    cands = []
    for idx, (ln, c) in enumerate(cmds):
        head = c[0]
        if not re.match(r"^(?:@\[[^\]]*\]\s*)?(example|theorem|lemma)\b", head): continue
        body = "\n".join(c)
        ms = list(re.finditer(r":=\s*by\b", body))
        if not ms: continue
        m = ms[-1]
        tac = re.sub(r"--.*$", "", body[m.end():], flags=re.M).strip()
        mg = re.fullmatch(r"grind(\s+only)?(\s*\[(.*)\])?", tac, re.S)
        if not mg: continue
        prev = cmds[idx - 1][1][0] if idx else ""
        if prev.startswith("#guard_msgs") or prev.startswith("set_option") and prev.rstrip().endswith("in"): continue
        if re.search(r"\bin\s*$", head): continue
        stmt = body[:m.start()]
        stmt = re.sub(r"^(?:@\[[^\]]*\]\s*)?(example|theorem\s+\S+|lemma\s+\S+)", "", stmt, count=1).strip()
        if BAD_STMT.search(stmt): continue
        insts = [x for x in re.findall(r"\[[^\]]*\]", stmt) if re.match(r"\[\s*[A-Z]", x)]
        if any(not OK_INST.match(x) for x in insts): continue
        hints = []; bad = False
        if mg.group(3):
            for h in mg.group(3).split(","):
                h = h.strip()
                if not h: continue
                if "#" in h or h.startswith("-"): bad = True; break
                h = re.sub(r"^(=|←|→|_=_|!|<-|->|usr|cases\s+eager|cases|intro|ext|inj|norm|unfold|funCC|gen|eager|\.)\s*", "", h).strip()
                if " " in h: h = "(" + h + ")"
                hints.append(h)
        if bad: continue
        cands.append((idx, ln, stmt, hints, bool(mg.group(1))))
    if not cands: continue
    k = math.ceil(math.sqrt(len(cands)) / 2)
    picks = [cands[round(i * (len(cands) - 1) / max(1, k - 1))] if k > 1 else cands[0] for i in range(k)]
    seen = set()
    for (idx, ln, stmt, hints, only) in picks:
        if idx in seen: continue
        seen.add(idx)
        pre = []; attr_hints = []; prefix_opt = ""
        for j in range(idx):
            c = cmds[j][1]
            if j and cmds[j - 1][1][0].startswith("#guard_msgs"):
                continue   # expected to fail / print in the test
            add, rem = grind_attr_names(c)
            attr_hints = [h for h in attr_hints if h not in rem] + [a for a in add if a not in attr_hints]
            if re.match(r"^set_option\s.*\sin\s*$", c[0]) and not DROP_OPT.match(c[0]) and len(c) == 1:
                prefix_opt = c[0]; continue
            p = preamble_cmd(c, j == idx - 1)
            if p is not None:
                pre.append((prefix_opt + "\n" + p) if prefix_opt else p)
            prefix_opt = ""
        rows.append(dict(file=f.name, line=ln, stmt=stmt, hints=hints, attr_hints=attr_hints, only=only,
                         preamble="\n\n".join(pre).strip()))

random.seed(20261127)
pool = len(rows)
if len(rows) > NSAMPLE:
    rows = sorted(random.sample(rows, NSAMPLE), key=lambda r: (r["file"], r["line"]))
print(f"pool {pool}, sampled {len(rows)} from {len({r['file'] for r in rows})} files", file=sys.stderr)

def sub(fname):
    s = fname[len("grind_"):-len(".lean")]
    if re.match(r"(cutsat|lia|omega|linearize|natCast|nat_sub|neg_zero|proof_perf|mbtc|branches|nonlinear|issue_16228|sym_arith|sym_nat|15621|9467|10885|11622|11515|cutsat)", s): return "grind-tests-arith"
    return "grind-tests-misc"

out = []
pre_names = {}
for r in rows:
    stem = re.sub(r"\W", "_", r["file"][len("grind_"):-len(".lean")])
    pid = f"gt_{stem}_L{r['line']}"
    uses = ""
    if r["preamble"]:
        key = (r["file"], r["preamble"])
        if key not in pre_names:
            pn = f"gtpre_{stem}_L{r['line']}"
            pre_names[key] = pn
            out.append(f"-- @preamble {pn}\n{r['preamble']}\n-- @end\n")
        uses = pre_names[key]
    hints = list(dict.fromkeys(r["hints"] + r["attr_hints"]))
    lines = [f"-- @problem {pid}", f"-- @category {sub(r['file'])}"]
    if uses: lines.append(f"-- @uses {uses}")
    if hints: lines.append(f"-- @lemmas {', '.join(hints)}")
    lines.append(f"-- @note grind tests v4.37.0-rc1 tests/elab/{r['file']}:{r['line']}" + (" (grind only)" if r["only"] else ""))
    lines.append(r["stmt"])
    lines.append("-- @end\n")
    out.append("\n".join(lines))
OUT.write_text("\n".join(out))
