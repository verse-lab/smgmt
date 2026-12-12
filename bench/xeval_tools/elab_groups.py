"""Per-preamble-group elaboration check (preambles of different source files may clash, so the
single-file `run.py --elab-check` does not apply). Checks every statement with `sorry` on
 (a) v4.37.0-rc1 core only (grind's setting), (b) v4.37.0-rc1 + `import Smgmt`, (c) v4.36.0 + `import Smt`."""
import sys, os, re, subprocess, json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent))
import run as R

probs_file = Path(sys.argv[1]); out_json = Path(sys.argv[2]); scratch = Path(sys.argv[3])
pre, probs = R.parse(probs_file)
groups = {}
for p in probs:
    groups.setdefault(tuple(p.uses), []).append(p)

def mk(uses, ps, hdr):
    owner = []
    text = hdr + "set_option linter.unusedVariables false\n\n" + R.preamble_text(pre, list(uses)) + "\n\n"
    for p in ps:
        owner.append((text.count("\n") + 1, p.id))
        text += f"theorem bench_{p.id} {p.statement.rstrip()} := by\n  sorry\n\n"
    return text, owner

def check(args):
    gi, uses, ps = args
    res = {}
    for tag, hdr, cwd, d, cmdf in [
        ("core37", "", None, scratch, lambda f: R.toolchain_lean("v4.37.0-rc1") + [str(f)]),
        ("smgmt37", "import Smgmt\n", R.ROOT, R.ROOT / "Bench" / "Gen" / "xeval_elab", lambda f: ["lake", "env", "lean", os.path.relpath(f, R.ROOT)]),
        ("smt36", "import Smt\n", R.LEANSMT, R.LEANSMT / "LeanSmtBench" / "Gen" / "xeval_elab", lambda f: ["lake", "lean", os.path.relpath(f, R.LEANSMT)]),
    ]:
        d.mkdir(parents=True, exist_ok=True)
        path = d / f"G{gi:03d}_{tag}.lean"
        text, owner = mk(uses, ps, hdr)
        path.write_text(text)
        out = subprocess.run(cmdf(path), cwd=cwd, capture_output=True, text=True).stdout
        for l in out.splitlines():
            if "error" not in l: continue
            m = re.search(r":(\d+):\d+:", l)
            ln = int(m.group(1)) if m else 0
            pid = next((i for (l0, i) in reversed(owner) if l0 <= ln), "<preamble>")
            if pid == "<preamble>":
                for p in ps: res.setdefault(p.id, []).append(f"{tag}: preamble: {l}")
            else:
                res.setdefault(pid, []).append(f"{tag}: {l}")
    return res

allres = {}
with ThreadPoolExecutor(2) as ex:
    for r in ex.map(check, [(i, u, ps) for i, (u, ps) in enumerate(groups.items())]):
        allres.update(r)
out_json.write_text(json.dumps(allres, indent=1, ensure_ascii=False))
print(f"{len(probs)} problems in {len(groups)} groups; {len(allres)} with errors")
for pid, es in allres.items():
    print(pid, "|", es[0][:220])
