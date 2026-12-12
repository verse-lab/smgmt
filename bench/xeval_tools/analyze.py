import csv, sys, statistics, collections, re
rows = list(csv.DictReader(open(sys.argv[1])))
def suite(c): return "leansmt-tests" if c.startswith("leansmt") else "grind-tests"
tools = ["ours", "grind", "leansmt"]
for key in [lambda r: suite(r["category"]), lambda r: r["category"]]:
    groups = collections.defaultdict(list)
    for r in rows: groups[(key(r), r["tool"])].append(r)
    for g in sorted({k for k, _ in groups}):
        cells = []
        for t in tools:
            rs = groups.get((g, t), [])
            ok = [float(r["time_s"]) for r in rs if r["status"] == "ok"]
            cells.append(f"{t}: {len(ok)}/{sum(r['status']=='fail' for r in rs)}/{sum(r['status']=='timeout' for r in rs)} med {statistics.median(ok) if ok else 0:.2f}")
        print(f"{g:28} n={len(groups.get((g,'ours'),[]))}  " + " | ".join(cells))
    print()
def cls(m):
    if "returned `sat`" in m: return "solver sat"
    if "returned `unknown`" in m: return "solver unknown"
    if "reconstruction failed" in m: return "reconstruction"
    return "translation/frontend: " + re.sub(r"\s+", " ", m)[:70]
for t in tools:
    c = collections.Counter()
    for r in rows:
        if r["tool"] == t and r["status"] != "ok":
            c[(suite(r["category"]), "timeout" if r["status"] == "timeout" else (cls(r["message"]) if t == "ours" else re.sub(r"\s+"," ",r["message"])[:80]))] += 1
    print("==", t)
    for k, v in c.most_common(40): print(f"  {v:3} {k}")
