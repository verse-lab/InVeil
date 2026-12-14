"""Compare the lean-dag side (leandag_out.txt) and the Veil side (veil_out.txt) slot by slot."""
import json, sys, collections
D = sys.argv[1] if len(sys.argv) > 1 else "."
def load(p):
    out = {}
    for line in open(p):
        line = line.strip()
        if not line.startswith('{"dag"'): continue
        r = json.loads(line)
        if "error" in r: print("ERROR", p, r); continue
        out[(r["dag"], r["view"], r["slot"])] = r
    return out
L = load(f"{D}/leandag_out.txt"); V = load(f"{D}/veil_out.txt")
def norm_v(v):  # lean-dag decisionAt -> verdict set
    if v == "undecided": return []
    if v == "skip": return ["skip"]
    return [f"commit {v['commit']}"]
def norm_set(vs): return sorted("skip" if v == "skip" else f"commit {v['commit']}" for v in vs)
mism = []; routes = collections.Counter(); horizon_diff = 0
keys = sorted(set(L) | set(V))
for k in keys:
    if k not in L or k not in V: mism.append((k, "missing on one side")); continue
    a, b = L[k], V[k]
    if a["v1"] != a["v2"]: horizon_diff += 1
    if norm_v(a["v2"]) != norm_set(b["verdicts"]): mism.append((k, "verdict", a["v2"], b["verdicts"]))
    for fld in ("leaders", "dc", "ds"):
        if a[fld] != b[fld]: mism.append((k, fld, a[fld], b[fld]))
    if sorted(map(tuple, a["ci"])) != sorted(map(tuple, b["ci"])): mism.append((k, "ci", a["ci"], b["ci"]))
    # route of the verdict (from the layer predicates)
    vs = norm_set(b["verdicts"])
    if not vs: routes["undecided"] += 1
    elif vs == ["skip"]: routes["direct skip" if b["ds"] else "indirect skip"] += 1
    elif len(vs) == 1:
        L_ = int(vs[0].split()[1]); routes["direct commit" if L_ in b["dc"] else "indirect commit"] += 1
    else: routes["multi-valued"] += 1
dags = {k[0] for k in keys}; views = {(k[0], k[1]) for k in keys}
print(f"{len(dags)} DAGs, {len(views)} (U, V) pairs, {len(keys)} slots compared")
print("routes:", dict(routes))
print("lean-dag decisionAt horizon S-1 vs S+5 differences:", horizon_diff)
print("mismatches:", len(mism))
for m in mism[:30]: print("  ", m)
