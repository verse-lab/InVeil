"""Compare the lean-dag side (leandag_out.txt) and the Veil side (veil_out.txt) slot by slot:
the row's parameters and Covered per DAG, and per (DAG, vote rule, view, slot) the leader blocks,
direct commits, direct skip, blamers, certificates, links, least choices, votes and verdicts."""
import json, sys, collections
D = sys.argv[1] if len(sys.argv) > 1 else "."
LF = sys.argv[2] if len(sys.argv) > 2 else "leandag_out.txt"
VF = sys.argv[3] if len(sys.argv) > 3 else "veil_out.txt"


def load(p):
    hdr, out, errs = {}, {}, []
    for line in open(p):
        line = line.strip()
        if not line.startswith('{"dag"'):
            continue
        r = json.loads(line)
        if "error" in r:
            errs.append(r)
            continue
        if "params" in r:
            hdr[r["dag"]] = r
        else:
            out[(r["dag"], r["sel"], r["view"], r["slot"])] = r
    return hdr, out, errs


LH, L, LE = load(f"{D}/{LF}")
VH, V, VE = load(f"{D}/{VF}")
for e in LE + VE:
    print("ERROR", e)


def norm_v(v):
    if v == "undecided":
        return []
    if v == "skip":
        return ["skip"]
    return [f"commit {v['commit']}"]


def norm_set(vs):
    return sorted("skip" if v == "skip" else f"commit {v['commit']}" for v in vs)


mism = []
for d in sorted(set(LH) | set(VH)):
    if d not in LH or d not in VH:
        mism.append((d, "header missing"))
        continue
    for fld in ("params", "q", "covered"):
        if LH[d][fld] != VH[d][fld]:
            mism.append((d, fld, LH[d][fld], VH[d][fld]))
routes = collections.Counter()
row_routes = collections.defaultdict(collections.Counter)
horizon = 0
keys = sorted(set(L) | set(V))
for k in keys:
    if k not in L or k not in V:
        mism.append((k, "missing on one side"))
        continue
    a, b = L[k], V[k]
    if a["v1"] != a["v2"]:
        horizon += 1
    if norm_v(a["v2"]) != norm_set(b["verdicts"]):
        mism.append((k, "verdict", a["v2"], b["verdicts"]))
    for fld in ("leaders", "dc", "ds", "blamers"):
        if a[fld] != b[fld]:
            mism.append((k, fld, a[fld], b[fld]))
    for fld in ("certs", "links", "least", "votes"):
        if sorted(map(json.dumps, a[fld])) != sorted(map(json.dumps, b[fld])):
            mism.append((k, fld, a[fld], b[fld]))
    vs = norm_set(b["verdicts"])
    linked = {}
    for A, Lb in b["links"]:
        linked.setdefault(A, set()).add(Lb)
    if not vs:
        r = "undecided"
    elif vs == ["skip"]:
        r = "direct skip" if b["ds"] else "indirect skip"
    elif len(vs) == 1:
        Lb = int(vs[0].split()[1])
        if Lb in b["dc"]:
            r = "direct commit"
        else:
            r = "indirect commit"
            if any(len(s) > 1 for s in linked.values()):
                r = "indirect commit, tie"
    else:
        r = "multi-valued"
    if len(b["leaders"]) > 1:
        routes["(slots with several leader blocks)"] += 1
    routes[r] += 1
    row = k[0].split("_")[0]
    row_routes[row][r] += 1
dags = {k[0] for k in keys}
views = {(k[0], k[2]) for k in keys}
print(f"{len(dags)} DAGs, {len(views)} (U, V) pairs, {len(keys)} (DAG, vote rule, view, slot) cases")
print("routes:", dict(routes))
for row in sorted(row_routes):
    print(f"  {row}: {dict(row_routes[row])}")
print("lean-dag decisionAt horizon N = S-1 vs S+5 differences:", horizon)
print("mismatches:", len(mism))
for m in mism[:40]:
    print("  ", str(m)[:400])
