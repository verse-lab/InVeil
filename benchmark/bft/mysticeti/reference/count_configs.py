"""Count (U, V_0, ..., V_{n-1}) configurations of lean-dag's structures directly: U any subset of the
pool of ValidWrt blocks that is reference-complete and has no correct equivocation, each view a
reference-closed subset of U. Independent of the Veil model's action guards."""
import itertools, sys
def pool(n, f, R, npay=1):
    q = n - f; blocks = []
    for r in range(R + 1):
        prev = [i for i, b in enumerate(blocks) if b[0] == r - 1]
        for c in range(n):
            for pl in range(npay):
                if r == 0: blocks.append((0, c, pl, frozenset())); continue
                for k in range(len(prev) + 1):
                    for refs in itertools.combinations(prev, k):
                        cs = [blocks[j][1] for j in refs]
                        if len(set(cs)) != len(cs) or len(cs) < q or c not in cs: continue
                        blocks.append((r, c, pl, frozenset(refs)))
    return blocks
def count(n, f, byz, R):
    P = pool(n, f, R); m = len(P); total = 0; nU = 0
    for mask in range(1 << m):
        U = [i for i in range(m) if mask >> i & 1]; Us = set(U)
        if any(j not in Us for i in U for j in P[i][3]): continue
        seen = set(); ok = True
        for i in U:
            r, c = P[i][0], P[i][1]
            if c not in byz:
                if (r, c) in seen: ok = False; break
                seen.add((r, c))
        if not ok: continue
        nU += 1
        closed = 0
        for vm in range(1 << len(U)):
            V = {U[k] for k in range(len(U)) if vm >> k & 1}
            if all(j in V for i in V for j in P[i][3]): closed += 1
        total += closed ** n
    return m, nU, total
for (n, f, byz, R) in [(2, 0, set(), 2), (2, 0, set(), 3), (4, 1, {3}, 0)]:
    print((n, f, sorted(byz), R), "pool, universes, configurations =", count(n, f, byz, R))
