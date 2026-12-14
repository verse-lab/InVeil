"""Generate valid Mysticeti block universes (lean-dag's BlockUniverse at ValidWrt) with views,
for the differential test. Writes dags.json and the Lean data literal used by both sides.

A DAG: n validators, fault bound f, Byzantine set byz (|byz| <= f), np payloads, rounds 0..R,
schedule Slots.uniformSingle p elect (slot k at round p*k, leader elect[k]), blocks in id order
(round, creator, payload, refs: earlier ids), and views (reference-closed id sets)."""
import json, random, sys

def quorum(n, f): return n - f

def gen(seed, n, f, nbyz, np_, R, p, mode):
    rnd = random.Random(seed)
    byz = sorted(rnd.sample(range(n), nbyz))
    S = R // p + 1
    elect = [rnd.randrange(n) if mode.get("random_leader") else (k % n) for k in range(S)]
    blocks = []          # (round, creator, payload, refs)
    by_round = {}
    keyset = set()
    def add(r, v, pl, refs):
        key = (r, v, pl, tuple(sorted(refs)))
        if key in keyset: return None
        keyset.add(key); blocks.append((r, v, pl, sorted(refs)))
        i = len(blocks) - 1; by_round.setdefault(r, []).append(i); return i
    q = quorum(n, f)
    for r in range(R + 1):
        for v in range(n):
            is_byz = v in byz
            copies = 1
            if is_byz:
                copies = rnd.choice([0, 1, 1, 2, 2, 3]) if mode.get("equivocate", True) else 1
            elif rnd.random() < mode.get("skip_prob", 0.1):
                continue
            for c in range(copies):
                pl = rnd.randrange(np_)
                if r == 0:
                    add(0, v, pl, [])
                    continue
                prev = by_round.get(r - 1, [])
                own = [i for i in prev if blocks[i][1] == v]
                if not own: break
                creators = {}
                for i in prev: creators.setdefault(blocks[i][1], []).append(i)
                others = [w for w in creators if w != v]
                if len(others) + 1 < q: break
                # how many creators to reference: exactly the quorum often, sometimes more
                k = q if rnd.random() < 0.6 else rnd.randint(q, len(others) + 1)
                k = max(q, min(k, len(others) + 1))
                # bias toward/away from the slot leader of round r-1 to get commits and skips
                lead = None
                for kk in range(S):
                    if p * kk == r - 1: lead = elect[kk]
                ch = [w for w in others]
                rnd.shuffle(ch)
                if lead is not None and lead != v and lead in ch:
                    ch.remove(lead)
                    if rnd.random() < mode.get("vote_prob", 0.6): ch.insert(0, lead)
                    else: ch.append(lead)
                pick = ch[:k - 1]
                refs = [rnd.choice(own)] + [rnd.choice(creators[w]) for w in pick]
                add(r, v, pl, refs)
    # views: full, plus random reference-closed sub-views
    views = [list(range(len(blocks)))]
    for _ in range(mode.get("nviews", 3)):
        chosen = set()
        for i in range(len(blocks)):
            if rnd.random() < mode.get("view_density", 0.8) and all(j in chosen for j in blocks[i][3]):
                chosen.add(i)
        views.append(sorted(chosen))
    return dict(n=n, f=f, byz=byz, np=np_, R=R, p=p, elect=elect, blocks=blocks, views=views)

def u7():
    blocks = []
    for i in range(24):
        r, c = i // 4, i % 4
        if r == 0: refs = []
        elif r == 1: refs = [1, 2, 3] if i == 7 else [0, 1, 2]
        elif r == 2: refs = [4, 5, 6] if i == 8 else [5, 6, 7]
        elif r == 3: refs = [9, 10, 11] if i == 15 else [8, 9, 10]
        elif r == 4: refs = [13, 14, 15] if i == 19 else [12, 13, 14]
        else: refs = [17, 18, 19] if i == 23 else [16, 17, 18]
        blocks.append((r, c, 0, refs))
    return dict(n=4, f=1, byz=[0], np=1, R=5, p=3, elect=[0, 0], blocks=blocks,
                views=[list(range(24))], name="leandag_U7_V7")

def mutant_witness():
    """Validators 0..2 correct, 3 Byzantine; slot 0 is validator 0's genesis. At round 1, validator 3
    equivocates: block 5 references the leader block (a vote), block 6 omits it (a blame); validators
    1 and 2 blame. Blamers {1, 2, 3}: a quorum (direct skip in view 1). Votes {0, 3}: one short of
    n - f, so no certificate under lean-dag's rule (slot 0 undecided in view 0), but a certificate at
    the threshold n - f - 1, held by three round-2 authors (direct commit in view 0)."""
    blocks = [(0, 0, 0, []), (0, 1, 0, []), (0, 2, 0, []), (0, 3, 0, []),        # 0-3 genesis
              (1, 0, 0, [0, 1, 2]),                                            # 4  v0 votes
              (1, 3, 0, [0, 1, 3]),                                            # 5  v3 votes
              (1, 3, 0, [1, 2, 3]),                                            # 6  v3 blames
              (1, 1, 0, [1, 2, 3]),                                            # 7  v1 blames
              (1, 2, 0, [1, 2, 3]),                                            # 8  v2 blames
              (2, 0, 0, [4, 5, 7]), (2, 1, 0, [4, 5, 7]), (2, 3, 0, [4, 5, 7])]  # 9-11
    return dict(n=4, f=1, byz=[3], np=1, R=2, p=1, elect=[0, 1, 2], blocks=blocks,
                views=[[0, 1, 2, 3, 4, 5, 7, 9, 10, 11], [1, 2, 3, 6, 7, 8]], name="mutant_witness")

def check_valid(d):
    n, f, byz, blocks = d["n"], d["f"], set(d["byz"]), d["blocks"]
    q = n - f
    assert 3 * f + 1 <= n and len(byz) <= f
    seen = set()
    for i, (r, v, pl, refs) in enumerate(blocks):
        assert all(j < i for j in refs)
        assert all(blocks[j][0] + 1 == r for j in refs)
        cs = [blocks[j][1] for j in refs]
        assert len(cs) == len(set(cs))
        if r > 0:
            assert len(set(cs)) >= q and v in cs
        if v not in byz:
            assert (r, v) not in seen
            seen.add((r, v))
    for V in d["views"]:
        Vs = set(V)
        for i in V:
            assert all(j in Vs for j in blocks[i][3])

def lean_literal(dags):
    out = []
    for d in dags:
        bl = ", ".join(f"({r}, {v}, {pl}, [{', '.join(map(str, refs))}])" for (r, v, pl, refs) in d["blocks"])
        vs = ", ".join("[" + ", ".join(map(str, V)) + "]" for V in d["views"])
        out.append(f'  {{ name := "{d["name"]}", n := {d["n"]}, f := {d["f"]}, byz := [{", ".join(map(str, d["byz"]))}], '
                   f'np := {d["np"]}, R := {d["R"]}, p := {d["p"]}, elect := [{", ".join(map(str, d["elect"]))}],\n'
                   f'    blocks := [{bl}],\n    views := [{vs}] }}')
    return "set_option maxRecDepth 200000 in\ndef dags : List Dag := [\n" + ",\n".join(out) + "]\n"

if __name__ == "__main__":
    dags = [u7(), mutant_witness()]
    configs = [
        # (n, f, nbyz, np, R, p, mode)
        (4, 1, 1, 1, 6, 1, {}),
        (4, 1, 1, 2, 6, 1, {}),                          # payload-only equivocation possible
        (4, 1, 0, 1, 6, 1, {}),                          # |byz| < f
        (4, 1, 1, 1, 7, 1, {"vote_prob": 0.9}),
        (4, 1, 1, 1, 7, 1, {"vote_prob": 0.3}),
        (5, 1, 1, 1, 6, 1, {}),                          # n > 3f + 1
        (7, 2, 2, 1, 6, 1, {}),
        (7, 2, 1, 1, 6, 1, {"vote_prob": 0.8}),
        (4, 1, 1, 1, 6, 3, {"random_leader": True}),     # slots three rounds apart
        (3, 0, 0, 1, 6, 1, {}),
        (4, 1, 1, 1, 7, 1, {"random_leader": True, "view_density": 0.9}),
        (6, 1, 1, 2, 6, 1, {"vote_prob": 0.7}),
        # aimed at the indirect rule: long runs, few omissions, dense sub-views
        (4, 1, 1, 1, 7, 1, {"vote_prob": 0.75, "skip_prob": 0.0, "view_density": 0.97, "nviews": 5}),
        (4, 1, 1, 1, 7, 1, {"vote_prob": 0.65, "skip_prob": 0.0, "view_density": 0.95, "nviews": 5}),
        (4, 1, 0, 1, 7, 1, {"vote_prob": 0.7, "skip_prob": 0.05, "view_density": 0.97, "nviews": 5}),
        (5, 1, 1, 1, 7, 1, {"vote_prob": 0.7, "skip_prob": 0.0, "view_density": 0.97, "nviews": 5}),
        (4, 1, 1, 1, 6, 3, {"vote_prob": 0.7, "skip_prob": 0.0, "view_density": 0.97, "nviews": 5}),
    ]
    per = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for ci, (n, f, nb, np_, R, p, mode) in enumerate(configs):
        for s in range(per):
            d = gen(1000 * ci + s, n, f, nb, np_, R, p, mode)
            d["name"] = f"gen_c{ci}_s{s}"
            dags.append(d)
    for d in dags: check_valid(d)
    json.dump(dags, open("dags.json", "w"))
    open("DagData.lean", "w").write(lean_literal(dags))
    print(len(dags), "dags,", sum(len(d["views"]) for d in dags), "views,",
          sum(len(d["views"]) * (d["R"] // d["p"] + 1) for d in dags), "slot cases,",
          max(len(d["blocks"]) for d in dags), "max blocks")
