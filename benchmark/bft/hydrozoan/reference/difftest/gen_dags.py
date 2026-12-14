"""Generate valid Hydrozoan configurations (universe + views) for the differential test.

Each DAG satisfies the source's definitions: every block is ValidWrt (parents one round lower,
distinct authors, q distinct authors unless genesis), the universe is complete, non-Byzantine
replicas author at most one block per round, and every view is parent-closed. Blocks are
(round, author, parents, tag); no two blocks are equal in all four fields (a block id is its
content in the Veil model; distinct tags separate equal-content copies).

Schedule: Slots.uniformSingle w (slot k at round w*k), leader table `leaders` (slot k led by
leaders[k % len]); R is a multiple of w so that a slot sits at the top round.

usage: gen_dags.py SEED COUNT > dags.json
"""
import json
import random
import sys

CONFIGS = [
    # n, f, c, k, nbyz, ncrash
    (1, 0, 0, 0, 0, 0),
    (2, 0, 0, 0, 0, 0),
    (3, 0, 1, 0, 0, 0),
    (3, 0, 1, 0, 0, 1),
    (4, 1, 0, 0, 0, 0),
    (4, 1, 0, 0, 1, 0),
    (4, 0, 1, 1, 0, 1),
    (5, 1, 0, 1, 1, 0),
    (5, 1, 0, 0, 1, 0),
    (6, 1, 1, 0, 1, 1),
    (7, 1, 1, 1, 1, 1),
    (7, 2, 0, 0, 2, 0),
    (7, 2, 0, 0, 1, 0),
    (8, 1, 1, 2, 1, 1),
]


def thresholds(n, f, c, k):
    p = (c + k) // 2
    return dict(q=n - f - c, qFast=n - p, qCert=(n + f) // 2 + 1, qSlow=2 * f + c + 1,
                qWeak=f + p + 1)


def gen(rng, idx):
    n, f, c, k, nb, nc = rng.choice(CONFIGS)
    reps = list(range(n))
    rng.shuffle(reps)
    byz = sorted(reps[:nb])
    crashed = sorted(reps[nb:nb + nc])
    th = thresholds(n, f, c, k)
    q = th['q']
    w = rng.choice([1, 1, 1, 2, 3])
    R = w * rng.choice([2, 3]) if w > 1 else rng.choice([3, 4, 5])
    nslots = R // w + 1
    leaders = ([i % n for i in range(nslots)] if rng.random() < 0.5
               else [rng.randrange(n) for _ in range(nslots)])
    nt = 2
    blocks = []  # (round, author, parents(list of idx), tag)
    seen = set()
    by_round = {}
    crash_round = {a: rng.randint(1, R + 1) for a in crashed}
    p_skip_leader = rng.choice([0.0, 0.2, 0.5, 0.8])
    for r in range(R + 1):
        prev = by_round.get(r - 1, [])
        cur = []
        slot_leaders = [leaders[s] for s in range(nslots) if w * s == r - 1]
        alive = [a for a in range(n) if not (a in crashed and r >= crash_round[a])]
        # absent honest authors this round, keeping at least q authors so the DAG grows
        absent = set()
        for a in alive:
            if a not in byz and len(alive) - len(absent) > q and rng.random() < 0.15:
                absent.add(a)
        for a in range(n):
            if a not in alive or a in absent:
                continue
            copies = 1
            if a in byz:
                copies = rng.choice([1, 1, 2, 2])
            for _ in range(copies):
                if r == 0:
                    ps = []
                else:
                    # pick at most one block per author among prev
                    by_auth = {}
                    for i in prev:
                        by_auth.setdefault(blocks[i][1], []).append(i)
                    auths = list(by_auth)
                    rng.shuffle(auths)
                    # optionally avoid the leader of a slot voted at this round
                    avoid = set()
                    if slot_leaders and rng.random() < p_skip_leader:
                        avoid = set(slot_leaders)
                    pref = [x for x in auths if x not in avoid] + [x for x in auths if x in avoid]
                    if len(auths) < q:
                        break
                    size = q if rng.random() < 0.6 else rng.randint(q, len(auths))
                    chosen = pref[:size] if avoid else rng.sample(auths, size)
                    if len(chosen) < q:
                        break
                    ps = sorted(rng.choice(by_auth[x]) for x in chosen)
                for t in rng.sample(range(nt), nt):
                    key = (r, a, tuple(ps), t)
                    if key not in seen:
                        break
                else:
                    continue
                seen.add(key)
                blocks.append((r, a, ps, t))
                cur.append(len(blocks) - 1)
        by_round[r] = cur
    # views: the full universe and up to 4 random parent-closed sub-views
    m = len(blocks)
    views = [list(range(m))]
    for _ in range(rng.randint(1, 4)):
        keep = set()
        # choose random tops and close downward
        tops = [i for i in range(m) if rng.random() < rng.choice([0.3, 0.6, 0.9])]
        stack = list(tops)
        while stack:
            i = stack.pop()
            if i in keep:
                continue
            keep.add(i)
            stack.extend(blocks[i][2])
        views.append(sorted(keep))
    return dict(name=f"g{idx}", n=n, f=f, c=c, k=k, byz=byz, crashed=crashed, nt=nt, R=R, w=w,
                leaders=leaders, blocks=[dict(r=b[0], a=b[1], ps=b[2], t=b[3]) for b in blocks],
                views=views)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    out = [gen(rng, i) for i in range(count)]
    json.dump(out, sys.stdout)


main()
