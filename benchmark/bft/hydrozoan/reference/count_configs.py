"""Count the source's configurations (U, V_1..V_m) directly from its definitions
(Model/Block.lean ValidWrt, Model/BlockUniverse.lean complete/valid/no_equivocation,
Model/View.lean subset_ids/complete), for blocks in rounds 0..R, with ids = (round, author,
parents, tag), tag in 0..nt-1, and m views.

usage: count_configs.py n f c k byz(comma list or -) nt R m
"""
import sys
from itertools import combinations


def main():
    n, f, c, k = map(int, sys.argv[1:5])
    byz = set() if sys.argv[5] == '-' else set(map(int, sys.argv[5].split(',')))
    nt, R, m = map(int, sys.argv[6:9])
    assert 3*f + 2*c + k + 1 <= n and len(byz) <= f
    q = n - f - c

    def round_choices(prev):
        """All sets of new blocks of the next round (given the previous round's blocks prev)."""
        cands = {}
        prev = list(prev)
        for size in range(0, len(prev)+1):
            for ps in combinations(prev, size):
                auths = [b[1] for b in ps]
                if len(set(auths)) != len(auths):
                    continue
                if len(set(auths)) < q:
                    continue
                for a in range(n):
                    for t in range(nt):
                        cands.setdefault(a, []).append((frozenset(ps), t))
        # per author: nonbyz picks none or one, byz picks any subset
        per = []
        for a in range(n):
            cs = cands.get(a, [])
            if a in byz:
                opts = [()]
                for s in range(1, len(cs)+1):
                    opts += list(combinations(cs, s))
            else:
                opts = [()] + [(x,) for x in cs]
            per.append([(a, o) for o in opts])
        return per

    total_univ = 0
    total_cfg = 0

    def downsets(blocks_by_round):
        # number of parent-closed subsets: dynamic over rounds is hard; enumerate directly
        allb = [b for rb in blocks_by_round for b in rb]
        cnt = 0
        def rec(i, chosen):
            nonlocal cnt
            if i == len(allb):
                cnt += 1
                return
            b = allb[i]
            rec(i+1, chosen)
            if all(p in chosen for p in b[2]):
                chosen.add(b)
                rec(i+1, chosen)
                chosen.discard(b)
        rec(0, set())
        return cnt

    def build(r, rounds):
        nonlocal total_univ, total_cfg
        # rounds: list of lists of blocks for rounds 0..r-1
        if r > R:
            total_univ += 1
            total_cfg += downsets(rounds) ** m
            return
        if r == 0:
            per = []
            for a in range(n):
                cs = [(frozenset(), t) for t in range(nt)]
                if a in byz:
                    opts = [()]
                    for s in range(1, len(cs)+1):
                        opts += list(combinations(cs, s))
                else:
                    opts = [()] + [(x,) for x in cs]
                per.append([(a, o) for o in opts])
        else:
            per = round_choices(rounds[-1])
        def pick(i, acc):
            if i == len(per):
                build(r+1, rounds + [acc])
                return
            for a, o in per[i]:
                pick(i+1, acc + [(r, a, ps, t) for (ps, t) in o])
        pick(0, [])

    build(0, [])
    print(f"universes {total_univ} configurations {total_cfg}")

main()
