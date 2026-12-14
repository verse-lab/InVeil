"""Count the configurations (U, V_1, ..., V_O) of lean-dag's structures directly, at the validity
ValidAt q Clause.none: U a set of blocks (round, creator, payload, refs) that is reference-complete
(BlockRecord.complete), whose members are valid (references one round down and, above round 0,
from at least q distinct creators), with at most one block per round of each honest creator
(BlockRecord.no_equivocation); each V_o a reference-closed subset of U (BlockRecord.View).
A block is its content. Independent of the Veil model's actions.

usage: count_configs.py  (prints the counts of the instances of Support.lean)"""
import itertools


def blocks_of_round(r, n, q, npay, prev):
    """The valid blocks of round r whose references lie in `prev` (the round r-1 blocks of U)."""
    out = []
    for c in range(n):
        for pl in range(npay):
            if r == 0:
                out.append((0, c, pl, frozenset()))
                continue
            for k in range(1, len(prev) + 1):
                for refs in itertools.combinations(sorted(prev), k):
                    if len({b[1] for b in refs}) >= q:
                        out.append((r, c, pl, frozenset(refs)))
    return out


def universes(n, q, honest, R, npay):
    """Every U, as a list of per-round frozensets."""
    def rec(r, acc):
        yield acc
        if r > R:
            return
        prev = acc[-1] if acc else frozenset()
        if r > 0 and not prev:
            return
        cand = blocks_of_round(r, n, q, npay, prev)
        for k in range(1, len(cand) + 1):
            for chosen in itertools.combinations(cand, k):
                hs = [b[1] for b in chosen if b[1] in honest]
                if len(hs) != len(set(hs)):
                    continue
                yield from rec(r + 1, acc + [frozenset(chosen)])
    yield from rec(0, [])


def closed_subsets(U):
    """The number of reference-closed subsets of U (given per round)."""
    def rec(r, held):
        if r == len(U):
            return 1
        elig = [b for b in U[r] if b[3] <= held]
        total = 0
        for k in range(len(elig) + 1):
            for sub in itertools.combinations(elig, k):
                total += rec(r + 1, held | frozenset(sub))
        return total
    return rec(0, frozenset())


def count(n, f, byz, q, R, npay, O):
    honest = {v for v in range(n) if v not in byz}
    nU = 0
    total = 0
    for U in universes(n, q, honest, R, npay):
        nU += 1
        total += closed_subsets(U) ** O
    return nU, total


if __name__ == "__main__":
    # (name, n, f, byz, q, R, payloads, observers); the counts do not read the rule's parameters
    for (name, n, f, byz, q, R, npay, O) in [
        ("mystN2 / bbN2 / mahiN2", 2, 0, set(), 2, 3, 1, 2),
        ("nemoN3 / hybN3", 3, 0, set(), 2, 2, 1, 2),
        ("mystN4R0", 4, 1, {3}, 3, 0, 1, 2),
    ]:
        nU, total = count(n, f, byz, q, R, npay, O)
        print(f"{name}: n={n} f={f} byz={sorted(byz)} q={q} rounds 0..{R} payloads={npay} "
              f"observers={O}: universes {nU}, configurations {total}")
