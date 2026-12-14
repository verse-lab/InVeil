"""Generate block records of lean-dag's scheme (BlockRecord at ValidAt q Clause.none, honest set =
the complement of byz) with views, for the differential test of the Dugong Decider port.
Writes dags.json and DagData.lean (the DAGs as a Lean literal read by both sides).

A DAG: a row of Table 1 (by name; its Params are computed on each side from (n, f, c), never
here), n validators, f, c, the set byz (|byz| <= f) outside the honest set, np payloads, rounds
0..R, the schedule Slots.uniform p m (slot k at round p*(k/m), leader (offs[k/m] + k%m) % n),
blocks in id order (round, creator, payload, refs: earlier ids), and views (reference-closed id
sets). Validity is ValidAt q Clause.none with q = n - f - c: references one round down and, above
round 0, from at least q distinct creators. Nothing else: no self-parent, references may hold
several blocks of one creator."""
import json, random, sys

# Wave lengths, only to choose round counts and schedules (the rows' parameters are not used here).
ROWS = {
    "mysticeti": 3, "cordialMinersPS": 3, "cordialMinersAsync": 5, "mahiMahi4": 4, "mahiMahi5": 5,
    "blueBottlePS": 2, "blueBottleAsync": 3, "orcaella": 2, "asyncOrcaella": 3, "nemoNemo": 2,
    "asyncNemoNemo": 3, "hybridMysticeti": 3, "hybridMahiMahi4": 4, "hybridMahiMahi5": 5,
}


def gen(name, row, seed, n, f, c, nbyz, R, p, m, mode, np_=2):
    rnd = random.Random(seed)
    W = ROWS[row]
    q = n - f - c
    byz = sorted(rnd.sample(range(n), nbyz))
    honest = [v for v in range(n) if v not in byz]
    ncrash = min(c, mode.get("ncrash", c))
    crashed = rnd.sample(honest, ncrash)
    crash_at = {v: rnd.randint(1, R) for v in crashed}
    nrounds = R // p + 1
    offs = [rnd.randrange(n) for _ in range(nrounds)]
    leaders_of_round = {}
    for i in range(nrounds):
        leaders_of_round[p * i] = [(offs[i] + j) % n for j in range(m)]
    blocks = []
    by_round = {}
    keyset = set()

    def add(r, v, pl, refs):
        key = (r, v, pl, tuple(sorted(refs)))
        if key in keyset:
            return None
        keyset.add(key)
        blocks.append((r, v, pl, sorted(refs)))
        i = len(blocks) - 1
        by_round.setdefault(r, []).append(i)
        return i

    equiv = mode.get("equiv", 0.5)
    for r in range(R + 1):
        prev = by_round.get(r - 1, [])
        creators = {}
        for i in prev:
            creators.setdefault(blocks[i][1], []).append(i)
        if r > 0 and len(creators) < q:
            break
        # the leader blocks of round r - 1 (votes for them, or not)
        lead_blocks = [i for i in prev if blocks[i][1] in leaders_of_round.get(r - 1, [])]
        vote_bias = rnd.random()  # per round: how much the round favours the leaders
        for v in range(n):
            if v in crash_at and r >= crash_at[v]:
                continue
            is_byz = v in byz
            if is_byz:
                copies = rnd.choice([0, 1, 1, 2, 2, 3]) if rnd.random() < equiv else rnd.choice([0, 1])
                if v in leaders_of_round.get(r, []) and rnd.random() < mode.get("lead_equiv", 0.7):
                    copies = max(copies, 2)
            else:
                if rnd.random() < mode.get("skip_prob", 0.08):
                    continue
                copies = 1
            for _ in range(copies):
                pl = rnd.randrange(np_)
                if r == 0:
                    add(0, v, pl, [])
                    continue
                ws = list(creators)
                rnd.shuffle(ws)
                if rnd.random() < mode.get("exact_q", 0.5):
                    k = q
                else:
                    k = rnd.randint(q, len(ws))
                # leaders first or last, by the round's bias
                lw = [w for w in ws if any(blocks[i][1] == w for i in lead_blocks)]
                ow = [w for w in ws if w not in lw]
                if rnd.random() < vote_bias:
                    ws = lw + ow
                else:
                    ws = ow + lw
                pick = ws[:k]
                refs = []
                for w in pick:
                    cand = creators[w]
                    if len(cand) > 1 and rnd.random() < mode.get("both", 0.3):
                        refs += rnd.sample(cand, rnd.randint(2, len(cand)))
                    else:
                        refs.append(rnd.choice(cand))
                add(r, v, pl, refs)
    # views: the full one and random reference-closed sub-views (unions of histories of tips)
    hist = []
    for i, b in enumerate(blocks):
        h = {i}
        for j in b[3]:
            h |= hist[j]
        hist.append(h)
    views = [list(range(len(blocks)))]
    for _ in range(mode.get("tipviews", 0)):
        # the history of one or two blocks of the top rounds
        top = [i for i, b in enumerate(blocks) if b[0] >= R - 1]
        if not top:
            break
        chosen = set()
        for i in rnd.sample(top, min(len(top), rnd.choice([1, 1, 2]))):
            chosen |= hist[i]
        views.append(sorted(chosen))
    for _ in range(mode.get("nviews", 3)):
        dens = rnd.uniform(0.3, 0.95)
        top = rnd.randint(0, R)
        chosen = set()
        for i, b in enumerate(blocks):
            if b[0] <= top and rnd.random() < dens:
                chosen |= hist[i]
        views.append(sorted(chosen))
    return dict(name=name, row=row, n=n, f=f, c=c, byz=byz, np=np_, R=R, p=p, m=m, offs=offs,
                blocks=blocks, views=views)


def witnesses():
    """Two Blue Bottle DAGs (n = 6, f = 1, validator 0 outside the honest set, q = 5, slot k at
    round k), for the hypothesis mutants: link lowered from 3 to 2 (commit + link = n + f), and
    skip lowered from 5 to 4 (skip + link = n + f)."""
    out = []
    # mut_link: validator 0 leads slot 0 with two blocks, id 0 (payload 1) and id 1 (payload 0).
    b = [(0, 0, 1, []), (0, 0, 0, [])] + [(0, v, 0, []) for v in range(1, 6)]   # ids 0..6
    r0 = [2, 3, 4, 5, 6]
    b += [(1, v, 0, [1] + r0) for v in range(1, 5)]          # ids 7..10: vote for id 1
    b += [(1, 5, 0, [0] + r0)]                               # id 11: votes for id 0
    b += [(1, 0, 0, [1] + r0), (1, 0, 1, [0] + r0)]          # ids 12, 13: validator 0 votes both
    b += [(2, 1, 0, [11, 13, 8, 9, 10])]                     # id 14: the anchor (slot 2, leader 1)
    b += [(2, v, 0, [7, 8, 9, 10, 11]) for v in range(2, 6)] # ids 15..18
    b += [(3, v, 0, [14, 15, 16, 17, 18]) for v in range(1, 6)]  # ids 19..23: vote for the anchor
    v1 = list(range(14))
    out.append(dict(name="witness_link_bb_n6f1", row="blueBottlePS", n=6, f=1, c=0, byz=[0], np=2,
                    R=3, p=1, m=1, offs=[0, 0, 1, 2], blocks=b,
                    views=[list(range(len(b))), v1, [i for i in range(len(b)) if i != 12]]))
    # mut_skip: validator 1 leads slot 0 (id 1); four round-1 blocks blame it, three creators vote.
    b = [(0, v, 0, []) for v in range(6)]                    # ids 0..5
    b += [(1, 1, 0, [0, 1, 2, 3, 4]), (1, 2, 0, [0, 1, 2, 3, 4])]  # ids 6, 7: vote for id 1
    b += [(1, 0, 0, [0, 1, 2, 3, 4])]                        # id 8: validator 0 votes
    b += [(1, v, 0, [0, 2, 3, 4, 5]) for v in (3, 4, 5)]     # ids 9..11: blame
    b += [(1, 0, 1, [0, 2, 3, 4, 5])]                        # id 12: validator 0 blames
    b += [(2, 2, 0, [6, 7, 8, 9, 10])]                       # id 13: the anchor (slot 2, leader 2)
    b += [(2, v, 0, [6, 7, 9, 10, 11]) for v in (1, 3, 4, 5)]  # ids 14..17
    b += [(3, v, 0, [13, 14, 15, 16, 17]) for v in range(1, 6)]  # ids 18..22: vote for the anchor
    vb = list(range(6)) + [9, 10, 11, 12]
    out.append(dict(name="witness_skip_bb_n6f1", row="blueBottlePS", n=6, f=1, c=0, byz=[0], np=2,
                    R=3, p=1, m=1, offs=[1, 1, 2, 3], blocks=b,
                    views=[list(range(len(b))), vb, [i for i in range(len(b)) if i != 12]]))
    # tie: validator 0 leads slot 0 with ids 0 and 1; both get votes of 3 creators in the anchor's
    # history (the anchor references both of validator 0's round-1 blocks).
    b = [(0, 0, 1, []), (0, 0, 0, [])] + [(0, v, 0, []) for v in range(1, 6)]   # ids 0..6
    r0 = [2, 3, 4, 5, 6]
    b += [(1, v, 0, [1] + r0) for v in (1, 2, 3)]           # ids 7..9: vote for id 1
    b += [(1, v, 0, [0] + r0) for v in (4, 5)]              # ids 10, 11: vote for id 0
    b += [(1, 0, 0, [1] + r0), (1, 0, 1, [0] + r0)]          # ids 12, 13: validator 0 votes both
    b += [(2, 1, 0, [7, 8, 12, 10, 13, 11])]                # id 14: the anchor (slot 2, leader 1)
    b += [(2, v, 0, [7, 8, 9, 10, 11]) for v in range(2, 6)] # ids 15..18
    b += [(3, v, 0, [14, 15, 16, 17, 18]) for v in range(1, 6)]  # ids 19..23: vote for the anchor
    out.append(dict(name="witness_tie_bb_n6f1", row="blueBottlePS", n=6, f=1, c=0, byz=[0], np=2,
                    R=3, p=1, m=1, offs=[0, 0, 1, 2], blocks=b,
                    views=[list(range(len(b))), [i for i in range(15) if i != 9]]))
    return out


def buffer_witness(W, row, commit):
    """A DAG of a row with W - 3 buffer rounds (n = 4, f = 1, q = 3, slot k at round k, slot 0 led by
    validator 1, slot W by validator 2): validator 1's leader block lies in the history of three
    vote-round blocks, one decision-round block certifies it, and the anchor (validator 2's block of
    round W) references that certificate (commit = True) or not."""
    b = []
    idx = {}
    def add(r, v, refs):
        idx[(r, v)] = len(b)
        b.append((r, v, 0, sorted(idx[x] for x in refs)))
    for v in range(4):
        add(0, v, [])
    rv, rd = W - 2, W - 1
    for r in range(1, rv):
        add(r, 1, [(r - 1, 1), (r - 1, 2), (r - 1, 3)])
        for v in (0, 2, 3):
            add(r, v, [(r - 1, 0), (r - 1, 2), (r - 1, 3)])
    for v in (1, 2, 3):
        add(rv, v, [(rv - 1, 1), (rv - 1, 2), (rv - 1, 3)])
    add(rv, 0, [(rv - 1, 0), (rv - 1, 2), (rv - 1, 3)])
    add(rd, 1, [(rv, 1), (rv, 2), (rv, 3)])
    add(rd, 2, [(rv, 0), (rv, 1), (rv, 2)])
    add(rd, 3, [(rv, 0), (rv, 2), (rv, 3)])
    add(rd, 0, [(rv, 0), (rv, 1), (rv, 3)])
    add(W, 2, [(rd, 1), (rd, 2), (rd, 3)] if commit else [(rd, 0), (rd, 2), (rd, 3)])
    for v in (0, 1, 3):
        add(W, v, [(rd, 0), (rd, 2), (rd, 3)])
    for r in range(W + 1, 2 * W):
        for v in range(4):
            add(r, v, [(r - 1, v % 2), (r - 1, 2), (r - 1, 3)])
    R = 2 * W - 1
    offs = [(1 if k == 0 else 2 if k == W else 3) for k in range(R + 1)]
    low = [i for i, x in enumerate(b) if x[0] <= rd]
    return dict(name=f"witness_buf{W}_{'commit' if commit else 'skip'}", row=row, n=4, f=1, c=0,
                byz=[0], np=1, R=R, p=1, m=1, offs=offs, blocks=b, views=[list(range(len(b))), low])


def gap_witnesses():
    """Routes the random DAGs miss: Cordial Miners PS indirect commit and skip (buffer_witness at
    W = 3), Blue Bottle direct and indirect skip, Orcaella indirect skip, Nemo-Nemo direct skip."""
    out = [buffer_witness(3, "cordialMinersPS", True), buffer_witness(3, "cordialMinersPS", False)]
    # Blue Bottle n = 6, f = 1, q = 5: five creators blame slot 0 (led by 1), two vote for it; the
    # anchor (slot 2, led by 2) holds the two votes only.
    b = [(0, v, 0, []) for v in range(6)]                    # ids 0..5
    b += [(1, 1, 0, [0, 1, 2, 3, 4])]                        # id 6: votes
    b += [(1, 2, 0, [0, 2, 3, 4, 5])]                        # id 7: blames
    b += [(1, 0, 0, [0, 1, 2, 3, 4])]                        # id 8: validator 0 votes
    b += [(1, v, 0, [0, 2, 3, 4, 5]) for v in (3, 4, 5)]     # ids 9..11: blame
    b += [(1, 0, 1, [0, 2, 3, 4, 5])]                        # id 12: validator 0 blames
    b += [(2, 2, 0, [6, 8, 9, 10, 11])]                      # id 13: the anchor
    b += [(2, v, 0, [6, 8, 9, 10, 11]) for v in (1, 3, 4, 5)]  # ids 14..17
    b += [(3, v, 0, [13, 14, 15, 16, 17]) for v in range(1, 6)]  # ids 18..22: vote for the anchor
    out.append(dict(name="witness_bbskip_n6f1", row="blueBottlePS", n=6, f=1, c=0, byz=[0], np=2,
                    R=3, p=1, m=1, offs=[1, 1, 2, 3], blocks=b,
                    views=[list(range(len(b))), [i for i in range(len(b)) if i not in (7, 12)]]))
    # Orcaella n = 4, f = 0, c = 1, q = 3: two votes and two blames for slot 0 (led by 1); the
    # anchor (slot 2, led by 2) holds one vote.
    b = [(0, v, 0, []) for v in range(4)]                    # ids 0..3
    b += [(1, 1, 0, [1, 2, 3]), (1, 0, 0, [0, 1, 2])]        # ids 4, 5: vote
    b += [(1, 2, 0, [0, 2, 3]), (1, 3, 0, [0, 2, 3])]        # ids 6, 7: blame
    b += [(2, 2, 0, [5, 6, 7])]                              # id 8: the anchor
    b += [(2, v, 0, [4, 6, 7]) for v in (0, 1, 3)]           # ids 9..11
    b += [(3, v, 0, [8, 9, 10, 11]) for v in range(4)]       # ids 12..15: vote for the anchor
    out.append(dict(name="witness_orcaskip_n4c1", row="orcaella", n=4, f=0, c=1, byz=[], np=1,
                    R=3, p=1, m=1, offs=[1, 1, 2, 3], blocks=b, views=[list(range(len(b)))]))
    # Nemo-Nemo n = 3, c = 1, q = 2: no round-1 block references slot 0's leader block (of 1).
    b = [(0, v, 0, []) for v in range(3)]                    # ids 0..2
    b += [(1, v, 0, [0, 2]) for v in range(3)]               # ids 3..5: blame
    b += [(2, v, 0, [3, 4, 5]) for v in range(3)]            # ids 6..8
    out.append(dict(name="witness_nemoskip_n3c1", row="nemoNemo", n=3, f=0, c=1, byz=[], np=1,
                    R=2, p=1, m=1, offs=[1, 2, 0], blocks=b, views=[list(range(len(b))), list(range(6))]))
    return out


def configs():
    """(row, n, f, c, nbyz) with q = n - f - c, at and above each row's bound."""
    out = []
    for row in ["mysticeti", "cordialMinersPS", "hybridMysticeti"]:
        out += [(row, 4, 1, 0, 1), (row, 4, 1, 0, 0), (row, 5, 1, 0, 1), (row, 7, 2, 0, 2)]
    out += [("hybridMysticeti", 6, 1, 1, 1), ("hybridMysticeti", 7, 1, 1, 1), ("hybridMysticeti", 5, 0, 2, 0)]
    for row in ["mahiMahi4", "mahiMahi5", "cordialMinersAsync", "hybridMahiMahi4"]:
        out += [(row, 4, 1, 0, 1), (row, 5, 1, 0, 1)]
    out += [("hybridMahiMahi5", 6, 1, 1, 1)]
    for row in ["blueBottlePS", "blueBottleAsync"]:
        out += [(row, 6, 1, 0, 1), (row, 7, 1, 0, 1), (row, 3, 0, 0, 0)]
    for row in ["orcaella", "asyncOrcaella"]:
        out += [(row, 9, 1, 1, 1), (row, 4, 0, 1, 0), (row, 6, 1, 0, 1)]
    for row in ["nemoNemo", "asyncNemoNemo"]:
        out += [(row, 3, 0, 1, 0), (row, 5, 0, 2, 0), (row, 4, 0, 1, 0)]
    return out


def write_lean(dags, path, only_dfs=False):
    """One definition per DAG (a single list literal exceeds Lean's recursion depth)."""
    with open(path, "w") as fh:
        fh.write(f"def dagsOnlyDfs : Bool := {'true' if only_dfs else 'false'}\n\n")
        names = []
        for i, d in enumerate(dags):
            bl = ", ".join(f"({r}, {v}, {pl}, [{', '.join(map(str, rs))}])" for (r, v, pl, rs) in d["blocks"])
            vw = ", ".join("[" + ", ".join(map(str, x)) + "]" for x in d["views"])
            fh.write(
                f'set_option maxRecDepth 100000 in\ndef dag{i} : Dag :=\n'
                f'  {{ name := "{d["name"]}", row := "{d["row"]}", n := {d["n"]}, f := {d["f"]}, '
                f'c := {d["c"]}, byz := {d["byz"]}, np := {d["np"]}, R := {d["R"]}, p := {d["p"]}, '
                f'm := {d["m"]}, offs := {d["offs"]},\n    blocks := [{bl}],\n    views := [{vw}] }}\n\n')
            names.append(f"dag{i}")
        fh.write("def dags : List Dag := [" + ", ".join(names) + "]\n")


def configs_buffer():
    """Rows with buffer rounds (and the two-round rows with one buffer round), small committees."""
    return [("mahiMahi4", 4, 1, 0, 1), ("mahiMahi5", 4, 1, 0, 1), ("cordialMinersAsync", 4, 1, 0, 1),
            ("hybridMahiMahi4", 4, 1, 0, 1), ("hybridMahiMahi5", 4, 1, 0, 0), ("mahiMahi4", 4, 1, 0, 0),
            ("blueBottleAsync", 6, 1, 0, 1), ("asyncOrcaella", 4, 0, 1, 0), ("asyncNemoNemo", 3, 0, 1, 0)]


def main_buffer(per, out_dir, extra=0, seed0=5000):
    """Round r3: the buffer-round rows, R = 2W - 1, pipelined, one leader per round, views that are
    histories of one or two top blocks."""
    dags = []
    seed = seed0
    for (row, n, f, c, nbyz) in configs_buffer():
        W = ROWS[row]
        for i in range(per):
            seed += 1
            mode = dict(nviews=1, tipviews=4, exact_q=0.8, skip_prob=0.0, equiv=0.3, both=0.2)
            dags.append(gen(f"{row}_n{n}f{f}c{c}b{nbyz}_buf{extra}{i}", row, seed, n, f, c, nbyz,
                            2 * W - 1 + extra, 1, 1, mode))
    json.dump(dags, open(f"{out_dir}/dags.json", "w"))
    write_lean(dags, f"{out_dir}/DagData.lean", True)
    for i in range(0, len(dags), 2):
        write_lean(dags[i:i + 2], f"{out_dir}/DagData_{i // 2:02d}.lean", True)
    print(f"{len(dags)} DAGs, {sum(len(d['blocks']) for d in dags)} blocks, "
          f"{sum(len(d['views']) for d in dags)} views")


def main_bufwit(out_dir):
    dags = [buffer_witness(4, "mahiMahi4", True), buffer_witness(4, "mahiMahi4", False),
            buffer_witness(5, "mahiMahi5", True), buffer_witness(5, "mahiMahi5", False)]
    json.dump(dags, open(f"{out_dir}/dags.json", "w"))
    for i in range(0, len(dags), 2):
        write_lean(dags[i:i + 2], f"{out_dir}/DagData_{i // 2:02d}.lean")
    print(f"{len(dags)} DAGs")


def main():
    per = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    out_dir = sys.argv[2] if len(sys.argv) > 2 else "."
    if len(sys.argv) > 3 and sys.argv[3] == "buffer":
        return main_buffer(per, out_dir)
    if len(sys.argv) > 3 and sys.argv[3] == "gaps":
        dags = gap_witnesses()
        json.dump(dags, open(f"{out_dir}/dags.json", "w"))
        for i in range(0, len(dags), 3):
            write_lean(dags[i:i + 3], f"{out_dir}/DagData_{i // 3:02d}.lean")
        print(f"{len(dags)} DAGs")
        return
    if len(sys.argv) > 3 and sys.argv[3] == "bufwit":
        return main_bufwit(out_dir)
    if len(sys.argv) > 3 and sys.argv[3] == "buffer2":
        # one more round, so that an anchor's decision round lies below the top round
        return main_buffer(per, out_dir, extra=1, seed0=6000)
    dags = witnesses()
    seed = 1000
    for (row, n, f, c, nbyz) in configs():
        W = ROWS[row]
        for i in range(per):
            seed += 1
            rnd = random.Random(seed)
            m = rnd.choice([1, 1, 2]) if n >= 2 else 1
            p = rnd.choice([1, 1, W])
            # enough rounds for a slot, a later anchor, and the anchor's decision
            R = min(2 * W + 2 + rnd.randint(0, 2), 3 * W + 1)
            if n >= 6:
                R = min(R, 2 * W + 1)
            mode = dict(nviews=3 if n <= 5 else 2)
            dags.append(gen(f"{row}_n{n}f{f}c{c}b{nbyz}_{i}", row, seed, n, f, c, nbyz, R, p, m, mode))
    json.dump(dags, open(f"{out_dir}/dags.json", "w"))
    write_lean(dags, f"{out_dir}/DagData.lean")
    chunk = 3
    for i in range(0, len(dags), chunk):
        write_lean(dags[i:i + chunk], f"{out_dir}/DagData_{i // chunk:02d}.lean")
    nb = sum(len(d["blocks"]) for d in dags)
    nv = sum(len(d["views"]) for d in dags)
    print(f"{len(dags)} DAGs, {nb} blocks, {nv} views")


if __name__ == "__main__":
    main()
