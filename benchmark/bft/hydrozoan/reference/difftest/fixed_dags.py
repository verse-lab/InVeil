"""Fixed differential-test inputs: the two non-vacuity universes (PORTING_NOTES.md, "Non-vacuity"),
the source's U5 (HydrozoanTest/SlotAgreement.lean; views Vfull5 and V5b) and UW (n = 4, the
weak-rung commit), and the mutation witness MW (PORTING_NOTES.md, "Mutation check").
usage: fixed_dags.py > fixed.json"""
import json


def u5():
    B = []
    for i in range(7):
        B.append((0, i, []))
    B.append((1, 0, [0, 1, 2, 3, 4]))
    B.append((1, 0, [0, 1, 2, 3, 5]))
    for i in range(9, 14):
        B.append((1, i - 7, [0, 1, 2, 3, 4]))
    B.append((2, 0, [7, 9, 11, 12, 13]))
    for i in range(15, 20):
        B.append((2, i - 13, [7, 9, 11, 12, 13]))
    B.append((3, 0, [14, 15, 16, 18, 19]))
    for i in range(21, 26):
        B.append((3, i - 19, [14, 15, 16, 18, 19]))
    B.append((4, 0, [20, 21, 22, 23, 25]))
    for i in range(27, 32):
        B.append((4, i - 25, [20, 21, 22, 23, 25]))
    B.append((5, 0, [26, 27, 28, 29, 31]))
    for i in range(33, 38):
        B.append((5, i - 31, [26, 27, 28, 29, 31]))
    assert len(B) == 38
    full = list(range(38))
    return dict(name="U5", n=7, f=1, c=1, k=1, byz=[0], crashed=[1], nt=2, R=5, w=1,
                leaders=[(k + 2) % 7 for k in range(7)],
                blocks=[dict(r=r, a=a, ps=ps, t=0) for (r, a, ps) in B],
                views=[full, [i for i in full if i != 8]])


def uw():
    B = []
    for i in range(20):
        a = i % 4
        if i < 4:
            B.append((0, a, []))
        elif i < 6:
            B.append((1, a, [0, 1, 2]))
        elif i < 8:
            B.append((1, a, [1, 2, 3]))
        elif i < 12:
            B.append((2, a, [4, 5, 6, 7]))
        elif i < 16:
            B.append((3, a, [8, 9, 10, 11]))
        else:
            B.append((4, a, [12, 13, 14, 15]))
    return dict(name="UW", n=4, f=1, c=0, k=0, byz=[], crashed=[], nt=2, R=4, w=1,
                leaders=[0, 1, 2, 3], blocks=[dict(r=r, a=a, ps=ps, t=0) for (r, a, ps) in B],
                views=[list(range(20)), list(range(16)), list(range(12))])


def mw():
    """n = 4, f = 1, replica 3 Byzantine. Round 1: replicas 0..2 and one block of replica 3 do not
    reference slot 0's leader block (block 0); a second block of replica 3 (block 8) votes for it.
    Round 2 references blocks 4, 5 and 8; slot 3's leader block (16) is committed fast at round 4.
    View 0 omits block 7, view 1 holds rounds 0..1 only."""
    B = [(0, a, []) for a in range(4)]
    B += [(1, a, [1, 2, 3]) for a in range(4)]
    B.append((1, 3, [0, 1, 2]))
    B += [(2, a, [4, 5, 8]) for a in range(4)]
    B += [(3, a, [9, 10, 11, 12]) for a in range(4)]
    B += [(4, a, [13, 14, 15, 16]) for a in range(4)]
    assert len(B) == 21
    return dict(name="MW", n=4, f=1, c=0, k=0, byz=[3], crashed=[], nt=2, R=4, w=1,
                leaders=[0, 1, 2, 3], blocks=[dict(r=r, a=a, ps=ps, t=0) for (r, a, ps) in B],
                views=[[i for i in range(21) if i != 7], list(range(8))])


json.dump([u5(), uw(), mw()], __import__("sys").stdout)
