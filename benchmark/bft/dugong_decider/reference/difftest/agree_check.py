"""Agreement across views, per (DAG, vote rule, slot): the Veil side's verdict sets (the relation)
and the lean-dag side's decisionAt verdicts (the loop). Prints every slot with two different
verdicts among the views (an `Agree` violation), per side."""
import json, sys, collections
D = sys.argv[1] if len(sys.argv) > 1 else "."
def rows(p):
    for line in open(p):
        if line.startswith('{"dag"'):
            r = json.loads(line)
            if "slot" in r: yield r
veil = collections.defaultdict(set); ld = collections.defaultdict(set)
for r in rows(f"{D}/veil_out.txt"):
    for v in r["verdicts"]:
        veil[(r["dag"], r["sel"], r["slot"])].add((r["view"], "skip" if v == "skip" else f"commit {v['commit']}"))
for r in rows(f"{D}/leandag_out.txt"):
    v = r["v2"]
    if v != "undecided":
        ld[(r["dag"], r["sel"], r["slot"])].add((r["view"], "skip" if v == "skip" else f"commit {v['commit']}"))
for name, tab in (("Veil relation", veil), ("lean-dag decisionAt", ld)):
    bad = {k: sorted(s) for k, s in tab.items() if len({x[1] for x in s}) > 1}
    print(f"{name}: {len(bad)} slots with disagreeing verdicts")
    for k, s in sorted(bad.items()): print("  ", k, s)
