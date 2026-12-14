"""Count the mismatches of compare.py by field (the mutation table of PORTING_NOTES.md).
usage (from this directory): python3 fieldsum.py LEANDAG_OUT VEIL_OUT"""
import sys, collections
src = open("compare.py").read().split("dags = {k[0]")[0]
src = src.replace('D = sys.argv[1] if len(sys.argv) > 1 else "."', "D = '.'")
src = src.replace('LF = sys.argv[2] if len(sys.argv) > 2 else "leandag_out.txt"', f"LF = {sys.argv[1]!r}")
src = src.replace('VF = sys.argv[3] if len(sys.argv) > 3 else "veil_out.txt"', f"VF = {sys.argv[2]!r}")
ns = {}
exec(src, ns)
mism = ns["mism"]
c = collections.Counter(m[1] for m in mism)
dagsv = {m[0][0] for m in mism if isinstance(m[0], tuple) and m[1] == "verdict"}
print("mismatches by field:", dict(c), "| DAGs with a verdict mismatch:", len(dagsv))
