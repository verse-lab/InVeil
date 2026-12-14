"""The hypothesis-mutant data: each Blue Bottle witness with its row and with the mutated row
(`blueBottlePS_link2`: link 3 -> 2; `blueBottlePS_skip4`: skip 5 -> 4). usage: build_hyp.py OUT"""
import json, sys
import gen_dags as g
out = sys.argv[1] if len(sys.argv) > 1 else "."
dags = []
for d in g.witnesses()[:2]:
    dags.append(dict(d))
    m = dict(d)
    m["name"] = d["name"] + "_mut"
    m["row"] = "blueBottlePS_link2" if "link" in d["name"] else "blueBottlePS_skip4"
    dags.append(m)
json.dump(dags, open(f"{out}/dags.json", "w"))
g.write_lean(dags, f"{out}/DagData.lean")
