"""Not upstream (see ../../PORTING_NOTES.md). Reads the states that mypyvy's
enumerate-reachable-states prints and counts the distinct ones.

enumerate-reachable-states can report a state more than once: the clause that blocks each state it
finds is added inside a solver frame that is then popped, and the clause added afterwards blocks the
last state found (`m`) instead of each one. Each printed trace's `state 0` is the reached state. Every
element of the pinned instance is named by a constant, so a state is its `state 0` facts with the
elements renamed to those constants."""

import re
import sys

text = sys.stdin.read()
blocks = text.split("-" * 80 + "\n")[1:]
seen = set()
for block in blocks:
    names = dict(
        (elem, const) for const, elem in re.findall(r"^(\w+) = (\w+)$", block, re.MULTILINE)
    )
    state0 = block.split("state 0:\n", 1)[1].split("\nstate 1:", 1)[0]
    facts = frozenset(
        re.sub(r"\w+", lambda w, names=names: names.get(w.group(0), w.group(0)), line)
        for line in state0.splitlines()
        if line.strip()
    )
    seen.add(facts)
print(f"{len(blocks)} states reported, {len(seen)} distinct")
