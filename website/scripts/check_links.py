#!/usr/bin/env python3
"""Check the links from the built site into this repository.

Every https://github.com/verse-lab/InVeil/{tree,blob}/main/<path> link in
_site/index.html must name a path that exists in the working tree, and every
#Lstart-Lend fragment must lie within the file. The links point at `main`, so
run this on a checkout whose results/ matches main.

Run from the website directory after building: python3 scripts/check_links.py
Exits with status 1 if a link is broken.
"""
import pathlib
import re
import sys

WEB = pathlib.Path(__file__).resolve().parent.parent
REPO = WEB.parent
PAGE = WEB / "_site" / "index.html"
PREFIX = "https://github.com/verse-lab/InVeil/"

html = PAGE.read_text()
links = set(re.findall(r'href="' + re.escape(PREFIX) + r'(tree|blob)/main/([^"#]*)(#L(\d+)(?:-L(\d+))?)?"', html))
problems = []
for kind, path, _, start, end in sorted(links):
    target = REPO / path.rstrip("/")
    if not target.exists():
        problems.append(f"missing: {path}")
        continue
    if (kind == "blob") != target.is_file():
        problems.append(f"wrong GitHub link type: {kind} for {path}")
    if start:
        n = sum(1 for _ in target.open())
        last = int(end or start)
        if not 1 <= int(start) <= last <= n:
            problems.append(f"lines {start}-{last} past end of {path} ({n} lines)")

print(f"{len(links)} links into the repository checked")
for p in problems:
    print("  " + p)
sys.exit(1 if problems else 0)
