#!/usr/bin/env python3
"""Generate InVeilSite/Data.lean from the experiment results in ../results.

Reads the TLAPS-Bench table in results/TLAPS-Bench/README.md (the authoritative list with
links) and results/bft/index.csv, and writes Lean values that the site renders.
Run from the website directory: python3 scripts/gen_data.py
"""
import csv
import json
import posixpath
import pathlib
import re
import sys

WEB = pathlib.Path(__file__).resolve().parent.parent
REPO = WEB.parent
RESULTS = REPO / "results"
OUT = WEB / "InVeilSite" / "Data.lean"
GH_ROOT = "https://github.com/verse-lab/InVeil"
GH_BLOB = GH_ROOT + "/blob/main/"
HIGHLIGHTS = WEB / "scripts" / "bft-highlights.json"

# The first rows of the results table are the hard specifications and the
# two newest ones (TLAPS-Bench "harder" set, CCF Raft, PirateShip), plus the
# three specifications with violations. They are shown expanded on the page.
HARD = 12

LINK = re.compile(r"\[([^\]]*)\]\(([^)]*)\)")
CELL = re.compile(r"^(Solved|Unsolved)\s*·\s*\$([\d.]+)\s*·\s*([\d.]+)\s*min$")


def lean_str(s):
    return json.dumps(s, ensure_ascii=False)


def gh(rel, base="results/TLAPS-Bench"):
    """GitHub URL of a path written relative to the directory `base`."""
    rel = rel.strip()
    if rel.startswith("http"):
        return rel
    path = posixpath.normpath(posixpath.join(base, rel))
    if (REPO / path).is_file():
        return GH_BLOB + path
    return f"{GH_ROOT}/tree/main/{path}/"


BENCH = RESULTS / "TLAPS-Bench"
PROOFS = BENCH / "proofs"


def blob(path, line=None):
    rel = path.relative_to(REPO).as_posix()
    return GH_BLOB + rel + (f"#L{line}" if line else "")


def tree(path):
    return f"{GH_ROOT}/tree/main/{path.relative_to(REPO).as_posix()}/"


def find_line(text, patterns):
    """1-based line of the first match of any regex in `patterns`, or None."""
    lines = text.splitlines()
    for pat in patterns:
        rx = re.compile(pat)
        for i, line in enumerate(lines, 1):
            if rx.search(line):
                return i
    return None


TEMPORAL_DECL = r"^\s*temporal\s*(?:\([^)]*\)\s*)?"
EVENTUALLY = re.compile(r"◇|↝|⇝|~>")


def temporal_body(src, line):
    """The declaration at `line` (1-based) and its indented continuation lines."""
    lines = src.splitlines()[line - 1:]
    body = [lines[0]]
    for l in lines[1:]:
        if not l.strip() or not l[0].isspace():
            break
        body.append(l)
    return "\n".join(body)


def decl_end(lines, i):
    """0-based index of the last line of the declaration that starts at lines[i]:
    the indented lines that follow it, without trailing blank lines."""
    last = i
    for j in range(i + 1, len(lines)):
        if lines[j].strip() and not lines[j][0].isspace():
            break
        if lines[j].strip():
            last = j
    return last


def decl_url(path, lines, i):
    """URL of the declaration that starts at lines[i], as a line range."""
    return blob_range(path, i + 1, decl_end(lines, i) + 1)


def blob_range(path, start, end):
    frag = f"#L{start}" if start == end else f"#L{start}-L{end}"
    return GH_BLOB + path.relative_to(REPO).as_posix() + frag


def find_decl(path, lines, pattern):
    """URL of the first declaration matching `pattern`, or an empty string."""
    rx = re.compile(pattern)
    for i, line in enumerate(lines):
        if rx.match(line):
            return decl_url(path, lines, i)
    return ""


def module_url(path):
    """A Veil model: from its `veil module` line to its `#gen_spec` line."""
    lines = path.read_text().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("veil module"))
    end = next((i for i in range(start, len(lines)) if lines[i].startswith("#gen_spec")), len(lines) - 1)
    return blob_range(path, start + 1, end + 1)


def invariant_url(path):
    """The invariant clauses of a model, first to last, or an empty string."""
    lines = path.read_text().splitlines()
    invs = [i for i, l in enumerate(lines) if re.match(r"\s*invariant\s*\[", l)]
    return blob_range(path, invs[0] + 1, decl_end(lines, invs[-1]) + 1) if invs else ""


def step_url(path):
    """A refinement step: its `#chain_step` or `#chain_ghost` command and the proofs
    after it, up to the end of the enclosing section; for a coupling step, everything
    after the imports up to its `#check_chain_invariant`."""
    lines = path.read_text().splitlines()
    start = next((i for i, l in enumerate(lines) if re.match(r"#chain_(step|ghost)\b", l)), None)
    if start is None:
        # A coupling step: its lemmas, then `#check_chain_invariant` before the final `end`.
        start = next(i for i, l in enumerate(lines) if l.strip() and not l.startswith("import"))
        end = max(i for i, l in enumerate(lines) if re.match(r"end\s*$", l))
    else:
        end = next((i for i in range(start, len(lines)) if re.match(r"end\b", lines[i])), len(lines))
    last = max(i for i in range(start, end) if lines[i].strip())
    return blob_range(path, start + 1, last + 1)


def safety_theorem(path):
    """The name and line range of the (single) top-level theorem of a Safety.lean file."""
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"theorem\s+(\S+)", line)
        if m:
            return qualified(lines, i, m[1]), decl_url(path, lines, i)
    sys.exit(f"No theorem in {path}")


def namespace_at(lines, i):
    """The Lean namespace in effect at lines[i]: `veil module M` and `namespace M`
    open one, `end M` closes it."""
    stack = []
    for line in lines[:i]:
        m = re.match(r"(?:veil module|namespace)\s+(\S+)", line)
        if m:
            stack.append(m[1])
            continue
        m = re.match(r"end\s+(\S+)\s*$", line)
        if m and stack and stack[-1] == m[1]:
            stack.pop()
    return ".".join(stack)


def qualified(lines, i, name):
    ns = namespace_at(lines, i)
    return f"{ns}.{name}" if ns else name


def goal_targets(path):
    """Each goal proved in a standalone file: its declaration and its proof."""
    src = path.read_text()
    lines = src.splitlines()
    for i, line in enumerate(lines):
        match = re.match(r"\s*prove_(temporal|theorem_goal)_by\s*\[([^\]]+)\]", line)
        refines = re.match(r"theorem (\S+\.refines)\b", line)
        if refines:
            yield "refinement", refines[1], "", decl_url(path, lines, i), qualified(lines, i, refines[1])
        elif match:
            name = match[2]
            if match[1] == "temporal":
                decl = find_line(src, [TEMPORAL_DECL + rf"\[{re.escape(name)}\]"])
                formula = temporal_body(src, decl) if decl else ""
                kind = "liveness" if EVENTUALLY.search(formula) else "temporal"
                defn = find_decl(path, lines, TEMPORAL_DECL + rf"\[{re.escape(name)}\]")
            else:
                kind = "theorem"
                defn = find_decl(path, lines, rf"\s*theorem_goal\s*\[{re.escape(name)}\]")
            # `prove_temporal_by [p]` declares the theorem `p._proof` (Veil) and
            # `prove_theorem_goal_by [p]` the theorem `p.checked` (VeilRefinement/Frontend.lean).
            suffix = "_proof" if match[1] == "temporal" else "checked"
            yield kind, name, defn, decl_url(path, lines, i), qualified(lines, i, f"{name}.{suffix}")


def package_info(name, row):
    """Use the same Safety.lean and standalone goals as scripts/replay."""
    d = PROOFS / name
    targets, files, steps, replay = [], [], [], []
    if row["safety"]:
        replay.append(f"lake -R -Kreplay=true build {row['safety']}")
        model = d / "Original.lean"
        mlines = model.read_text().splitlines()
        safety_name, safety = safety_theorem(REPO / row["safety"])
        files.append(("Original model", module_url(model)))
        for i, line in enumerate(mlines):
            m = re.match(r"\s*safety\s*\[([^\]]+)\]", line)
            if m:
                targets.append(("safety", m[1], decl_url(model, mlines, i), safety, safety_name))
        versions = sorted(d.glob("V[0-9]*.lean"), key=lambda p: int(p.stem[1:]))
        head = versions[-1] if versions else model
        if invariant_url(head):
            files.append(("Inductive invariant", invariant_url(head)))
        if versions:
            files.append(("Final model", module_url(head)))
            steps = [(p.stem, step_url(p)) for p in sorted((d / "Steps").glob("*.lean"))]
    for goal in filter(None, row["goals"].split(";")):
        replay.append(f"lake -R -Kreplay=true lean {goal}")
        path = REPO / goal
        proved = list(goal_targets(path))
        if not proved:
            sys.exit(f"No proved goals in {path}")
        targets.extend(proved)
        # Without a safety theorem, the first goal file's model is the package's model.
        if not row["safety"] and not files:
            files.append(("Veil model", module_url(path)))
            if invariant_url(path):
                files.append(("Inductive invariant", invariant_url(path)))
    # A refinement can also discharge a temporal declaration in the original model.
    if row["safety"]:
        refines = {t[1]: (t[3], t[4]) for t in targets}
        proved = set(refines)
        for i, line in enumerate(mlines):
            m = re.match(TEMPORAL_DECL + r"\[([^\]]+)\]", line)
            if m and m[1] not in proved and m[1] + ".refines" in proved:
                targets.append(("temporal", m[1], decl_url(model, mlines, i), *refines[m[1] + ".refines"]))
    files.append(("All files", tree(d)))
    return dict(dir=name, files=files, steps=steps, targets=targets, replay=replay)


def lean_pairs(xs):
    return ", ".join(f"({lean_str(a)}, {lean_str(b)})" for a, b in xs)


def lean_package(p):
    tg = ", ".join(f"{{ kind := {lean_str(t[0])}, name := {lean_str(t[1])}, defUrl := {lean_str(t[2])}, "
                   f"proofUrl := {lean_str(t[3])}, theoremName := {lean_str(t[4])}, "
                   f"specUrl := {lean_str(t[5])}, specTheorem := {lean_str(t[6])} }}"
                   for t in p["targets"])
    replay = ", ".join(map(lean_str, p["replay"]))
    return (f"{{\n      replay := [{replay}],\n      targets := [{tg}],\n"
            f"      files := [{lean_pairs(p['files'])}],\n      steps := [{lean_pairs(p['steps'])}] }}")


def load_units():
    """Property name -> TLAPS-Bench proof unit, from each benchmark's inference.json."""
    out = []
    for f in sorted((REPO / "benchmark" / "TLAPS-Bench").rglob("inference.json")):
        units = json.loads(f.read_text()).get("upstream", {}).get("units", {})
        if units:
            # A property's unit is a file name, or a list of them.
            out.append({k: [v] if isinstance(v, str) else list(v) for k, v in units.items()})
    return out


UNITS = load_units()


def tla_theorems(o):
    """The THEOREMs of a TLAPS-Bench task (`context/benchmark.tla`): name, body, URL
    and the proof unit that the task's `BEGIN AGENT PROOF` line after it names."""
    for _, href in o["links"]:
        m = re.search(r"/results/TLAPS-Bench/(tlaps/[^/]+)/$", href)
        path = BENCH / m.group(1) / "context" / "benchmark.tla" if m else None
        if path and path.exists():
            lines = path.read_text().splitlines()
            out = []
            for i, line in enumerate(lines):
                t = re.match(r"THEOREM\s+(?:(\w+)\s*==\s*)?(.*)", line)
                if t:
                    end = i
                    while end + 1 < len(lines) and lines[end + 1].strip() and lines[end + 1][0].isspace():
                        end += 1
                    body = " ".join(l.strip() for l in lines[i:end + 1])
                    unit = next((u[1] for l in lines[end + 1:end + 3]
                                 if (u := re.match(r"\\\* BEGIN AGENT PROOF (\S+)", l))), "")
                    # Shown on the page: the theorem's name, else its statement if short.
                    statement = body[len("THEOREM"):].strip()
                    label = t[1] or (statement if len(statement) <= 40 else "THEOREM")
                    out.append((t[1] or "", body, blob_range(path, i + 1, end + 1), unit, label))
            return out
    return []


def spec_theorem(theorems, name):
    """The TLA+ theorem that states property `name`: the one for its proof unit in the
    benchmark's inference.json, else one named after it, else the first whose
    statement mentions it."""
    base = name.removesuffix(".refines")
    units = {t[3] for t in theorems}
    for table in UNITS:
        if any(set(v) & units for v in table.values()) and base in table:
            for thm, body, url, unit, label in theorems:
                if unit in table[base]:
                    return url, label
    word = re.compile(rf"(?<![\w!]){re.escape(base)}(?!\w)")
    for thm, body, url, unit, label in theorems:
        if thm == base:
            return url, label
    for thm, body, url, unit, label in theorems:
        statement = body.split("==", 1)[1] if thm else body
        if word.search(statement):
            return url, label
    return "", ""


def tla_links(o):
    """TLA+ side of a row: the TLAPS proof of each theorem in solution.tla, then the
    definitions in each module of the task context."""
    links = []
    for _, href in o["links"]:
        m = re.search(r"/results/TLAPS-Bench/(tlaps/[^/]+)/$", href)
        if not m:
            continue
        task = BENCH / m.group(1)
        solution = task / "solution.tla"
        if o["status"] == "solved" and solution.exists():
            lines = solution.read_text().splitlines()
            for i, line in enumerate(lines):
                t = re.match(r"THEOREM\s+(?:(\w+)\s*==\s*)?(.*)", line)
                if not t:
                    continue
                end = next((j for j in range(i + 1, len(lines))
                            if re.match(r"(THEOREM|LEMMA|COROLLARY|PROPOSITION)\b|={4,}", lines[j])), len(lines))
                last = max(j for j in range(i, end) if lines[j].strip())
                stmt = t[2].strip()
                label = t[1] or (stmt if len(stmt) <= 40 else stmt[:36].rstrip() + "…")
                links.append((f"TLAPS proof: {label}", blob_range(solution, i + 1, last + 1)))
        for mod in sorted((task / "context").glob("*.tla")):
            if mod.name == "benchmark.tla":
                continue
            lines = mod.read_text().splitlines()
            defs = [i for i, l in enumerate(lines) if re.match(r"[A-Za-z_]\w*(\(.*\))?\s*==", l)]
            stop = next((i for i, l in enumerate(lines) if re.match(r"={4,}", l)), len(lines))
            if defs:
                last = max(i for i in range(defs[0], stop) if lines[i].strip())
                links.append((f"Module {mod.stem}", blob_range(mod, defs[0] + 1, last + 1)))
    return links


def parse_outcome(cell):
    cell = cell.strip()
    if cell in ("—", "-", ""):
        return dict(status="missing", cost=None, minutes=None, links=[])
    links = LINK.findall(cell)
    if cell.startswith("[") and len(links) == 1 and cell.endswith(")"):
        text, href = links[0]
        if text.startswith("Violation"):
            return dict(status="violation", cost=None, minutes=None, links=[("counterexample", gh(href))])
        m = CELL.match(text)
        if not m:
            sys.exit(f"cannot parse cell {cell!r}")
        return dict(status=m.group(1).lower(), cost=float(m.group(2)), minutes=float(m.group(3)),
                    links=[("proof", gh(href))])
    # "Solved · $10.04 · 28.1 min · [CRDT](...) · [Gossip](...)"
    head = LINK.sub("", cell).strip(" ·")
    m = CELL.match(head)
    if not m:
        sys.exit(f"cannot parse cell {cell!r}")
    return dict(status=m.group(1).lower(), cost=float(m.group(2)), minutes=float(m.group(3)),
                links=[(t, gh(h)) for t, h in links])


def read_tlaps_rows():
    lines = (BENCH / "README.md").read_text().splitlines()
    start = lines.index("| Specification | TLAPS harness | InVeil |")
    rows = []
    for line in lines[start + 2:]:
        if not line.startswith("|"):
            break
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        name, url = LINK.findall(cells[0])[0]
        rows.append(dict(name=name, url=url, tlaps=parse_outcome(cells[1]), inveil=parse_outcome(cells[2])))
    return rows


def lean_float(x):
    return "none" if x is None else f"some {x}"


def lean_outcome(o):
    links = ", ".join(f"({lean_str(t)}, {lean_str(h)})" for t, h in o["links"])
    return (f"{{ status := .{o['status']}, cost := {lean_float(o['cost'])}, "
            f"minutes := {lean_float(o['minutes'])}, links := [{links}] }}")


def main():
    with (PROOFS / "index.csv").open() as f:
        index = {r["proof"]: r for r in csv.DictReader(f) if r["table"] == "tlaps-sweep"}
    rows = read_tlaps_rows()
    both = [r for r in rows if r["tlaps"]["status"] == "solved" and r["inveil"]["status"] == "solved"]
    # The two Two-phase handshake rows share one InVeil proof; FiniteMonotonic has two packages.
    print(f"rows={len(rows)} both-solved={len(both)}")
    print("TLAPS $%.2f  InVeil $%.2f" % (sum(r["tlaps"]["cost"] for r in both), sum(r["inveil"]["cost"] for r in both)))
    print("TLAPS %.0f min  InVeil %.0f min" % (sum(r["tlaps"]["minutes"] for r in both), sum(r["inveil"]["minutes"] for r in both)))

    out = []
    out.append("-- Generated by scripts/gen_data.py from ../results. Do not edit by hand.")
    out.append("import InVeilSite.Types\n")
    out.append("namespace InVeilSite.Data\n")
    out.append("open InVeilSite\n")
    out.append("def tlapsRows : List SpecRow := [")
    body = []
    for i, r in enumerate(rows):
        pkgs = []
        if r["inveil"]["status"] == "solved":
            for _, href in r["inveil"]["links"]:
                m = re.search(r"/results/TLAPS-Bench/proofs/([^/]+)/", href)
                if not m:
                    sys.exit(f"Unrecognized proof link: {href}")
                name = m.group(1)
                pkgs.append(package_info(name, index[name]))
        theorems = tla_theorems(r["tlaps"])
        for p in pkgs:
            p["targets"] = [t + spec_theorem(theorems, t[1]) for t in p["targets"]]
        for p in pkgs:
            if not p["targets"]:
                sys.exit(f"no targets found for {p['dir']}")
        body.append(f"  {{ name := {lean_str(r['name'])}, url := {lean_str(r['url'])}, hard := {'true' if i < HARD else 'false'},\n"
                    f"    tlaps := {lean_outcome(r['tlaps'])},\n"
                    f"    inveil := {lean_outcome(r['inveil'])},\n"
                    f"    tlaLinks := [{lean_pairs(tla_links(r['tlaps']))}],\n"
                    f"    packages := [{', '.join(lean_package(p) for p in pkgs)}] }}")
    out.append(",\n".join(body))
    out.append("]\n")

    with open(RESULTS / "bft" / "index.csv") as f:
        bft = list(csv.DictReader(f))
    hl = json.loads(HIGHLIGHTS.read_text()) if HIGHLIGHTS.exists() else {"protocols": [], "counterexamples": []}
    by_name = {p["name"]: p for p in hl["protocols"]}
    by_name.update({c["name"]: c for c in hl["counterexamples"]})

    def lean_hl(h):
        path = h["path"]
        if h.get("start"):
            frag = f"#L{h['start']}" + (f"-L{h['end']}" if h.get("end") and h["end"] != h["start"] else "")
            lines = f"some ({h['start']}, {h.get('end') or h['start']})"
        else:
            frag, lines = "", "none"
        url = GH_BLOB + path + frag if not path.endswith("/") else gh(path, ".")
        return (f"{{ title := {lean_str(h['title'])}, path := {lean_str(path)}, lines := {lines}, "
                f"url := {lean_str(url)}, desc := {lean_str(h['desc'])} }}")

    out.append("def bftRows : List BftRow := [")
    body = []
    for b in bft:
        p = by_name.get(b["protocol"], {})
        files = b["files"]
        dir_url = gh(files.removesuffix("/Safety.lean"), "results/bft")
        proved = b["outcome"] == "proved"
        safety = posixpath.normpath(posixpath.join("results/bft", files)) if proved else ""
        check = f"lake -R -Kreplay=true build {safety}" if proved else ""
        hls = ",\n      ".join(lean_hl(h) for h in p.get("highlights", []))
        body.append(
            f"  {{ name := {lean_str(b['protocol'])}, sourceLang := {lean_str(b['source_language'])},\n"
            f"    source := {lean_str(p.get('source') or '')}, actions := {b['actions']},\n"
            f"    clauses := {b['invariant_clauses'] or 0}, validation := {lean_str(b['model_validation'])},\n"
            f"    proved := {'true' if b['outcome'] == 'proved' else 'false'},\n"
            f"    minutes := {lean_float(float(b['agent_minutes']) if b['agent_minutes'] else None)},\n"
            f"    cost := {lean_float(float(b['cost_usd']) if b['cost_usd'] else None)},\n"
            f"    traceSteps := {b['trace_steps'] or 0}, dirUrl := {lean_str(dir_url)},\n"
            f"    check := {lean_str(check)},\n"
            f"    summary := {lean_str(p.get('summary', ''))},\n"
            f"    highlights := [\n      {hls}] }}")
    out.append(",\n".join(body))
    out.append("]\n")
    out.append("end InVeilSite.Data")
    OUT.write_text("\n".join(out) + "\n")
    print(f"wrote {OUT.relative_to(WEB)}")


if __name__ == "__main__":
    main()
