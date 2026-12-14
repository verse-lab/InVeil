"""Restoring part of a level's certificate from the level before (`CheckerService.restore_certificate`).

The level before's certificate gives each of its goals an entry: a solver row
(proven from some or all of the clauses), a hand proof, or a derivation. This
module turns those entries into attempts on the new level, through the action
map (`carry.json`: which earlier action each action refines) and the clauses
the migration agent renamed or split (`ghost_refinement.clause_map`):

- a solver goal proven from picked premises: the same goal of each refining
  action, with each premise replaced by what replaced it, for `check_premises`;
- a hand proof: its goals on the new level, the proof's body for `try_proof`.

Nothing of an earlier row is trusted: every attempt runs again under the new
model. Each attempt has a key (`attempt_key`): the new level's model, the
goal's clause text, and the premises' texts or the proof's text. The agent may
rewrite its clauses and its map many times; an attempt whose key already
failed is not run again.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from typing import Any

from .ledger import digest

#: Goals every level has, whatever its actions: the initializer and the derivations.
SHARED_ACTIONS = ("initializer", "derive")

_JOINT_HEADER = re.compile(r"prove_veil_invariant_goals[^\n]*?\bby\b")
_THEOREM_BODY = re.compile(r":=\s*(?=by\b)")


def proof_body(text: str, *, joint: bool) -> str | None:
    """The part of an attached proof file `try_proof` takes as ``body``: after a joint goal's header (which
    ends with its ``by``), or from a theorem's ``by`` after its ``:=``. None when neither is found."""

    found = (_JOINT_HEADER if joint else _THEOREM_BODY).search(text)
    return None if found is None else text[found.end():].rstrip() + "\n"


@dataclass
class Attempt:
    """One earlier entry tried on the new level."""

    how: str  # "smt" (check_premises) or "proof" (try_proof)
    goals: list[tuple[str, str]]  # (action, clause) on the new level
    earlier: dict[str, Any]  # the entry it comes from: its goals and how they were proven
    premises: list[str] = field(default_factory=list)  # smt: the premises, by their names on the new level
    file: str | None = None  # proof: the earlier proof's file
    body: str | None = None  # proof: its body
    key: str = ""

    def report(self) -> dict[str, Any]:
        return {"how": self.how, "goals": [list(goal) for goal in self.goals], "earlier": self.earlier,
                **({"premises": self.premises} if self.how == "smt" else {"file": self.file})}


def attempt_key(attempt: Attempt, *, layer: str, model: str, clauses: Mapping[str, str],
                proof_premises: Iterable[str] = ()) -> str:
    """What decides an attempt's outcome: the new level's model (`smt_cache.model_key`), its goals with
    their clauses' texts, and the premises' texts (a solver attempt) or the proof's text with the texts of
    the clauses it can read (a hand proof). The same key, the same outcome."""

    named = attempt.premises if attempt.how == "smt" else list(proof_premises)
    return digest(json.dumps({
        "how": attempt.how, "layer": layer, "model": model,
        "goals": sorted([action, clauses.get(clause, "")] for action, clause in attempt.goals),
        "premises": {name: clauses.get(name, "") for name in sorted(set(named))},
        "body": attempt.body if attempt.how == "proof" else None}, sort_keys=True).encode())


def attempts(entries: Mapping[tuple[str, str], dict[str, Any]], *, premise_names: Callable[[dict], list[str] | None],
             every: Callable[[dict], set[str] | None], refining: Mapping[str, list[str]],
             renames: Mapping[str, list[str]], clauses: Mapping[str, str],
             proof_text: Callable[[str], str | None],
             derived: Iterable[str] | None = None) -> tuple[list[Attempt], list[dict[str, Any]]]:
    """The attempts the earlier certificate's ``entries`` (goal → its row) give on the new level, and a report
    of the entries that give none, with why. ``premise_names``: a solver row's premises (`smt_cache.
    premise_names`); ``every``: the clauses its check had, to tell a pick from all of them; ``refining``:
    earlier action → the new level's actions that refine it; ``renames``: `ghost_refinement.clause_map`;
    ``clauses``: the new level's clause texts by name, its safety properties included; ``proof_text``: an
    earlier proof file's text; ``derived``: the clauses the new level's clause file derives (`derive [X]`):
    a derivation's goal is tried only once its derivation is there, and until then reported, so that a later
    call tries it."""

    made = set(derived) if derived is not None else None

    def missing(goals: Iterable[tuple[str, str]]) -> list[str]:
        found = [f"clause {c}" for c in sorted({c for _, c in goals if c not in clauses})]
        if made is not None:
            found += sorted({f"derive [{c}]" for a, c in goals if a == "derive" and c in clauses and c not in made})
        return found

    found: list[Attempt] = []
    skipped: list[dict[str, Any]] = []

    def parts(name: str) -> list[str]:
        return renames.get(name, [name])

    def actions(action: str) -> list[str]:
        return [action] if action in SHARED_ACTIONS else list(refining.get(action, []))

    seen_files: set[str] = set()
    for (action, clause), row in sorted(entries.items()):
        earlier = {"goal": [action, clause], "entry": row.get("row")}
        if row.get("row") == "derived":
            continue  # Decided by its derivation and sources, which have entries of their own.
        if not actions(action):
            skipped.append({**earlier, "why": f"no action of this level refines `{action}`"})
            continue
        if row.get("row") == "proof":
            file = str(row.get("file"))
            if file in seen_files:
                continue  # A joint proof: one attempt for all its goals.
            seen_files.add(file)
            from .smt_cache import proof_goals

            goals = proof_goals(row)
            text = proof_text(file)
            body = None if text is None else proof_body(text, joint=len(goals) > 1 or "joint" in row)
            if body is None:
                skipped.append({**earlier, "file": file, "why": "the earlier proof's body could not be read"})
                continue
            for now in actions(action):
                mapped = [(now if a == action else a, part) for a, c in goals for part in parts(c)]
                gone = missing(mapped)
                if gone:
                    skipped.append({**earlier, "file": file, "why": f"no {', '.join(gone)} on this level yet"})
                    continue
                found.append(Attempt("proof", mapped, {**earlier, "goals": [list(g) for g in goals]},
                                     file=file, body=body))
            continue
        premises = premise_names(row)
        if premises is None:
            continue  # An initializer goal: every check runs it again.
        if set(premises) >= (every(row) or set(premises) | {""}):
            continue  # Proven from every clause: the level's own check tries that again.
        mapped_premises = sorted({part for name in premises for part in parts(name)})
        for now in actions(action):
            for part in parts(clause):
                gone = [f"clause {c}" for c in sorted({c for c in mapped_premises if c not in clauses})]
                gone += missing([(now, part)])
                if gone:
                    skipped.append({**earlier, "premises": premises,
                                    "why": f"no {', '.join(gone)} on this level yet"})
                    continue
                found.append(Attempt("smt", [(now, part)], {**earlier, "premises": premises},
                                     premises=mapped_premises))
    return found, skipped
