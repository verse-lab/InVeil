"""Checks on Lean text that the tool puts into a command it generates as one
of its terms: one braced term, read as Lean's lexer reads it, with no
command, tactic, comment or literal in it."""

from __future__ import annotations

import re

from . import lean_policy

#: The longest term text accepted.
MAX_TEXT = 8000


class TermError(ValueError):
    """A term that cannot go into a generated command, with why."""


#: Words that begin a command, which a term never holds: one in a criterion's text
#: would close the generated command's term and run code of its own.
_COMMAND_WORDS = ("namespace", "section", "end", "def", "theorem", "lemma", "abbrev", "instance", "structure",
                  "inductive", "class", "open", "variable", "universe", "axiom", "opaque", "example", "macro",
                  "syntax", "elab", "attribute", "set_option", "mutual", "noncomputable", "private", "protected",
                  "import", "export", "initialize", "builtin_initialize", "unsafe", "partial", "deriving")
_COMMAND_WORD = re.compile(r"(?<![\w.'!?])(" + "|".join(_COMMAND_WORDS) + r")(?![\w'!?])")
_BY = re.compile(r"(?<![\w.'!?])by(?![\w'!?])")
_CHAR = re.compile(r"'(?:\\.[^']*|[^'\\])'")


def _masked(code: str) -> str:
    """``code`` with each escaped identifier (``«...»``) blanked, offsets
    kept, as Lean's lexer reads it: no brace or word inside one counts
    (``«}»`` is a name, not a brace). A comment, or a string or character
    literal, is a `TermError`: a criterion's term has no use for one,
    and Lean's comment and string grammar (``/-/-/`` is a whole comment; raw
    strings, interpolation) is not this scan's to match. A trailing ``--``
    would also comment out what the generated command puts after the term. So
    is an unterminated escaped identifier."""

    out: list[str] = []
    k, n = 0, len(code)
    while k < n:
        ch = code[k]
        if code.startswith(("--", "/-"), k):
            raise TermError("no comment may appear in it")
        if ch == "«":
            stop = code.find("»", k + 1)
            if stop < 0:
                raise TermError("an unterminated `«`")
            out.append("x" * (stop + 1 - k))
            k = stop + 1
            continue
        if ch == '"':
            raise TermError("no string literal may appear in it")
        if ch == "'" and (k == 0 or not (code[k - 1].isalnum() or code[k - 1] in "_'!?")) \
                and _CHAR.match(code, k) is not None:
            raise TermError("no character literal may appear in it")
        out.append(ch)
        k += 1
    return "".join(out)


def _braced(code: str, start: int) -> int:
    """The offset just past the `}` matching the `{` at ``start`` (in comment-free, `_masked` ``code``)."""

    depth = 0
    for k in range(start, len(code)):
        if code[k] == "{":
            depth += 1
        elif code[k] == "}":
            depth -= 1
            if depth == 0:
                return k + 1
    raise TermError("an unbalanced `{`")


def term_problems(name: str, text: str) -> list[str]:
    """Why ``text`` cannot go into a generated command as one of its terms:
    it must be one braced term, read as Lean reads it (`_masked`), with no
    command or command word in it and nothing `lean_policy.forbidden` refuses."""

    if len(text) > MAX_TEXT:
        return [f"{name}: longer than {MAX_TEXT} characters"]
    try:
        masked = _masked(text).strip()
    except TermError as exc:
        return [f"{name}: {exc}"]
    if not masked.startswith("{"):
        return [f"{name}: write one braced term, `{{ ... }}`"]
    try:
        closed = _braced(masked, 0)
    except TermError as exc:
        return [f"{name}: {'unbalanced braces' if 'unbalanced' in str(exc) else exc}"]
    found = []
    if masked[closed:].strip():
        found.append(f"{name}: nothing may follow its closing `}}`")
    if "#" in masked:
        found.append(f"{name}: no command may appear in it")
    if _BY.search(masked):
        # A tactic would run with the checked file's simp and grind lemmas.
        found.append(f"{name}: no tactic may appear in it (`by`)")
    found += [f"{name}: no command may appear in it (`{word}`)"
              for word in dict.fromkeys(m.group(1) for m in _COMMAND_WORD.finditer(masked))]
    return found + [f"{name}: {problem}" for problem in lean_policy.forbidden(text, name)]
