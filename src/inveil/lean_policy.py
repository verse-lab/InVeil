"""What agent-written Lean spliced into, or imported by, a checked file may contain.

Agent sources are compiled and spliced next to the concrete model, and
attached proofs are spliced before the check command, so a command in them
runs with the model's checks. Some commands would change what those checks
mean rather than prove anything: an `axiom` or a `sorry`; any code run at
elaboration time (`#eval`, `run_cmd`, `run_tac`, `by_elab`, an elaborator,
macro or simproc registered by an attribute, an `initialize`), which could
rewrite the elaborator's state (Veil's VC manager or the harness's audit
included); a `macro`, `elab` or `notation` that redefines how the concrete
text, or `#check_invariants` itself, parses (syntax extensions of an imported
module apply to the importer); `implemented_by`/`extern`/`export`/`unsafe`
code that the finite model checker would run instead of the definition (or
that would stand in for a symbol of the compiled checker), and Lean's
debugging hooks (`dbgTrace`, `dbgSleep`, ...), which print or sleep from pure
code in the compiled checker too; `native_decide`
and other trust in compiled code; a `@[veil]` registration outside an
attached proof; options outside a short allow-list (`debug.skipKernelTC`,
`maxHeartbeats 0`, `trace.*`, Veil's semantic options). They are refused
before Lean runs.

The other agent-written sources the checker compiles (an abstract or product
model, the refinement sources and their checks, an abstract model's finite
profile) get the same treatment by kind (`agent_source`): their imports are
limited to Veil and this project's refinement library (an import is code that
runs, and a module the agent wrote could hold anything), and a model may not
hold a `trusted` clause (an invariant assumed, never proved).

The text is lexed as Lean lexes it (nested comments, string, character and
raw-string literals, «escaped» identifiers), so a comment marker inside a
string, or a string marker inside a comment, cannot hide code. Where Lean's
reading depends on its token table (`<--` is `<-` then `-`, `]'` is a token),
the ambiguous spelling is refused rather than guessed.
"""

from __future__ import annotations

import functools
import re
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from typing import Literal

#: Commands, tactics and terms no agent-written source may use (all are Lean
#: keywords or names of trust escapes, so none is an ordinary identifier).
_FORBIDDEN_WORDS = (
    "axiom", "sorry", "admit", "native_decide", "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",
    "macro_rules", "macro", "elab_rules", "elab", "syntax", "declare_syntax_cat", "initialize",
    "builtin_initialize", "notation", "infixl", "infixr", "infix", "prefix", "postfix", "binder_predicate",
    "unsafe", "implemented_by", "extern", "export", "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
    "builtin_simproc", "builtin_dsimproc", "register_simp_attr", "register_grind_attr", "register_label_attr",
    "register_sym_simp_attr", "register_option", "register_builtin_option", "grind_propagator",
    "builtin_grind_propagator", "leading_parser", "trailing_parser", "include_str",
    "trace_state", "declare_config_elab", "declare_simp_like_tactic",
    # A unification hint takes part in elaborating any later term, a criterion's too, and leaves no
    # constant of it behind.
    "unif_hint",
)
_FORBIDDEN = re.compile(r"(?<![\w.'!?#])(" + "|".join(sorted(_FORBIDDEN_WORDS, key=len, reverse=True))
                        + r")(?![\w'!?])")
#: Name components that only metaprogramming, IO or trust in compiled code needs.
_FORBIDDEN_COMPONENTS = frozenset((
    "Lean", "Elab", "Meta", "MetaM", "CoreM", "TermElabM", "TacticM", "CommandElabM", "MacroM", "CommandElab",
    "TermElab", "Macro", "Syntax", "TSyntax", "Environment", "IO", "EIO", "BaseIO", "RealWorld", "EStateM",
    "addDecl", "addAndCompile", "modifyEnv", "setEnv", "ofReduceBool", "reduceBool", "ofReduceNat", "reduceNat",
    "trustCompiler", "sorryAx", "Verifier", "registerSmtVCAxiom", "smtVCAxiomExt", "isRegisteredSmtVCAxiom",
    "auditAxioms", "SmtVCAxiom",
    # Lean rejects unsafe dependencies of safe declarations. Diagnose the runtime primitives
    # explicitly here too, including qualified and escaped spellings.
    "unsafe", "unsafeCast", "unsafeBaseIO", "unsafeEIO", "unsafeIO", "ptrAddrUnsafe",
    "isExclusiveUnsafe", "withPtrAddrUnsafe", "withPtrEqUnsafe",
    # Debugging hooks can print or sleep even in safe code evaluated by the native checker.
    "dbg_trace", "dbgTrace", "dbgTraceVal", "dbgTraceIfShared", "dbgStackTrace", "dbgStackTraceIf", "dbgSleep",
    "dbgTraceState", "dbgTraceStateFn", "dbgToString", "dbgFormatAsyncState", "dbgFormatCheckedSyncState", "dbgShowTokens",
    # The windowed enumerations and their false axiom: only an explicit check's generated source has them.
    "InVeilWindowed", "explicitCheckWindow", "windowInt", "windowNat", "windowList", "windowFunctions",
))
#: For callers without an axiom audit, also screen potential tactic positions.
_STOP = re.compile(r"(?:\bby(?:\s+first\s*\|)?|<;>|[;·(]|^)[ \t]*stop(?![\w'!?])", re.MULTILINE)
#: These tactics can also be identifiers. Only check the first tactic after `by` or `<;>`,
#: optionally in a bullet. A bare bullet can be a term placeholder, and a semicolon can
#: separate statements in a `do` term. The audits check the declarations that elaborate.
_ATTEMPT_TACTIC = re.compile(r"(?:(?P<by>by)|<;>)\s*(?:·\s*)?(?P<tactic>stop|admit|trace_state)")
#: `decide +native`, `decide (config := { native := true })`.
_NATIVE = re.compile(r"\+\s*native(?![\w'!?])|(?<![\w.'!?])native\s*:=")
#: `#`-commands an agent may write; Veil's spec commands. Every other one (`#eval`, `#print`, `#exit`, `#harness_*`, ...)
#: runs code or prints text a caller would parse.
_COMMANDS = frozenset(("#gen_state", "#gen_spec", "#register_module", "#model_check", "#v"))
_COMMAND = re.compile(r"(?<![\w.'!?])#[^\W\d][\w'!?]*")
#: Names an agent may write although a component is in `_FORBIDDEN_COMPONENTS`:
#: plain data (`Lean.Name` keys a refinement's action map).
_ALLOWED_NAMES = frozenset(("Lean.Name",))
#: Options an agent may set, and the values each may take.
_POSITIVE = re.compile(r"[1-9][0-9_]*")
_NATURAL = re.compile(r"[0-9]+(?:_[0-9]+)*")
_BOOL = re.compile(r"true|false")
_OPTIONS = {"maxHeartbeats": _POSITIVE, "maxRecDepth": _POSITIVE, "synthInstance.maxHeartbeats": _POSITIVE,
            "synthInstance.maxSize": _POSITIVE, "veil.violationIsError": _BOOL, "autoImplicit": _BOOL,
            "relaxedAutoImplicit": _BOOL, "veil.smt.finiteModelFind": _BOOL}
_SET_OPTION = re.compile(r"(?<![\w.'!?])set_option(?![\w'!?])(?:\s+([^\s]+)(?:\s+([^\s]+))?)?")
_IN = re.compile(r"\s+in(?![\w'!?.»])")
#: These options can skip checks or close goals without a checked proof.
_TRUST_OPTIONS = frozenset((
    "debug.skipKernelTC", "debug.proofAsSorry", "debug.byAsSorry", "debug.terminalTacticsAsSorry",
    "veil.smt.trust", "veil.synthesizer.trust", "smt.trust", "auto.smt.trust", "auto.tptp.trust",
))
_OPTION_LINE = re.compile(
    r"^[ \t]*(?P<command>set_option)[ \t]+(?P<name>[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*)"
    r'[ \t]+(?:[^\s"]+|"[ \t]*")(?=[ \t]|$)', re.M)
#: Attributes an agent may attach in `@[...]`: proof automation and
#: unfolding hints, nothing that registers code the elaborator or compiler runs.
_ATTRIBUTES = frozenset(("simp", "grind", "grind!", "reducible", "irreducible", "semireducible", "inline",
                         "noinline", "specialize", "instance", "ext", "refl", "symm", "congr", "elab_as_elim",
                         "induction_eliminator", "cases_eliminator", "match_pattern", "inherit_doc", "deprecated",
                         "norm_cast", "push_cast", "veil_decl", "local", "scoped"))
#: What the `attribute [...] names` command may add to declarations it did
#: not make (or remove): simp and grind lemmas only.
_ATTRIBUTE_COMMAND = frozenset(("simp", "grind", "grind!", "local", "scoped"))

#: The commands allowed in refinement sources spliced inside the concrete module before `#gen_spec`:
#: the refinement, invariants, and plain Lean declarations (helpers for the state map, their
#: types, `omit ... in` before a lemma). Not Veil's spec commands (`assumption`, `trusted`,
#: state, actions, ...), which would change the concrete model, and not `attribute`/`local`,
#: which would change what its own declarations mean; `deriving` only with a stock handler.
REFINEMENT_COMMANDS = ("symbolic_refinement", "invariant", "open", "def", "noncomputable",
                       "abbrev", "theorem", "lemma", "private", "protected", "instance", "namespace", "section",
                       "end", "variable", "set_option", "example", "@[", "omit", "include", "universe", "mutual",
                       "structure", "inductive", "class", "deriving")
#: The derive handlers a `deriving` clause or command may name: Lean's own, for data.
_DERIVE_HANDLERS = frozenset(("DecidableEq", "Repr", "BEq", "Hashable", "Inhabited", "Nonempty", "Ord"))
_DERIVING = re.compile(r"(?<![\w.'!?])deriving(?![\w'!?])\s*(instance(?![\w'!?]))?")
#: Modules an agent-written source may import (each with its submodules): Veil and
#: this project's refinement library. Nothing an agent wrote, and not `Lean` itself.
IMPORT_ROOTS = ("Veil", "VeilRefinement")
_IMPORT = re.compile(r"(?<![\w.'!?])import(?![\w'!?])")
_MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_PRINT_NAME = re.compile(r"[ \t]+" + _MODULE_NAME.pattern + r"[ \t]*(?=\n|$)")
#: A `trusted` clause (`trusted invariant`): assumed by every check, proved by none.
_TRUSTED = re.compile(r"(?<![\w.'!?])trusted(?![\w'!?])")
_TRUSTED_INVARIANT = re.compile(r"^trusted\s+invariant\b", re.M)
#: In part 1, nothing may reach past the agent's own declarations: no instance
#: priority over the concrete model's instances, no local/scoped attribute.
_PART_ONE_WORDS = ("priority", "local", "scoped", "attribute", "default_instance")
_PART_ONE = re.compile(r"(?<![\w.'!?])(" + "|".join(_PART_ONE_WORDS) + r")(?![\w'!?])")
#: Veil commands that change a module's spec; after `#gen_spec` they belong to no lemma.
_VEIL_SPEC_WORDS = ("assumption", "trusted", "individual", "relation", "function", "immutable", "ghost", "action",
                    "procedure", "after_init", "safety", "invariant", "#gen_spec", "#gen_state")
_VEIL_SPEC = re.compile(r"^[ \t]*(" + "|".join(_VEIL_SPEC_WORDS) + r")\b", re.MULTILINE)
#: A new command at column zero ends a clause. A term can continue at column zero, e.g. with `∧`.
_TRUSTED_BLOCK_END = re.compile(
    r"^(?:#[A-Za-z_]\w*|@\[|(?:" + "|".join(re.escape(word) for word in (
        *_VEIL_SPEC_WORDS, *REFINEMENT_COMMANDS, "type", "sort", "attribute", "import", "veil",
        "instantiate", "prove_on_instantiation", "derive", "termination", "state_constraint", "temporal",
    )) + r")(?![\w'!?]))", re.M)


# --- Lexing -----------------------------------------------------------------

def _letter_like(c: str) -> bool:
    v = ord(c)
    return ((0x3B1 <= v <= 0x3C9 and v != 0x3BB) or (0x391 <= v <= 0x3A9 and v not in (0x3A0, 0x3A3))
            or 0x3CA <= v <= 0x3FB or 0x1F00 <= v <= 0x1FFE or 0x2100 <= v <= 0x214F or 0x1D49C <= v <= 0x1D59F
            or (0xC0 <= v <= 0xFF and v not in (0xD7, 0xF7)) or 0x100 <= v <= 0x17F)


def _subscript(c: str) -> bool:
    v = ord(c)
    return 0x2080 <= v <= 0x2089 or 0x2090 <= v <= 0x209C or 0x1D62 <= v <= 0x1D6A or v == 0x2C7C


def _id_first(c: str) -> bool:
    return c.isascii() and (c.isalpha() or c == "_") or _letter_like(c)


def _id_rest(c: str) -> bool:
    return c.isascii() and (c.isalnum() or c in "_'!?") or _letter_like(c) or _subscript(c)


_HEX = frozenset("0123456789abcdefABCDEF")
#: Symbol tokens that end in `'` (`l[i]'h`, `Σ' x, p x`, ...): the `'` after
#: them is not a character literal.
_PRIMED_TOKENS = frozenset("]×Σ⊕")
#: What may come right before a comment or character literal for Lean's token
#: table not to matter: a token can then not have started before it and run on.
_CLEAN_BEFORE = frozenset(" \n\t\r()[]{}⟨⟩,;")


#: A lexical problem: offset, the token, what is wrong with it, and why.
_LexProblem = tuple[int, str, str, str]

#: The lexical class of a character (`Lexed.classes`): code, a comment's, a literal's.
CODE, COMMENT, LITERAL = " ", "c", "s"


@dataclass(frozen=True)
class Lexed:
    """A Lean source as `lex` reads it."""

    #: The source with comments, and the contents of string and character
    #: literals, blanked (newlines and offsets kept; a string keeps its quotes).
    code: str
    #: Each character's class (`CODE`, `COMMENT`, `LITERAL`), by offset.
    classes: str
    #: Where each line comment (``--``) starts.
    line_comments: tuple[int, ...]
    #: What could not be lexed unambiguously, or is not allowed in agent text.
    problems: tuple[_LexProblem, ...]
    #: Of those, where Lean's reading may differ from this one: past the
    #: first, the comments and literals here are not certainly Lean's.
    ambiguous: tuple[_LexProblem, ...]


def _interpolation_agrees(body: str) -> bool:
    """Whether the string literal ``body`` (between its quotes, read as a plain
    string) ends at the same quote when read as an interpolated one (`s!"…"`,
    `throwError "…"`: which it is depends on Lean's grammar, not its tokens):
    each `{…}` closed within it, with no literal or comment inside."""

    depth = 0
    k = 0
    while k < len(body):
        if body[k] == "\\":
            k += 2
            continue
        if body[k] == "{":
            depth += 1
        elif body[k] == "}" and depth:
            depth -= 1
        elif depth and (body[k] in "'\"" or body.startswith(("--", "/-"), k)):
            return False
        k += 1
    return depth == 0


def _lex(text: str) -> tuple[str, list[_LexProblem]]:
    """``text`` with comments, and the contents of string and character
    literals, blanked (newlines and offsets kept; a string keeps its quotes),
    and what could not be lexed unambiguously, by offset."""

    lexed = lex(text)
    return lexed.code, list(lexed.problems)


@functools.lru_cache(maxsize=16)
def lex(text: str) -> Lexed:
    """``text`` read as Lean's tokenizer reads it, as far as comments,
    string and character literals and escaped names go (`Lexed`). A check
    reads the same text several times (the policy, its markers, its header,
    the splice): the last few are kept, as `Lexed` is never changed."""

    out = list(text)
    classes = [CODE] * len(text)
    line_comments: list[int] = []
    problems: list[_LexProblem] = []
    ambiguous: list[_LexProblem] = []
    n = len(text)

    def unsure(problem: _LexProblem) -> None:
        problems.append(problem)
        ambiguous.append(problem)

    def blank(start: int, stop: int, kind: str = COMMENT) -> None:
        for k in range(start, min(stop, n)):
            classes[k] = kind
            if out[k] != "\n":
                out[k] = " "

    def clean_before(k: int) -> bool:
        return k == 0 or text[k - 1] in _CLEAN_BEFORE or _id_rest(text[k - 1])

    def identifier(k: int) -> int:
        """End of the (dotted) identifier starting at ``k``, Lean's `identFn`."""
        while True:
            if text[k] == "«":
                stop = text.find("»", k + 1)
                if stop < 0:
                    unsure((k, "«", "unterminated escaped identifier", ""))
                    return n
                content = text[k + 1:stop]
                if not content or any(ch.isspace() or ch in "«" for ch in content):
                    problems.append((k, "«" + content[:40] + "»", "not allowed", "`«...»` may only escape a plain name"))
                out[k] = out[stop] = " "
                k = stop + 1
            else:
                k += 1
                while k < n and _id_rest(text[k]):
                    k += 1
            if k + 1 < n and text[k] == "." and (_id_first(text[k + 1]) or text[k + 1] == "«"):
                k += 1
                continue
            return k

    def digits(k: int, ok) -> int:
        while k < n and (ok(text[k]) or text[k] == "_"):
            k += 1
        return k

    def number(k: int) -> int:
        """End of the numeric literal at ``k``, Lean's `numberFn`."""
        if text[k] == "0" and k + 1 < n and text[k + 1] in "bBoOxX":
            ok = {"b": "01", "o": "01234567", "x": _HEX}[text[k + 1].lower()]
            return digits(k + 2, lambda ch: ch in ok)
        k = digits(k, str.isdigit)
        if text.startswith("..", k):
            return k
        if k < n and text[k] == ".":
            k = digits(k + 1, str.isdigit) if k + 1 < n and text[k + 1].isdigit() else k + 1
        if k < n and text[k] in "eE":
            j = k + 1 + (k + 1 < n and text[k + 1] in "+-")
            if j < n and text[j].isdigit():
                k = digits(j, str.isdigit)
        return k

    i = 0
    while i < n:
        c = text[i]
        if c == "-" and text.startswith("--", i):
            if not clean_before(i):
                unsure((i, "--", "needs a space before it", "here Lean may read it as part of a token"))
            line_comments.append(i)
            stop = text.find("\n", i)
            stop = n if stop < 0 else stop
            blank(i, stop)
            i = stop
        elif c == "/" and text.startswith("/-", i):
            if not clean_before(i):
                unsure((i, "/-", "needs a space before it", "here Lean may read it as part of a token"))
            # `/--` and `/-!` are doc-comment tokens whose body starts after them.
            j = i + (3 if i + 2 < n and text[i + 2] in "-!" else 2)
            depth = 1
            while j < n and depth:
                if text.startswith("-/", j):
                    depth -= 1
                    j += 2
                elif text.startswith("/-", j):
                    depth += 1
                    j += 2
                else:
                    j += 1
            if depth:
                unsure((i, "/-", "unterminated comment", ""))
            blank(i, j)
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                unsure((i, '"', "unterminated string literal", ""))
            elif "{" in text[i + 1:j]:
                # `s!"..{e}.."`, `m!`, `throwError "..{e}.."`: an interpolated
                # string runs the code between its braces.
                problems.append((i, "{", "not allowed in a string literal", "it could interpolate code"))
                if not _interpolation_agrees(text[i + 1:j]):
                    ambiguous.append((i, '"', "cannot be lexed exactly",
                                      "read as an interpolated string, it may end elsewhere"))
            blank(i, j + 1, LITERAL)
            out[i] = '"'
            if j < n:
                out[j] = '"'
            i = j + 1
        elif c == "'":
            if i > 0 and text[i - 1] in _PRIMED_TOKENS:
                i += 1
                continue
            j = i + 1
            if j >= n or text[j] == "'" or not clean_before(i):
                unsure((i, "'", "is ambiguous here", "Lean's reading of it depends on its token table"))
                i += 1
                continue
            if text[j] == "\\":
                q = text[j + 1] if j + 1 < n else ""
                width = {"x": 2, "u": 4}.get(q, 0)
                if q in ("\\", '"', "'", "r", "n", "t") and q:
                    j += 2
                elif width and all(ch in _HEX for ch in text[j + 2:j + 2 + width]) \
                        and len(text[j + 2:j + 2 + width]) == width:
                    j += 2 + width
                else:
                    unsure((i, "'", "invalid escape in a character literal", ""))
                    i += 1
                    continue
            else:
                j += 1
            if j >= n or text[j] != "'":
                unsure((i, "'", "unterminated character literal", ""))
                i += 1
                continue
            blank(i, j + 1, LITERAL)
            i = j + 1
        elif c == "r" and (raw_string := re.match(r"r(#*)\"", text[i:i + 64])) is not None:
            # Here, as in Lean, `r` starts a token (identifiers are consumed whole).
            hashes = len(raw_string.group(1))
            start = i + 2 + hashes
            stop = text.find('"' + "#" * hashes, start)
            if stop < 0:
                unsure((i, 'r"', "unterminated raw string literal", ""))
                stop = n
            end = stop + 1 + hashes
            blank(i, end, LITERAL)
            out[i] = '"'
            if end - 1 < n:
                out[end - 1] = '"'
            i = end
        elif c == "«" or _id_first(c):
            i = identifier(i)
        elif c == "`" and i + 1 < n and (_id_first(text[i + 1]) or text[i + 1] == "«"):
            i = identifier(i + 1)
        elif c.isdigit():
            i = number(i)
        else:
            i += 1
    return Lexed("".join(out), "".join(classes), tuple(line_comments), tuple(problems), tuple(ambiguous))


def strip_comments(text: str) -> str:
    """``text`` without comments and string literals, line numbers kept."""

    return _lex(text)[0]


# --- Transforms of a source ---------------------------------------------------
#
# What the checks compile is not the text the policy read, but that text
# spliced, cut at markers, or with its imports hoisted. Each transform reads
# the text as `lex` does, so that nothing the policy saw as a comment or a
# literal becomes code, and `same_lexing` confirms it afterwards.

_HEADER_IMPORT = re.compile(r"[ \t]*import[ \t]+(" + _MODULE_NAME.pattern + r")[ \t]*")


def ambiguity(text: str, source: str) -> str | None:
    """Why ``text`` (``source``) cannot be transformed safely, if it cannot:
    where its comments and literals are not certainly what Lean reads."""

    lexed = lex(text)
    if not lexed.ambiguous:
        return None
    offset, token, problem, why = lexed.ambiguous[0]
    return _message(token, f"{source}:{_line(lexed.code, offset, 1)}", problem, why)


def header_import_lines(lines: list[str]) -> dict[int, tuple[str, str]]:
    """The header of the source ``lines``: by line index, each leading line
    whose code is exactly ``import <Name>``, before the first other code, with
    that import and what is left of the line without it (a comment, or
    nothing). Comments may stand between those lines and after them. An
    ``import`` anywhere else, in a comment or a literal or past the header,
    is not in it: Lean refuses a real one there."""

    text = "\n".join(lines)
    lexed = lex(text)
    end = min((offset for offset, *_ in lexed.ambiguous), default=len(text))
    found: dict[int, tuple[str, str]] = {}
    start = 0
    for index, line in enumerate(lines):
        stop = start + len(line)
        code = lexed.code[start:stop]
        if code.strip():
            match = _HEADER_IMPORT.fullmatch(code)
            if match is None or stop > end:
                break
            rest = "".join(" " if lexed.classes[k] == CODE else text[k] for k in range(start, stop))
            found[index] = (f"import {match.group(1)}", rest.rstrip())
        start = stop + 1
    return found


def header_imports(text: str) -> tuple[list[str], str]:
    """The imports of ``text``'s header (`header_import_lines`), and the rest
    of it, each of those imports blanked, line numbers and comments kept."""

    lines = text.splitlines()
    header = header_import_lines(lines)
    body = [header[index][1] if index in header else line for index, line in enumerate(lines)]
    return [found for found, _ in header.values()], "\n".join(body) + ("\n" if text.endswith("\n") else "")


def code_markers(text: str, marker: str) -> list[int]:
    """Where ``marker`` (``-- …``) stands in ``text`` as a line comment of its
    own at code level: never inside a literal or another comment."""

    return [offset for offset in lex(text).line_comments if text.startswith(marker, offset)]


def marker_span(text: str, marker: str, source: str) -> tuple[int, int] | None:
    """Where ``text``'s one ``marker`` stands (`code_markers`): from it to the
    end of its line, the rest of its comment; None when it has none. Raises
    ValueError on more than one, or on a text that cannot be lexed exactly
    (`ambiguity`)."""

    problem = ambiguity(text, source)
    if problem is not None:
        raise ValueError(f"cannot locate {marker!r} in {source}: {problem}")
    at = code_markers(text, marker)
    if len(at) > 1:
        raise ValueError(f"{source} must contain at most one {marker!r} marker; found {len(at)}")
    if not at:
        return None
    stop = text.find("\n", at[0])
    return at[0], len(text) if stop < 0 else stop


def splice_marker(text: str, marker: str, replacement: str, source: str) -> str | None:
    """``text`` with ``replacement`` in place of its one ``marker`` and the rest
    of that comment (`marker_span`); None when it has none. Raises ValueError
    when the text around it would lex otherwise (`same_lexing`)."""

    span = marker_span(text, marker, source)
    if span is None:
        return None
    start, stop = span
    result = text[:start] + replacement + text[stop:]
    if not same_lexing(text, result, [(0, start, 0), (stop, len(text) - stop, start + len(replacement))]):
        raise ValueError(f"{source}: what goes in place of {marker!r} changes how the text around it reads")
    return result


def same_lexing(source: str, result: str, pieces: list[tuple[int, int, int]]) -> bool:
    """Whether each piece of ``source`` that ``result`` holds verbatim
    (``(source offset, length, result offset)``) lexes the same there: the
    same characters code, comment and literal."""

    before, after = lex(source).classes, lex(result).classes
    return all(before[at:at + size] == after[to:to + size] and source[at:at + size] == result[to:to + size]
               for at, size, to in pieces)


def _line(code: str, offset: int, first_line: int) -> int:
    return first_line + code.count("\n", 0, offset)


def _bracketed(code: str, start: int) -> tuple[str, int]:
    """The text between the `[` at ``start`` and its matching `]`."""

    depth, k = 0, start
    while k < len(code):
        if code[k] == "[":
            depth += 1
        elif code[k] == "]":
            depth -= 1
            if depth == 0:
                return code[start + 1:k], k
        k += 1
    return code[start + 1:], len(code)


def attribute_lists(code: str) -> Iterator[tuple[int, int, str]]:
    """Spans and contents of Lean attribute lists in lexed code."""
    for match in re.finditer(r"@\[|(?<![\w.'!?])attribute\s*\[", code):
        body, end = _bracketed(code, match.end() - 1)
        yield match.start(), end + 1, body


def attribute_entries(body: str) -> Iterator[str]:
    """Top-level comma-separated entries in a Lean attribute list."""
    depth, start = 0, 0
    for i, ch in enumerate(body + ","):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == "," and depth == 0:
            yield body[start:i].strip()
            start = i + 1


def _attribute_names(body: str) -> list[str]:
    """Attribute names, with a leading `-` on an erasure."""
    names = []
    for entry in attribute_entries(body):
        words = entry.split()
        while words and words[0] in ("local", "scoped"):
            words = words[1:]
        first = words[0] if words else ""
        if first == "-" and len(words) > 1:
            first = "-" + words[1]
        names.append(first or entry)
    return names


def _message(what: str, where: str, problem: str = "not allowed", why: str = "") -> str:
    """A problem, the offending token and its place first: "`what` problem (where): why"."""

    what = " ".join(what.split())
    if len(what) > 48:
        what = what[:47] + "…"
    return f"`{what}` {problem} ({where})" + (f": {why}" if why else "")


def _option_lines(text: str, code: str) -> dict[int, str]:
    """Offsets of eligible option commands and their verbatim source lines."""
    lines = {}
    for match in _OPTION_LINE.finditer(code):
        start, end = match.span("name")
        # An escaped name can look like a shorter name once the lexer blanks its delimiters.
        if text[start - 1] == "«" or text[end] == "»" or match["name"].removeprefix("weak.") in _TRUST_OPTIONS:
            continue
        newline = code.find("\n", match.end())
        lines[match.start("command")] = text[match.start():newline if newline != -1 else len(text)]
    return lines


def forbidden(text: str, source: str, *, first_line: int = 1, allow_veil: bool = False,
              temporal_proof: bool = False, original: str = "", audit_gaps: bool = False,
              display_options: Literal["scoped", "section"] | None = None,
              trace_state: bool = False, debug_commands: bool = False) -> list[str]:
    """Each use of a forbidden command in ``text``, as "`token` not allowed
    (source:line)"; with ``allow_veil``, `@[veil]` registrations pass (an
    attached manual proof is one, and is audited where it is checked). With
    ``temporal_proof``, the proof-only elaboration option
    ``veil.temporal.moduleAtoms`` also passes. Chain versions may keep option
    lines verbatim from ``original``, except for trust-changing options.
    The `attribute` command may never add `veil`. Use ``audit_gaps`` only where
    a downstream audit refuses declarations that depend on `sorryAx`.
    Only text wrapped in a section may set display options without `in`.
    The proof-attempt reader may also accept positioned `#check` and `#print` messages."""

    code, lexical = _lex(text)
    inherited: set[int] = set()
    if original:
        original_lines = set(_option_lines(original, strip_comments(original)).values())
        inherited = {offset for offset, line in _option_lines(text, code).items() if line in original_lines}

    def where(offset: int) -> str:
        return f"{source}:{_line(code, offset, first_line)}"

    found = [(offset, _message(token, where(offset), problem, why)) for offset, token, problem, why in lexical]

    def report(offset: int, what: str) -> None:
        found.append((offset, _message(what, where(offset))))

    for match in _FORBIDDEN.finditer(code):
        word = match.group(1)
        if trace_state and word == "trace_state":
            continue
        if audit_gaps and (word in ("admit", "trace_state") or
                           (word == "sorry" and match.start() > 0 and text[match.start() - 1] == "«")):
            continue
        report(match.start(), word)
    if audit_gaps:
        for match in _ATTEMPT_TACTIC.finditer(code):
            if trace_state and match["tactic"] == "trace_state":
                continue
            start, end = match.span("tactic")
            if match["by"] and match.start() > 0:
                before = code[match.start() - 1]
                if _id_rest(before) or before in ".`" or text[match.start() - 1] == "«":
                    continue
            if text[start - 1] != "«" and (end == len(text) or not (_id_rest(text[end]) or text[end] == ".")):
                report(start, match["tactic"])
    else:
        for match in _STOP.finditer(code):
            report(match.end() - len("stop"), "stop")
    for match in _NATIVE.finditer(code):
        report(match.start(), match.group(0).strip())
    for match in _COMMAND.finditer(code):
        command = match.group()
        if command in _COMMANDS or (debug_commands and (
                command == "#check" or (command == "#print" and _PRINT_NAME.match(code, match.end())))):
            continue
        report(match.start(), command)
    for match in re.finditer(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*", code):
        if match.group(0) in _ALLOWED_NAMES:
            continue
        if not _FORBIDDEN_COMPONENTS.isdisjoint(match.group(0).split(".")) and not _FORBIDDEN.fullmatch(match.group(0)):
            report(match.start(), match.group(0))
    for match in _SET_OPTION.finditer(code):
        name, value = match.group(1), match.group(2)
        if display_options and name and value and (name.startswith("pp.") or name == "format.width"):
            if _NATURAL.fullmatch(value) or (name != "format.width" and _BOOL.fullmatch(value)):
                if display_options == "section" or _IN.match(code, match.end()):
                    continue
                display = f"set_option {name} {value}"
                found.append((match.start(), _message(display, where(match.start()), why=f"write `{display} in`")))
                continue
        allowed = name is not None and value is not None and (
            (name in _OPTIONS and _OPTIONS[name].fullmatch(value)) or
            (temporal_proof and name == "veil.temporal.moduleAtoms" and _BOOL.fullmatch(value)) or
            (name.startswith("linter.") and _BOOL.fullmatch(value)))
        if not allowed and match.start() not in inherited:
            report(match.start(), " ".join(["set_option", *(part for part in (name, value) if part)]))
    for match in re.finditer(r"@\[", code):
        body, _end = _bracketed(code, match.start() + 1)
        for name in _attribute_names(body):
            if name == "veil" and allow_veil:
                continue
            if name not in _ATTRIBUTES:
                report(match.start(), f"@[{name}]")
    for match in re.finditer(r"(?<![\w.'!?])attribute\s*\[", code):
        body, _end = _bracketed(code, match.end() - 1)
        for name in _attribute_names(body):
            if name.lstrip("-") not in _ATTRIBUTE_COMMAND:
                report(match.start(), f"attribute [{name}]")
    return [message for _offset, message in sorted(found, key=lambda item: item[0])]


#: What an attached proof may hold although `forbidden` names it: potential proof gaps.
#: A gap that takes effect puts `sorryAx` among the proof's axioms, which the audit after elaboration
#: (`#harness_audit_new`) refuses; one that never runs (an unused `first` branch) changes nothing.
ATTEMPT_WORDS = ("sorry", "admit", "stop")


def attached_proofs(text: str, source: str, *, first_line: int = 1, debug_commands: bool = False) -> list[str]:
    """What `forbidden` refuses in an attached proof (`@[veil]` registrations allowed), but
    `ATTEMPT_WORDS`: whether a gap takes effect is the audit's to decide, not the text's."""

    return [problem for problem in forbidden(text, source, first_line=first_line, allow_veil=True,
                                             audit_gaps=True, display_options="scoped", trace_state=True,
                                             debug_commands=debug_commands)
            if not problem.startswith(tuple(f"`{word}` " for word in ATTEMPT_WORDS))]


#: What a refinement chain's attachments may hold besides an attached proof's text: a leaf's proof, a
#: step's single-state lemma, a leaf's proof by a tactic (`VeilChain`).
CHAIN_ATTACHMENT_WORDS = ("@[chain_leaf]", "@[chain_lemma]", "#chain_prove")


def chain_attachments(text: str, source: str, *, first_line: int = 1, allow_gaps: bool = True) -> list[str]:
    """The attached-proof policy (`attached_proofs`) for a refinement chain step's attachments, which
    may also use `CHAIN_ATTACHMENT_WORDS`. Every theorem they make is kernel-checked where the step
    uses it, and a gap that takes effect puts `sorryAx` among the final theorem's axioms, which the
    gate's audit refuses. Coupling goal files require complete proofs and screen out gaps in the text."""

    screened = (attached_proofs(text, source, first_line=first_line) if allow_gaps else
                forbidden(text, source, first_line=first_line, allow_veil=True, display_options="scoped",
                          trace_state=True))
    problems = [problem for problem in screened
                if not problem.startswith(tuple(f"`{word}` " for word in CHAIN_ATTACHMENT_WORDS))]
    return [*problems, *no_trusted(text, source, first_line=first_line)]


def temporal_proofs(text: str, source: str, *, first_line: int = 1) -> list[str]:
    """The attached-proof policy for a ``prove_temporal_by`` tactic body.

    ``veil.temporal.moduleAtoms`` changes how state atoms in the body
    elaborate; it cannot change the already-declared temporal theorem.
    Keep the exception here rather than in the options every agent source may
    set.
    """

    return [problem for problem in forbidden(text, source, first_line=first_line, allow_veil=True,
                                             temporal_proof=True, audit_gaps=True, display_options="scoped",
                                             trace_state=True)
            if not problem.startswith(tuple(f"`{word}` " for word in ATTEMPT_WORDS))]


def no_spec_commands(text: str, source: str, *, first_line: int = 1, allow: tuple[str, ...] = (),
                     why: str = "it belongs to the model") -> list[str]:
    """Each Veil spec command in ``text``, at any indentation (Lean does not
    need a command in column 0), other than those in ``allow``."""

    code = strip_comments(text)
    return [_message(m.group(1), f"{source}:{_line(code, m.start(), first_line)}", why=why)
            for m in _VEIL_SPEC.finditer(code) if m.group(1) not in allow]


def _derivings(code: str, source: str, first_line: int) -> list[str]:
    """Each `deriving` clause or `deriving instance ... for ...` command that
    names a handler other than Lean's stock ones (`_DERIVE_HANDLERS`)."""

    found = []
    for match in _DERIVING.finditer(code):
        where = f"{source}:{_line(code, match.start(), first_line)}"
        names = re.match(r"\s*([^\W\d][\w.']*(?:\s*,\s*[^\W\d][\w.']*)*)", code[match.end():])
        handlers = [name.strip() for name in names.group(1).split(",")] if names else []
        if not handlers:
            found.append(_message(match.group(0).strip(), where, "names no handler"))
        for handler in handlers:
            if handler not in _DERIVE_HANDLERS:
                found.append(_message(f"deriving {handler}", where,
                                      why=f"only {', '.join(sorted(_DERIVE_HANDLERS))} may be derived"))
        if match.group(1) and names and not re.match(r"\s+for(?![\w'!?])", code[match.end() + names.end():]):
            found.append(_message("deriving instance", where, "malformed", "write `deriving instance H for T`"))
    return found


def refinement_only(text: str, source: str, *, first_line: int = 1,
                    allowed: tuple[str, ...] = REFINEMENT_COMMANDS,
                    where: str = "(it is spliced into the concrete module)") -> list[str]:
    """Each top-level command of ``text`` (a line starting in column 0) that
    is not one of ``allowed``; closing brackets of a block are continuations.
    For refinement sources (the default ``allowed``), also each instance
    priority, `local`/`scoped` or `attribute`, at any indentation; and where
    `deriving` is allowed, each non-stock derive handler."""

    code = strip_comments(text)
    found = []
    for index, line in enumerate(code.splitlines()):
        if not line.strip() or line[0].isspace() or line[0] in "})]":
            continue
        word = re.match(r"@\[|[^\s(\[{]+", line)
        if word is None or word.group(0) not in allowed:
            found.append(_message(word.group(0) if word else line.strip(), f"{source}:{first_line + index}",
                                  why=f"only {', '.join(allowed)} may come {where}"))
    if allowed == REFINEMENT_COMMANDS:
        found += [_message(m.group(1), f"{source}:{_line(code, m.start(), first_line)}", why=f"it may not come {where}")
                  for m in _PART_ONE.finditer(code)]
    if "deriving" in allowed:
        found += _derivings(code, source, first_line)
    return found


def clauses_only(text: str, source: str) -> list[str]:
    """A clause file spliced before a module's ``#gen_spec``: `invariant`
    clauses and derivations (`derive [D] from [S₁, …]`, a clause that
    follows from others in one state, a goal of its own) and nothing
    else (no `trusted` clause, no `assumption`)."""

    allowed = ("invariant", "derive")
    return [*refinement_only(text, source, allowed=allowed, where="in a clause file"),
            *no_spec_commands(text, source, allow=("invariant",),
                              why="only `invariant` clauses and `derive` may come in a clause file"),
            *forbidden(text, source, display_options="scoped", trace_state=True)]


_MODEL_CHECK = re.compile(r"#model_check\b")
_OPEN = re.compile(r"(?<![\w.'])(open|export)(?![\w'])")
_FIN_DECL = re.compile(r"(?<![\w.'])(def|abbrev|structure|inductive|class|opaque|instance|theorem|axiom)\s+"
                       r"(?:[\w.]*\.)?Fin(?![\w'])")


def profile_only(text: str, source: str) -> list[str]:
    """A validation profile: one ``#model_check { sorts } { theory }`` and the
    proved declarations it needs (decidability instances, options), nothing
    that could change what its sizes mean: no forbidden command (a
    `notation` for `Fin`, a `sorry` decision), no `Fin` of its own, no `open`."""

    code = strip_comments(text)
    problems = []
    count = len(_MODEL_CHECK.findall(code))
    if count != 1:
        problems.append(_message("#model_check", source, f"found {count} times",
                                 "a profile must hold exactly one `#model_check { sorts } { theory }`"))
    problems += [_message(m.group(1), f"{source}:{_line(code, m.start(), 1)}", why="not in a profile")
                 for m in _OPEN.finditer(code)]
    return [*problems, *forbidden(text, source), *no_fin(text, source)]


_COMMAND_HEAD = re.compile(r"#model_check(?:\s+(?:interpreted|compiled)(?![\w']))?(?![\w'!?])\s*")


def _group_end(code: str, start: int) -> int:
    """The offset past the bracket that closes the one at ``start`` (any of
    `(`, `{`, `[` nested), or -1 when the brackets do not match."""

    closing = {"(": ")", "{": "}", "[": "]"}
    stack: list[str] = []
    for k in range(start, len(code)):
        if code[k] in closing:
            stack.append(closing[code[k]])
        elif code[k] in ")}]":
            if not stack or stack.pop() != code[k]:
                return -1
            if not stack:
                return k + 1
    return -1


def model_check_terms(text: str) -> tuple[str, str] | None:
    """The sort and theory terms of a profile's first `#model_check { sorts } { theory }`
    (the theory `{}` when it gives none), or None when it has none or its brackets do not match."""

    code = strip_comments(text)
    head = _COMMAND_HEAD.search(code)
    if head is None:
        return None
    terms: list[str] = []
    k = head.end()
    while len(terms) < 2 and k < len(code) and code[k] == "{":
        end = _group_end(code, k)
        if end < 0:
            return None
        terms.append(code[k:end])
        k = end
        while k < len(code) and code[k].isspace():
            k += 1
    if not terms:
        return None
    return terms[0], terms[1] if len(terms) > 1 else "{}"


def no_fin(text: str, source: str) -> list[str]:
    """A model a profile instantiates may not declare its own `Fin`: the
    profile's ``Fin n`` would then mean that, not a sort of size n."""

    code = strip_comments(text)
    return [_message(m.group(0), f"{source}:{_line(code, m.start(), 1)}",
                     why="a model a profile instantiates may not declare its own `Fin`")
            for m in _FIN_DECL.finditer(code)]


def imports_only(text: str, source: str, *, first_line: int = 1, roots: tuple[str, ...] = IMPORT_ROOTS,
                 modules: tuple[str, ...] = ()) -> list[str]:
    """Each `import` of a module other than ``roots`` (and their submodules)
    and ``modules``. Lean runs an imported module's initializers, and its
    commands and syntax become the importer's: a module the agent wrote, or
    `Lean` itself, would bring what `forbidden` refuses in the text."""

    code = strip_comments(text)
    found = []
    for match in _IMPORT.finditer(code):
        k = match.end()
        # `import all M` (Lean's module system); `public`/`meta` come before `import`.
        while True:
            word = re.match(r"\s+(all|runtime)(?![\w'!?«])", code[k:])
            if word is None:
                break
            k += word.end()
        k += len(code[k:]) - len(code[k:].lstrip())
        name = _MODULE_NAME.match(text, k)
        if name is not None and (name.end() == len(text) or text[name.end()].isspace()):
            plain = True
            module = name.group(0)
        else:
            plain = False
            module = re.split(r"\s", text[k:k + 64], maxsplit=1)[0]
        where = f"{source}:{_line(code, match.start(), first_line)}"
        if not plain:
            found.append(_message(f"import {module}".strip(), where, why="write the module's plain name"))
        elif module not in modules and not any(module == root or module.startswith(root + ".") for root in roots):
            allowed = ", ".join([*(f"{root}, {root}.*" for root in roots), *modules])
            found.append(_message(f"import {module}", where, why=f"only {allowed} may be imported"))
    return found


def _trusted_blocks(text: str, lexed: Lexed) -> dict[int, str]:
    """A top-level trusted invariant and its continuation lines, keyed by offset.

    Use the lexer to find declaration boundaries, then compare the source itself so whitespace
    inside string literals and the layout of terms are preserved.
    """
    blocks = {}
    for match in _TRUSTED_INVARIANT.finditer(lexed.code):
        next_command = _TRUSTED_BLOCK_END.search(lexed.code, match.end())
        end = next_command.start() if next_command else len(text)
        while end > match.end() and (lexed.classes[end - 1] == COMMENT or text[end - 1].isspace()):
            end -= 1
        blocks[match.start()] = text[match.start():end]
    return blocks


def no_trusted(text: str, source: str, *, first_line: int = 1, original: str = "") -> list[str]:
    """Refuse trusted clauses, allowing verbatim copies from ``original`` when supplied."""

    lexed = lex(text)
    matches = list(_TRUSTED.finditer(lexed.code))
    if not matches:
        return []
    blocks = _trusted_blocks(text, lexed) if original else {}
    allowed = Counter(_trusted_blocks(original, lex(original)).values()) if blocks else Counter()
    problems = []
    for match in matches:
        offset = match.start()
        block = blocks.get(offset)
        if block is not None and allowed[block]:
            allowed[block] -= 1
            continue
        problems.append(_message("trusted", f"{source}:{_line(lexed.code, offset, first_line)}",
                                 why="a trusted clause is assumed by every check and proved by none"))
    return problems


def agent_model(text: str, source: str) -> list[str]:
    """An agent-written Veil model (abstract, product, first-order): Veil's
    spec commands, `assumption` and `#gen_spec` included (an assumption is
    part of the model, and the refinement relates it to the concrete one),
    but no `trusted` clause, no import outside `IMPORT_ROOTS`, nothing
    `forbidden`."""

    return [*imports_only(text, source), *forbidden(text, source), *no_trusted(text, source)]


def agent_refinement(text: str, source: str) -> list[str]:
    """An agent-written refinement source or check (bundled after both
    models): refinement declarations and plain Lean, without Veil
    spec command (both models are finalized; one there could only change them),
    no import outside `IMPORT_ROOTS`, nothing `forbidden`."""

    return [*imports_only(text, source), *forbidden(text, source),
            *no_spec_commands(text, source, why="the refinement sources may not change a model's spec")]


def agent_profile(text: str, source: str) -> list[str]:
    """An agent-written finite-check profile (`profile_only`), importing nothing
    outside `IMPORT_ROOTS`."""

    return [*imports_only(text, source), *profile_only(text, source)]


def agent_setup(text: str, source: str) -> list[str]:
    """An agent-written executable setup (``concrete.exec_setup``), spliced
    into the concrete model after `#gen_spec`: instances (candidate lists for
    picks, `Decidable`), definitions, theorems and options. No command of any
    kind (the checker builds the executable model and runs the search itself),
    no Veil spec command and no `trusted` clause (it may not change the
    model), no `Fin` of its own, no import outside `IMPORT_ROOTS`, nothing
    `forbidden`: every instance it gives is a proof Lean's kernel checks, so a
    step the executable model takes with them is a step of the model."""

    code = strip_comments(text)
    commands = [_message(m.group(0), f"{source}:{_line(code, m.start(), 1)}",
                         why="an executable setup holds instances and definitions, no command")
                for m in re.finditer(r"(?m)^[ \t]*#[A-Za-z_]\w*", code)]
    return [*imports_only(text, source), *forbidden(text, source), *commands,
            *no_spec_commands(text, source, why="an executable setup may not change the model's spec"),
            *no_trusted(text, source), *no_fin(text, source)]


def agent_source(text: str, source: str, kind: str) -> list[str]:
    """What ``text``, an agent-written source of ``kind`` (``model``,
    ``refinement``, ``profile``, ``setup`` or ``invariants``), may not contain;
    empty when it may be compiled."""

    checks = {"model": agent_model, "refinement": agent_refinement, "profile": agent_profile,
              "setup": agent_setup, "invariants": clauses_only}
    if kind not in checks:
        raise ValueError(f"unknown kind of agent-written source {kind!r}")
    return checks[kind](text, source)
