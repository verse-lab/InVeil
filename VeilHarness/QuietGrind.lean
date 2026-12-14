import Lean

/-!
`grind` without its diagnostics by default: every `grind` the harness elaborates runs as
`grind -verbose`, unless its configuration names `verbose` itself (`grind +verbose`,
`grind (verbose := true)`, or `(config := { verbose := true })`).

`grind`'s failure report lists every fact it asserted and every equivalence class. A goal with a
large hypothesis, such as an unsplit disjunction of every action of a model, gives a report of
hundreds of kilobytes, once per failing `grind`; a proof attempt with a few dozen of them exceeds
what Lean Beam can return in one reply (8 MiB), and every attempt of that body fails the same way.

`verbose` decides only what is reported, not what `grind` does (Lean 4.35):

* `Lean.Meta.Grind.goalToMessageData` (`Meta/Tactic/Grind/PP.lean`) adds the asserted facts,
  equivalence classes, case splits and thresholds to the failed goal only when it is set;
* `Lean.Meta.Grind.Result.toMessageData` (`Meta/Tactic/Grind/Main.lean`) adds the issues and
  the global counters only when it is set;
* `Lean.Meta.Sym.reportIssueIfVerbose` (`Meta/Sym/SymM.lean`) records an issue, which only those
  messages show, only when it is set;
* the interactive `grind => …` mode (`Elab/Tactic/Grind/BuiltinTactic.lean`) logs the solver
  state after a step only when it is set.

Nothing else reads it: the same goals close and the same goals fail. Lean's own `try?` runs
`grind` with `verbose := false` for the same reason (`Elab/Tactic/Try.lean`).

The default is a macro on `grind`'s syntax, not a rewrite of the proof text: the expansion keeps
the original syntax's positions, so every error still points into the author's text. It is
`no_fallback`: when `grind -verbose` fails, Lean reports that failure instead of running the
next elaborator of the syntax, a verbose `grind`, a second time.

`VeilHarness`, `VeilHarness.PlainGrind` (every proof attempt) and `VeilChain.Step` import it, so
the proof attempts, the lemma modules, the full check and the chain steps all elaborate `grind`
the same way.
-/

open Lean

namespace InVeil.QuietGrind

/-- Whether the configuration ``stx`` of a `grind` names `verbose` anywhere. -/
partial def namesVerbose : Syntax → Bool
  | .ident _ _ name _ => name.eraseMacroScopes == `verbose
  | .node _ _ args => args.any namesVerbose
  | _ => false

/-- `grind …` as `grind -verbose …`, unless its configuration names `verbose`. -/
@[macro Lean.Parser.Tactic.grind, no_fallback]
def quietGrind : Macro := fun stx => do
  let config := stx[1]
  if namesVerbose config then Macro.throwUnsupported
  let item ← `(Lean.Parser.Tactic.configItem| -verbose)
  return stx.setArg 1 (config.setArg 0 (mkNullNode (config[0].getArgs.push item)))

end InVeil.QuietGrind
