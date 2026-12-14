import Lean
import Lean.Elab.Tactic.Grind.Main
import VeilHarness.QuietGrind

/-!
`grind`'s failure report (asserted facts, equivalence classes, thresholds reached) is a tree of trace
nodes. The language server turns every trace node of a diagnostic into the bare text `(trace)`
(`Lean.Widget.InteractiveDiagnostic.toDiagnostic`), so a proof attempt elaborated through it gets
only `(trace)` where the report was. `open scoped InVeil.PlainGrind` makes `grind`'s errors plain
text, rendered as the command line renders them (every trace node and its children), when they are
displayed. `grind` runs as before: the same goals close and the same goals fail.

Only the proof attempts open it (`proof_attempt.attempt_text`); the root `VeilHarness` module does
not import it, so the full check and its proofs are elaborated exactly as before. Every `grind` runs
without its report unless it asks for one (`VeilHarness.QuietGrind`), so this applies to
`grind +verbose`.
-/

open Lean Elab Tactic

namespace InVeil.PlainGrind

/-- ``msg`` rendered as plain text, when it is displayed: nothing is formatted for an error that a
combinator such as `first` catches. -/
def plain (msg : MessageData) : MessageData :=
  .lazy fun _ => do
    let text : Except IO.Error Format ← EIO.toBaseIO msg.format
    match text with
    | Except.ok text => pure (.ofFormat text)
    | Except.error _ => pure msg

/-- Every form of the `grind` syntax (`grind`, `grind only [..]`, `grind [..]`, a configuration,
`grind => ..`), by Lean's own elaborator; its error, as plain text. `no_fallback`: otherwise Lean,
on the error, tries the next elaborator of the syntax (Lean's own, again) and reports its error. -/
@[scoped tactic Lean.Parser.Tactic.grind, no_fallback]
def evalPlainGrind : Tactic := fun stx => do
  try
    Lean.Elab.Tactic.evalGrind stx
  catch
    | .error ref msg => throw (.error ref (plain (← addMessageContext msg)))
    | ex => throw ex

end InVeil.PlainGrind
