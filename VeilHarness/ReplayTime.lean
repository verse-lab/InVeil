import Lean

open Lean

register_option inveil.replay : Bool := {
  defValue := false
  descr := "Allow twice the wall time for published proofs."
}

namespace InVeil

/-- Scale a duration once, before computing a deadline. Resource counts and
time remaining until an existing deadline are already in their final units. -/
def replayTime (opts : Options) (duration : Nat) : Nat :=
  if inveil.replay.get opts then 2 * duration else duration

end InVeil
