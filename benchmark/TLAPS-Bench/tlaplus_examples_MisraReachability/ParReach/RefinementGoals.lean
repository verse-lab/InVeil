import ParReach
import ReachableProofs
import TraceRefinement
import Mathlib.Basic.Finite.Defs

namespace MisraRefinement

open MisraParReachConcrete MisraReachableConcrete

private abbrev ParTheory (node worker : Type) :=
  MisraParReachConcrete.Theory node worker MisraParReachConcrete.pcT_IndT

private abbrev SeqTheory (node : Type) :=
  MisraReachableConcrete.Theory node MisraReachableConcrete.pcT_IndT

private abbrev ParState (node worker : Type) :=
  MisraParReachConcrete.State
    (MisraParReachConcrete.FieldAbstractType node worker MisraParReachConcrete.pcT_IndT)

private abbrev SeqState (node : Type) :=
  MisraReachableConcrete.State
    (MisraReachableConcrete.FieldAbstractType node MisraReachableConcrete.pcT_IndT)

def projectTheory {node worker : Type} (th : ParTheory node worker) : SeqTheory node :=
  { succ := th.succ, root := th.root, reachable := th.reachable, distance := th.distance }

/-- The ParReach instance substitutes the union of the pending sets for
    vroot, and marks the sequential algorithm done when every worker is done. -/
def projectState {node worker : Type} (s : ParState node worker)
    [∀ n, Decidable (∃ p : worker, s.toVroot p n = true)]
    [Decidable (∀ p : worker, s.pc p = .PcDone)] : SeqState node :=
  { marked := s.marked
    vroot := fun n => s.vroot n || decide (∃ p : worker, s.toVroot p n = true)
    pc := if ∀ p : worker, s.pc p = .PcDone then .PcDone else .PcA }

-- The union of labels for one source worker, excluding explicit stuttering.
def workerStep {node worker : Type} (p : worker) :
    MisraParReachConcrete.Label node worker MisraParReachConcrete.pcT_IndT → Prop
  | .aSelect q _ => q = p
  | .aDone q => q = p
  | .b q => q = p
  | .cAdd q _ => q = p
  | .cDone q => q = p
  | .stutter => False

/-- The source's fair parallel behaviors map to sequential behaviors with
    no abstract fairness requirement. -/
def Refinement (node worker : Type) [Inhabited node] [Inhabited worker] [Finite worker] : Prop := by
  classical
  let parallel := MisraParReachConcrete.relationalTransitionSystem node worker
    MisraParReachConcrete.pcT_IndT
  let sequential := MisraReachableConcrete.relationalTransitionSystem node
    MisraReachableConcrete.pcT_IndT
  exact ∀ th states, TlapsBench.behavior parallel th states →
    (∀ p : worker, TlapsBench.weaklyFair
      (TlapsBench.nonstutteringAction parallel th (workerStep p)) states) →
    TlapsBench.behavior sequential (projectTheory th) (fun i => projectState (states i))

end MisraRefinement
