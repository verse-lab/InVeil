import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«lamport-mutex-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem LamportMutex

section
open Classical LamportMutex
open TLA

variable (proc : Type)
  [Inhabited proc]

local notation "OriginalSystem" => relationalTransitionSystem proc (List Msg)

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem LamportMutexChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Mutex th s ∧ BoundedNetwork th s ∧ NoThrow th s := by
  intro th s reached
  have inv := LamportMutex.HeadCorrect proc th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that LamportMutexChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for LamportMutex.
#chain_audit LamportMutexChainSafety certificate LamportMutex
end
