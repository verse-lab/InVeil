import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«key-value-store-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem KeyValueStore

section
open Classical KeyValueStore

variable (key value txId : Type)
  [Inhabited key] [Inhabited value] [Inhabited txId]

local notation "OriginalSystem" => relationalTransitionSystem key value txId

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem KeyValueStoreChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := KeyValueStore.HeadCorrect key value txId th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that KeyValueStoreChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for KeyValueStore.
#chain_audit KeyValueStoreChainSafety certificate KeyValueStore
end
