import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.tendermint.Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem TendermintSingle

section
open Classical TendermintSingle
open TLA

variable (replica rnd value senders Phase LastAction : Type)
  [Inhabited replica] [Inhabited rnd] [Inhabited value]
  [Inhabited senders] [Inhabited Phase] [Inhabited LastAction]
  [TLA.FinSet replica senders]
  [PhaseLabels : Phase_EnumClass Phase]
  [LastActionLabels : LastAction_EnumClass LastAction]

local notation "OriginalSystem" => relationalTransitionSystem replica rnd value senders Phase
  LastAction

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTTendermintSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Agreement th s ∧ Validity th s ∧ IndTypeOk th s ∧ NoThrow th s := by
  intro th s reached
  have inv := TendermintSingle.HeadCorrect replica rnd value senders Phase LastAction th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that BFTTendermintSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for TendermintSingle.
#chain_audit BFTTendermintSafety certificate TendermintSingle
end
