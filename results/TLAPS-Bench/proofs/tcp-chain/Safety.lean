import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«tcp-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem tcp

section
open Classical tcp
open TLA

variable (peer stateT msgT : Type)
  [Inhabited peer] [Inhabited stateT] [Inhabited msgT]
  [stateTLabels : stateT_EnumClass stateT]
  [msgTLabels : msgT_EnumClass msgT]

local notation "OriginalSystem" => relationalTransitionSystem peer stateT msgT (List msgT)

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem TcpChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := tcp.HeadCorrect peer stateT msgT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that TcpChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for tcp.
#chain_audit TcpChainSafety certificate tcp
end
