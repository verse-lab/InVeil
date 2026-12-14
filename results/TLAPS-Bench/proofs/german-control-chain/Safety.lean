import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«german-control-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem GermanControl

section
open Classical GermanControl

variable (node cacheMode requestMsg responseMsg ackMsg : Type)
  [Inhabited node] [Inhabited cacheMode] [Inhabited requestMsg]
  [Inhabited responseMsg] [Inhabited ackMsg]
  [cacheModeLabels : cacheMode_EnumClass cacheMode]
  [requestMsgLabels : requestMsg_EnumClass requestMsg]
  [responseMsgLabels : responseMsg_EnumClass responseMsg]
  [ackMsgLabels : ackMsg_EnumClass ackMsg]

local notation "OriginalSystem" => relationalTransitionSystem node cacheMode requestMsg
  responseMsg ackMsg

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem GermanControlChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Coherence th s ∧ NoThrow th s := by
  intro th s reached
  have inv := GermanControl.HeadCorrect node cacheMode requestMsg responseMsg ackMsg th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that GermanControlChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for GermanControl.
#chain_audit GermanControlChainSafety certificate GermanControl
end
