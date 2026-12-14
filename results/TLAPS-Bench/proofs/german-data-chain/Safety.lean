import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«german-data-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem GermanData

section
open Classical GermanData

variable (node value cacheMode requestMsg responseMsg ackMsg : Type)
  [Inhabited node] [Inhabited value] [Inhabited cacheMode]
  [Inhabited requestMsg] [Inhabited responseMsg] [Inhabited ackMsg]
  [cacheModeLabels : cacheMode_EnumClass cacheMode]
  [requestMsgLabels : requestMsg_EnumClass requestMsg]
  [responseMsgLabels : responseMsg_EnumClass responseMsg]
  [ackMsgLabels : ackMsg_EnumClass ackMsg]

local notation "OriginalSystem" => relationalTransitionSystem node value cacheMode requestMsg
  responseMsg ackMsg

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem GermanDataChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      DataProp th s ∧ TransactionConsistency th s ∧ DirectoryAccurate th s ∧ ExclusiveIsolation
      th s ∧ WritebackCarriesLatest th s ∧ NoThrow th s := by
  intro th s reached
  have inv := GermanData.HeadCorrect node value cacheMode requestMsg responseMsg ackMsg th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, noThrow⟩

-- Check that GermanDataChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for GermanData.
#chain_audit GermanDataChainSafety certificate GermanData
end
