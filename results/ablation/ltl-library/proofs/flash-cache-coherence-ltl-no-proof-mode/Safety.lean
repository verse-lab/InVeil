import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«ltl-library».proofs.«flash-cache-coherence-ltl-no-proof-mode».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem FlashProtocol

section
open Classical FlashProtocol

variable (node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd :
  Type)
  [Inhabited node] [Inhabited data] [Inhabited nodeCmd]
  [Inhabited cacheMode] [Inhabited uniCmdU] [Inhabited invCmdT]
  [Inhabited rpCmdT] [Inhabited wbCmdT] [Inhabited shwbCmdT]
  [Inhabited nakcCmdT] [Inhabited reqCmd]
  [nodeCmdLabels : nodeCmd_EnumClass nodeCmd]
  [cacheModeLabels : cacheMode_EnumClass cacheMode]
  [uniCmdULabels : uniCmdU_EnumClass uniCmdU]
  [invCmdTLabels : invCmdT_EnumClass invCmdT]
  [rpCmdTLabels : rpCmdT_EnumClass rpCmdT]
  [wbCmdTLabels : wbCmdT_EnumClass wbCmdT]
  [shwbCmdTLabels : shwbCmdT_EnumClass shwbCmdT]
  [nakcCmdTLabels : nakcCmdT_EnumClass nakcCmdT]
  [reqCmdLabels : reqCmd_EnumClass reqCmd]

local notation "OriginalSystem" => relationalTransitionSystem node data nodeCmd cacheMode
  uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem FlashCacheCoherenceLtlNoProofModeSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ CacheDataProp th s ∧ MemDataProp th s ∧ Lemma_1 th s ∧ Lemma_2 th s ∧
      Lemma_3 th s ∧ Lemma_4 th s ∧ NoThrow th s := by
  intro th s reached
  have inv := FlashProtocol.HeadCorrect node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, noThrow⟩

-- Check that FlashCacheCoherenceLtlNoProofModeSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for FlashProtocol.
#chain_audit FlashCacheCoherenceLtlNoProofModeSafety certificate FlashProtocol
end
