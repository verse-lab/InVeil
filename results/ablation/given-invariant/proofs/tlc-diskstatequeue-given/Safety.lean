import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«tlc-diskstatequeue-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem DiskStateQueue

section
open Classical DiskStateQueue
open TLA

variable (thread monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT
  readerStepT putT retT : Type)
  [Inhabited thread] [Inhabited monitorT] [Inhabited pcT]
  [Inhabited opT] [Inhabited kindT] [Inhabited stageT]
  [Inhabited enqT] [Inhabited deqT] [Inhabited suspT]
  [Inhabited finT] [Inhabited ckptT] [Inhabited writerStepT]
  [Inhabited readerStepT] [Inhabited putT] [Inhabited retT]
  [monitorTLabels : monitorT_EnumClass monitorT]
  [pcTLabels : pcT_EnumClass pcT]
  [opTLabels : opT_EnumClass opT]
  [kindTLabels : kindT_EnumClass kindT]
  [stageTLabels : stageT_EnumClass stageT]
  [enqTLabels : enqT_EnumClass enqT]
  [deqTLabels : deqT_EnumClass deqT]
  [suspTLabels : suspT_EnumClass suspT]
  [finTLabels : finT_EnumClass finT]
  [ckptTLabels : ckptT_EnumClass ckptT]
  [writerStepTLabels : writerStepT_EnumClass writerStepT]
  [readerStepTLabels : readerStepT_EnumClass readerStepT]
  [putTLabels : putT_EnumClass putT]
  [retTLabels : retT_EnumClass retT]

local notation "OriginalSystem" => relationalTransitionSystem thread (Finset thread) monitorT
  pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT putT retT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem TlcDiskstatequeueGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      DeadlockFree th s ∧ NoThrow th s := by
  intro th s reached
  have inv := DiskStateQueue.HeadCorrect thread monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT putT retT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that TlcDiskstatequeueGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for DiskStateQueue.
#chain_audit TlcDiskstatequeueGivenSafety certificate DiskStateQueue
end
