import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«german-data-chain».Original
import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

/-!
# GermanData refines GermanControl

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of the GermanControl TLA+ module's Coherence task. `ptrValid`
    represents `curPtr ∈ NODE`; when it is false, the TLA+ value is NoNode,
    and `curPtr` holds the fixed node `ptrNone`, so that NoNode is one state
    as in TLA+. -/
veil module GermanControl

type node
enum controlCacheMode = {I, S, E}
enum controlRequestMsg = {EmptyReq, ReqS, ReqE}
enum controlResponseMsg = {EmptyResp, Invalidate, GntS, GntE}
enum controlAckMsg = {EmptyAck, InvAck}

function cache : node → controlCacheMode
function chan1 : node → controlRequestMsg
function chan2 : node → controlResponseMsg
function chan3 : node → controlAckMsg
relation invSet : node → Bool
relation shrSet : node → Bool
individual exGntd : Bool
individual curCmd : controlRequestMsg
individual curPtr : node
individual ptrValid : Bool
immutable individual ptrNone : node
immutable relation inNode : node → Bool

#gen_state

after_init {
  cache N := I
  chan1 N := EmptyReq
  chan2 N := EmptyResp
  chan3 N := EmptyAck
  invSet N := false
  shrSet N := false
  exGntd := false
  curCmd := EmptyReq
  curPtr := ptrNone
  ptrValid := false
}

action SendReq (i : node) (c : controlRequestMsg) {
  require inNode i
  require chan1 i = EmptyReq
  require c = ReqS ∨ c = ReqE
  require (c = ReqS ∧ cache i = I) ∨
    (c = ReqE ∧ (cache i = I ∨ cache i = S))
  chan1 i := c
}

action RecvReq (i : node) {
  require inNode i
  require curCmd = EmptyReq
  require chan1 i = ReqS ∨ chan1 i = ReqE
  curCmd := chan1 i
  curPtr := i
  ptrValid := true
  chan1 i := EmptyReq
  invSet N := if inNode N then shrSet N else invSet N
}

action SendInv (i : node) {
  require inNode i
  require chan2 i = EmptyResp
  require invSet i
  require curCmd = ReqE ∨ (curCmd = ReqS ∧ exGntd)
  chan2 i := Invalidate
  invSet i := false
}

action SendInvAck (i : node) {
  require inNode i
  require chan2 i = Invalidate
  require chan3 i = EmptyAck
  chan2 i := EmptyResp
  chan3 i := InvAck
  cache i := I
}

action RecvInvAck (i : node) {
  require inNode i
  require chan3 i = InvAck
  require curCmd ≠ EmptyReq
  chan3 i := EmptyAck
  shrSet i := false
  exGntd := false
}

action SendGnt (i : node) {
  require inNode i
  require curCmd = ReqS ∨ curCmd = ReqE
  require ptrValid ∧ curPtr = i
  require chan2 i = EmptyResp
  require ¬ exGntd
  require curCmd = ReqE → (∀ N, inNode N → ¬ shrSet N)
  if curCmd = ReqS then
    chan2 i := GntS
  else
    chan2 i := GntE
  shrSet i := true
  exGntd := decide (curCmd = ReqE)
  curCmd := EmptyReq
  curPtr := ptrNone
  ptrValid := false
}

action RecvGnt (i : node) {
  require inNode i
  require chan2 i = GntS ∨ chan2 i = GntE
  if chan2 i = GntS then
    cache i := S
  else
    cache i := E
  chan2 i := EmptyResp
}

safety [Coherence]
  inNode N1 → inNode N2 → N1 ≠ N2 →
    (cache N1 = E → cache N2 = I) ∧
    (cache N1 = S → (cache N2 = I ∨ cache N2 = S))

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end GermanControl

/-! ## Refinement map -/

-- The source instance drops cache and channel data while retaining the control fields.
refinement_map Refinement {
  sorts node := node
  theory_map th => { ptrNone := th.ptrNone, inNode := th.inNode }
  state_map c => {
    cache := fun n => if c.cacheModeOf n = GermanData.cacheMode_EnumClass.I then GermanControl.controlCacheMode_EnumClass.I else if c.cacheModeOf n = GermanData.cacheMode_EnumClass.S then GermanControl.controlCacheMode_EnumClass.S else GermanControl.controlCacheMode_EnumClass.E
    chan1 := fun n => if c.chan1Cmd n = GermanData.requestMsg_EnumClass.EmptyReq then GermanControl.controlRequestMsg_EnumClass.EmptyReq else if c.chan1Cmd n = GermanData.requestMsg_EnumClass.ReqS then GermanControl.controlRequestMsg_EnumClass.ReqS else GermanControl.controlRequestMsg_EnumClass.ReqE
    chan2 := fun n => if c.chan2Cmd n = GermanData.responseMsg_EnumClass.EmptyResp then GermanControl.controlResponseMsg_EnumClass.EmptyResp else if c.chan2Cmd n = GermanData.responseMsg_EnumClass.Invalidate then GermanControl.controlResponseMsg_EnumClass.Invalidate else if c.chan2Cmd n = GermanData.responseMsg_EnumClass.GntS then GermanControl.controlResponseMsg_EnumClass.GntS else GermanControl.controlResponseMsg_EnumClass.GntE
    chan3 := fun n => if c.chan3Cmd n = GermanData.ackMsg_EnumClass.EmptyAck then GermanControl.controlAckMsg_EnumClass.EmptyAck else GermanControl.controlAckMsg_EnumClass.InvAck
    curCmd := if c.curCmd = GermanData.requestMsg_EnumClass.EmptyReq then GermanControl.controlRequestMsg_EnumClass.EmptyReq else if c.curCmd = GermanData.requestMsg_EnumClass.ReqS then GermanControl.controlRequestMsg_EnumClass.ReqS else GermanControl.controlRequestMsg_EnumClass.ReqE
    invSet := c.invSet
    shrSet := c.shrSet
    exGntd := c.exGntd
    curPtr := c.curPtr
    ptrValid := c.ptrValid
  }
}

#refinement_goal Refinement : GermanData => GermanControl

/-! ## Forward simulation -/

open GermanData

theorem Refinement.forwardSimulation : Refinement.ProofObligation := by
  intro hInv
  unfold Refinement.Obligation
  intros
  constructor
  · intro th _
    simp [GermanControl.relationalTransitionSystem, GermanControl.Assumptions]
  · intro th s _ hi
    simp only [relationalTransitionSystem] at hi
    simp only [nextSimp, actSimp, substateSimp] at hi
    obtain ⟨d, _, rfl⟩ := hi
    simp only [GermanControl.relationalTransitionSystem]
    simp only [nextSimp, actSimp, substateSimp]
    dsimp only [setIn]
    simp [Refinement.stateMap, Refinement.theoryMap]
  · intro th s lbl post _ hr hs
    cases lbl with
    | Store i d =>
      right
      veil_dsimp only [GermanData.Next, GermanData.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨_, _, _, rfl⟩ := hs
      rfl
    | stutter =>
      right
      veil_dsimp only [GermanData.Next, GermanData.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      subst hs
      rfl
    | SendReq i c =>
      left
      refine ⟨.SendReq i (if c = GermanData.requestMsg_EnumClass.ReqS then GermanControl.controlRequestMsg_EnumClass.ReqS else GermanControl.controlRequestMsg_EnumClass.ReqE), ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, h4, rfl⟩ := hs
      simp only [Refinement.stateMap, Refinement.theoryMap]
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · grind
      · grind
      · grind
      · congr 1
        funext x
        grind
    | RecvReq i =>
      left
      refine ⟨.RecvReq i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, rfl⟩ := hs
      simp only [Refinement.stateMap, Refinement.theoryMap]
      and_intros
      all_goals first | grind | (congr 1 <;> (try funext x) <;> grind)
    | SendInv i =>
      left
      refine ⟨.SendInv i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, h4, rfl⟩ := hs
      simp only [Refinement.stateMap, Refinement.theoryMap]
      and_intros
      all_goals first | grind | (congr 1 <;> (try funext x) <;> grind)
    | SendInvAck i =>
      left
      refine ⟨.SendInvAck i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hs
      split at h4 <;> subst h4 <;>
      (simp only [Refinement.stateMap, Refinement.theoryMap] at *
       and_intros
       all_goals first | grind | (congr 1 <;> (try funext x) <;> grind))
    | RecvInvAck i =>
      left
      refine ⟨.RecvInvAck i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hs
      split at h4 <;> subst h4 <;>
      (simp only [Refinement.stateMap, Refinement.theoryMap] at *
       and_intros
       all_goals first | grind | (congr 1 <;> (try funext x) <;> grind))
    | SendGnt i =>
      left
      refine ⟨.SendGnt i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
      split at h8 <;> subst h8 <;> split <;>
      (simp only [Refinement.stateMap, Refinement.theoryMap] at *
       and_intros
       all_goals first | grind | (congr 1 <;> (try funext x) <;> grind))
    | RecvGnt i =>
      left
      refine ⟨.RecvGnt i, ?_⟩
      veil_dsimp only [GermanData.Next, GermanData.NextTr, GermanControl.Next, GermanControl.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3⟩ := hs
      split at h3 <;> subst h3 <;> split <;>
      (simp only [Refinement.stateMap, Refinement.theoryMap] at *
       and_intros
       all_goals first | grind | (congr 1 <;> (try funext x) <;> grind))

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem Refinement.refines : Refinement.Obligation := by
  apply Refinement.forwardSimulation
  unfold Refinement.BaselineInvariant
  intros
  apply GermanData.HeadCorrect
  assumption

#chain_audit Refinement.refines certificate GermanData
