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
import VeilRefinement
import VeilChain
import ShrinkVCPremises

/-! Translation of GermanDataModel.tla and its five state safety properties.
    `ptrValid` represents the distinction between a node pointer and NoNode. -/
private structure GermanControlView (node mode request response ack : Type) where
  cache : node → mode
  chan1 : node → request
  chan2 : node → response
  chan3 : node → ack
  invalidating : node → Bool
  sharing : node → Bool
  granted : Bool
  command : request
  pointer : Option node

private def atNode {node field : Type} [DecidableEq node]
    (before : node → field) (key : node) (value : field) : node → field :=
  fun n => if n = key then value else before n

-- Control's complete next-state predicate under the data-erasing map.
private def germanControlStep {node mode request response ack : Type}
    [DecidableEq node] [DecidableEq request] [DecidableEq response]
    (invalid shared exclusive : mode) (emptyReq reqS reqE : request)
    (emptyResp invalidate gntS gntE : response) (emptyAck invAck : ack)
    (inNode : node → Bool) (before after : GermanControlView node mode request response ack) : Prop :=
  after = before ∨ ∃ n : node, inNode n ∧ (
    (before.chan1 n = emptyReq ∧ ∃ cmd : request,
      ((cmd = reqS ∧ before.cache n = invalid) ∨
        (cmd = reqE ∧ (before.cache n = invalid ∨ before.cache n = shared))) ∧
      after = { before with chan1 := atNode before.chan1 n cmd }) ∨
    (before.command = emptyReq ∧ (before.chan1 n = reqS ∨ before.chan1 n = reqE) ∧
      after = { before with
        command := before.chan1 n, pointer := some n,
        invalidating := fun k => if inNode k then before.sharing k else before.invalidating k,
        chan1 := atNode before.chan1 n emptyReq }) ∨
    (before.chan2 n = emptyResp ∧ before.invalidating n = true ∧
      (before.command = reqE ∨ (before.command = reqS ∧ before.granted = true)) ∧
      after = { before with
        chan2 := atNode before.chan2 n invalidate,
        invalidating := atNode before.invalidating n false }) ∨
    (before.chan2 n = invalidate ∧ before.chan3 n = emptyAck ∧
      after = { before with
        chan2 := atNode before.chan2 n emptyResp, chan3 := atNode before.chan3 n invAck,
        cache := atNode before.cache n invalid }) ∨
    (before.chan3 n = invAck ∧ before.command ≠ emptyReq ∧
      after = { before with
        chan3 := atNode before.chan3 n emptyAck, sharing := atNode before.sharing n false,
        granted := false }) ∨
    ((before.command = reqS ∨ before.command = reqE) ∧
      before.pointer = some n ∧ before.chan2 n = emptyResp ∧ before.granted = false ∧
      (before.command = reqE → ∀ k, inNode k → before.sharing k = false) ∧
      after = { before with
        chan2 := atNode before.chan2 n (if before.command = reqS then gntS else gntE),
        sharing := atNode before.sharing n true, granted := decide (before.command = reqE),
        command := emptyReq, pointer := none }) ∨
    ((before.chan2 n = gntS ∨ before.chan2 n = gntE) ∧
      after = { before with
        cache := atNode before.cache n (if before.chan2 n = gntS then shared else exclusive),
        chan2 := atNode before.chan2 n emptyResp }))

veil module GermanData

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
type value
enum cacheMode = {I, S, E}
enum requestMsg = {EmptyReq, ReqS, ReqE}
enum responseMsg = {EmptyResp, Invalidate, GntS, GntE}
enum ackMsg = {EmptyAck, InvAck}

immutable relation dataValue : value → Bool
immutable individual NoData : value
immutable individual ptrNone : node
immutable relation inNode : node → Bool

function cacheModeOf : node → cacheMode
function cacheData : node → value
function chan1Cmd : node → requestMsg
function chan1Data : node → value
function chan2Cmd : node → responseMsg
function chan2Data : node → value
function chan3Cmd : node → ackMsg
function chan3Data : node → value
relation invSet : node → Bool
relation shrSet : node → Bool
individual exGntd : Bool
individual curCmd : requestMsg
individual curPtr : node
individual ptrValid : Bool
individual memData : value
individual auxData : value

#gen_state

assumption [no_data_outside_data] ¬ dataValue NoData

after_init {
  let d : value :| dataValue d
  cacheModeOf N := I
  cacheData N := NoData
  chan1Cmd N := EmptyReq
  chan1Data N := NoData
  chan2Cmd N := EmptyResp
  chan2Data N := NoData
  chan3Cmd N := EmptyAck
  chan3Data N := NoData
  invSet N := false
  shrSet N := false
  exGntd := false
  curCmd := EmptyReq
  curPtr := ptrNone
  ptrValid := false
  memData := d
  auxData := d
}

action Store (i : node) (d : value) {
  require inNode i
  require dataValue d
  require cacheModeOf i = E
  cacheData i := d
  auxData := d
}

action SendReq (i : node) (c : requestMsg) {
  require inNode i
  require chan1Cmd i = EmptyReq
  require c = ReqS ∨ c = ReqE
  require (c = ReqS ∧ cacheModeOf i = I) ∨
    (c = ReqE ∧ (cacheModeOf i = I ∨ cacheModeOf i = S))
  chan1Cmd i := c
}

action RecvReq (i : node) {
  require inNode i
  require curCmd = EmptyReq
  require chan1Cmd i = ReqS ∨ chan1Cmd i = ReqE
  curCmd := chan1Cmd i
  curPtr := i
  ptrValid := true
  chan1Cmd i := EmptyReq
  invSet N := if inNode N then shrSet N else invSet N
}

action SendInv (i : node) {
  require inNode i
  require chan2Cmd i = EmptyResp
  require invSet i
  require curCmd = ReqE ∨ (curCmd = ReqS ∧ exGntd)
  chan2Cmd i := Invalidate
  invSet i := false
}

action SendInvAck (i : node) {
  require inNode i
  require chan2Cmd i = Invalidate
  require chan3Cmd i = EmptyAck
  chan2Cmd i := EmptyResp
  chan2Data i := NoData
  chan3Cmd i := InvAck
  if cacheModeOf i = E then
    chan3Data i := cacheData i
  else
    chan3Data i := NoData
  cacheModeOf i := I
  cacheData i := NoData
}

action RecvInvAck (i : node) {
  require inNode i
  require chan3Cmd i = InvAck
  require curCmd ≠ EmptyReq
  shrSet i := false
  if exGntd then
    exGntd := false
    memData := chan3Data i
    chan3Cmd i := EmptyAck
    chan3Data i := NoData
  else
    chan3Cmd i := EmptyAck
}

action SendGnt (i : node) {
  require inNode i
  require curCmd = ReqS ∨ curCmd = ReqE
  require ptrValid ∧ curPtr = i
  require chan2Cmd i = EmptyResp
  require ¬ exGntd
  require curCmd = ReqE → (∀ N, inNode N → ¬ shrSet N)
  if curCmd = ReqS then
    chan2Cmd i := GntS
  else
    chan2Cmd i := GntE
  chan2Data i := memData
  shrSet i := true
  exGntd := decide (curCmd = ReqE)
  curCmd := EmptyReq
  curPtr := ptrNone
  ptrValid := false
}

action RecvGnt (i : node) {
  require inNode i
  require chan2Cmd i = GntS ∨ chan2Cmd i = GntE
  if chan2Cmd i = GntS then
    cacheModeOf i := S
  else
    cacheModeOf i := E
  cacheData i := chan2Data i
  chan2Cmd i := EmptyResp
  chan2Data i := NoData
}

-- Explicit source stuttering on the projected behavior.
action stutter { pure () }

safety [DataProp]
  (¬ exGntd → memData = auxData) ∧
  (inNode N → cacheModeOf N ≠ I → cacheData N = auxData)

safety [TransactionConsistency]
  (curCmd = EmptyReq) ↔ ¬ ptrValid

safety [DirectoryAccurate]
  inNode N → (cacheModeOf N = S ∨ cacheModeOf N = E) → shrSet N

safety [ExclusiveIsolation]
  inNode N1 → cacheModeOf N1 = E →
    exGntd ∧
    (inNode N2 → N1 ≠ N2 →
      cacheModeOf N2 = I ∧
      chan2Cmd N2 ≠ GntS ∧ chan2Cmd N2 ≠ GntE ∧
      chan3Cmd N2 ≠ InvAck)

safety [WritebackCarriesLatest]
  inNode N1 → chan3Cmd N1 = InvAck ∧ curCmd ≠ EmptyReq ∧ exGntd →
    chan3Data N1 = auxData ∧
    (inNode N2 → N1 ≠ N2 →
      cacheModeOf N2 ≠ E ∧
      chan2Cmd N2 ≠ GntE ∧
      chan3Cmd N2 ≠ InvAck)

ghost function controlView :
    GermanControlView node cacheMode requestMsg responseMsg ackMsg :=
  { cache := fun n => cacheModeOf n
    chan1 := fun n => chan1Cmd n
    chan2 := fun n => chan2Cmd n
    chan3 := fun n => chan3Cmd n
    invalidating := fun n => invSet n
    sharing := fun n => shrSet n
    granted := exGntd
    command := curCmd
    pointer := if ptrValid then some curPtr else none }

ghost relation controlInit :=
  (∀ n : node, inNode n → cacheModeOf n = I ∧ chan1Cmd n = EmptyReq ∧
    chan2Cmd n = EmptyResp ∧ chan3Cmd n = EmptyAck ∧ ¬ invSet n ∧ ¬ shrSet n) ∧
  ¬ exGntd ∧ curCmd = EmptyReq ∧ ¬ ptrValid

ghost relation controlNext (previous : GermanControlView node cacheMode requestMsg responseMsg ackMsg) :=
  germanControlStep I S E EmptyReq ReqS ReqE EmptyResp Invalidate GntS GntE EmptyAck InvAck
    inNode previous controlView

-- Baseline clauses for GermanData (direct inference, no abstraction).
-- Argument: the home directory (shrSet) over-approximates every node holding
-- or about to hold or return a copy; exGntd means a single sharer whose copy
-- is E, in flight as GntE, or being written back as InvAck; Invalidate/InvAck
-- messages live only inside a transaction (curCmd ≠ EmptyReq), and for a ReqS
-- transaction only while exGntd.  Data: every live copy (cache ≠ I, Gnt in
-- flight, exclusive writeback) carries auxData; memory does when ¬exGntd.

-- ===== Representation / directory bookkeeping (control) =====

-- RecvReq copies shrSet into invSet; RecvInvAck clears shrSet only after invSet was cleared.
invariant [inv_implies_shr] inNode N → invSet N → shrSet N
-- SendInv sends only to invSet nodes; RecvInvAck must not drop a node with Invalidate pending.
invariant [chan2_inv_implies_shr] inNode N → chan2Cmd N = Invalidate → shrSet N
-- SendInvAck answers an Invalidate; RecvInvAck consumes it and clears shrSet together.
invariant [chan3_ack_implies_shr] inNode N → chan3Cmd N = InvAck → shrSet N
-- SendGnt sets shrSet with the grant.
invariant [chan2_gnt_implies_shr] inNode N → (chan2Cmd N = GntS ∨ chan2Cmd N = GntE) → shrSet N

-- ===== Protocol argument (control) =====

-- An exclusive grant has a single sharer (SendGnt ReqE requires an empty directory).
invariant [exgntd_unique_sharer] exGntd → inNode N1 → inNode N2 → shrSet N1 → shrSet N2 → N1 = N2
-- Invalidations and acks only exist inside a transaction.
invariant [chan2_inv_busy] inNode N → chan2Cmd N = Invalidate → curCmd ≠ EmptyReq
invariant [chan3_ack_busy] inNode N → chan3Cmd N = InvAck → curCmd ≠ EmptyReq
-- In a ReqS transaction, invalidation only happens while the exclusive copy is outstanding.
invariant [chan2_inv_reqs_exgntd] inNode N → chan2Cmd N = Invalidate → curCmd = ReqS → exGntd
invariant [chan3_ack_reqs_exgntd] inNode N → chan3Cmd N = InvAck → curCmd = ReqS → exGntd
-- A node is invalidated at most once per transaction.
invariant [chan2_inv_not_invset] inNode N → chan2Cmd N = Invalidate → ¬ invSet N
invariant [chan3_ack_not_invset] inNode N → chan3Cmd N = InvAck → ¬ invSet N
-- After SendInvAck the node holds nothing until a new grant.
invariant [chan3_ack_cache_I] inNode N → chan3Cmd N = InvAck → cacheModeOf N = I
invariant [chan3_ack_chan2_empty] inNode N → chan3Cmd N = InvAck → chan2Cmd N = EmptyResp
-- Exclusive copies, and exclusive grants in flight, exist only under exGntd.
invariant [cache_E_exgntd] inNode N → cacheModeOf N = E → exGntd
invariant [chan2_gntE_exgntd] inNode N → chan2Cmd N = GntE → exGntd
invariant [chan2_gntS_not_exgntd] inNode N → chan2Cmd N = GntS → ¬ exGntd
-- SendGnt ReqE requires an empty directory, so the grantee holds I until RecvGnt.
invariant [chan2_gntE_cache_I] inNode N → chan2Cmd N = GntE → cacheModeOf N = I
-- The exclusive sharer's copy is in its cache, in flight as GntE, or written back as InvAck.
invariant [exgntd_sharer_state] exGntd → inNode N → shrSet N →
  cacheModeOf N = E ∨ chan2Cmd N = GntE ∨ chan3Cmd N = InvAck
-- An Invalidate under exGntd goes to the E holder (SendInvAck then writes cacheData back).
invariant [chan2_inv_exgntd_cache_E] inNode N → chan2Cmd N = Invalidate → exGntd → cacheModeOf N = E

-- ===== Data =====

-- DataProp, split: memory is current when no exclusive copy exists.
invariant [mem_latest] ¬ exGntd → memData = auxData
-- DataProp, split: every valid cache line is current.
invariant [cache_latest] inNode N → cacheModeOf N ≠ I → cacheData N = auxData
-- SendGnt copies memData (current, since ¬exGntd) into the grant.
invariant [chan2_gnt_data] inNode N → (chan2Cmd N = GntS ∨ chan2Cmd N = GntE) → chan2Data N = auxData
-- The exclusive writeback carries the E holder's current data.
invariant [chan3_ack_data] inNode N → chan3Cmd N = InvAck → exGntd → chan3Data N = auxData

-- ===== Safety properties derived in one state =====

derive [DataProp] from [mem_latest, cache_latest]
derive [ExclusiveIsolation] from [cache_E_exgntd, DirectoryAccurate, exgntd_unique_sharer,
  chan2_gnt_implies_shr, chan3_ack_implies_shr]
derive [WritebackCarriesLatest] from [chan3_ack_data, chan3_ack_implies_shr, exgntd_unique_sharer,
  DirectoryAccurate, chan2_gnt_implies_shr]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/german-data-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end GermanData
