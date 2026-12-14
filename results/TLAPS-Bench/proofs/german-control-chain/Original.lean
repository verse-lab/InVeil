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
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Translation of the GermanControl TLA+ module's Coherence task. `ptrValid`
    represents `curPtr ∈ NODE`; when it is false, the TLA+ value is NoNode,
    and `curPtr` holds the fixed node `ptrNone`, so that NoNode is one state
    as in TLA+. -/

veil module GermanControl

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
enum cacheMode = {I, S, E}
enum requestMsg = {EmptyReq, ReqS, ReqE}
enum responseMsg = {EmptyResp, Invalidate, GntS, GntE}
enum ackMsg = {EmptyAck, InvAck}

function cache : node → cacheMode
function chan1 : node → requestMsg
function chan2 : node → responseMsg
function chan3 : node → ackMsg
relation invSet : node → Bool
relation shrSet : node → Bool
individual exGntd : Bool
individual curCmd : requestMsg
individual curPtr : node
individual ptrValid : Bool
immutable individual ptrNone : node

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

action SendReq (i : node) (c : requestMsg) {
  require chan1 i = EmptyReq
  require c = ReqS ∨ c = ReqE
  require (c = ReqS ∧ cache i = I) ∨
    (c = ReqE ∧ (cache i = I ∨ cache i = S))
  chan1 i := c
}

action RecvReq (i : node) {
  require curCmd = EmptyReq
  require chan1 i = ReqS ∨ chan1 i = ReqE
  curCmd := chan1 i
  curPtr := i
  ptrValid := true
  chan1 i := EmptyReq
  invSet N := shrSet N
}

action SendInv (i : node) {
  require chan2 i = EmptyResp
  require invSet i
  require curCmd = ReqE ∨ (curCmd = ReqS ∧ exGntd)
  chan2 i := Invalidate
  invSet i := false
}

action SendInvAck (i : node) {
  require chan2 i = Invalidate
  require chan3 i = EmptyAck
  chan2 i := EmptyResp
  chan3 i := InvAck
  cache i := I
}

action RecvInvAck (i : node) {
  require chan3 i = InvAck
  require curCmd ≠ EmptyReq
  chan3 i := EmptyAck
  shrSet i := false
  exGntd := false
}

action SendGnt (i : node) {
  require curCmd = ReqS ∨ curCmd = ReqE
  require ptrValid ∧ curPtr = i
  require chan2 i = EmptyResp
  require ¬ exGntd
  require curCmd = ReqE → (∀ N, ¬ shrSet N)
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
  require chan2 i = GntS ∨ chan2 i = GntE
  if chan2 i = GntS then
    cache i := S
  else
    cache i := E
  chan2 i := EmptyResp
}

safety [Coherence]
  N1 ≠ N2 →
    (cache N1 = E → cache N2 = I) ∧
    (cache N1 = S → (cache N2 = I ∨ cache N2 = S))

-- The build's draft invariant
-- shrSet over-approximates every node that holds a copy or a protocol message
invariant [cache_shr] cache N ≠ I → shrSet N
invariant [gnt_shr] (chan2 N = GntS ∨ chan2 N = GntE) → shrSet N
invariant [invmsg_shr] chan2 N = Invalidate → shrSet N
invariant [ack_shr] chan3 N = InvAck → shrSet N
invariant [invSet_shr] invSet N → shrSet N
-- exclusive ownership: exGntd marks it, and then shrSet has at most one node
invariant [cacheE_ex] cache N = E → exGntd
invariant [gntE_ex] chan2 N = GntE → exGntd
invariant [ex_unique] exGntd ∧ shrSet N1 ∧ shrSet N2 → N1 = N2
-- an invalidation in flight
invariant [ack_cacheI] chan3 N = InvAck → cache N = I
invariant [ack_chan2] chan3 N = InvAck → chan2 N = EmptyResp
invariant [ack_notinv] chan3 N = InvAck → ¬ invSet N
invariant [invmsg_notinv] chan2 N = Invalidate → ¬ invSet N
invariant [pending_cmd] (chan2 N = Invalidate ∨ chan3 N = InvAck) → (curCmd = ReqE ∨ (curCmd = ReqS ∧ exGntd))
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/german-control-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end GermanControl
