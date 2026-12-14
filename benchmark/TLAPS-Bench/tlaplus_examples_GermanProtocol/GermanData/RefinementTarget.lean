import VeilRefinement.Frontend

/-! Translation of the GermanControl TLA+ module's Coherence task. `ptrValid`
    represents `curPtr ∈ NODE`; when it is false, the TLA+ value is NoNode,
    and `curPtr` holds the fixed node `ptrNone`, so that NoNode is one state
    as in TLA+. -/
veil module GermanControlConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end GermanControlConcrete
