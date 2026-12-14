import VeilRefinement.Frontend

/-! Translation of the GermanControl TLA+ module's Coherence task. `ptrValid`
    represents `curPtr ∈ NODE`; when it is false, the TLA+ value is NoNode,
    and `curPtr` holds the fixed node `ptrNone`, so that NoNode is one state
    as in TLA+. -/
veil module GermanControlConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end GermanControlConcrete
