import VeilRefinement.Frontend

/-! Translation of InternalMemory_proof/InternalMemory.tla
    and InternalMemory_proof/MemoryInterface.tla (with
    InternalMemory_proofDefs.tla and InternalMemory_proof.tla). Target: `TypeCorrect == ISpec => []TypeInvariant`. -/
veil module SpecifyingSystemsInternalMemoryConcrete

-- CONSTANTS Proc, Adr, Val; `memInt` ranges over an uninterpreted sort.
type proc
type adr
type val
type memIntT

enum ctlT = {rdy, busy, done}
-- Which part of `MReq \cup Val \cup {NoVal}` buf[p] lies in:
-- [op |-> "Rd", adr], [op |-> "Wr", adr, val], a Val, or NoVal.
enum bufKindT = {BkRd, BkWr, BkVal, BkNoVal}

-- CONSTANTS Send(_, _, _, _), Reply(_, _, _, _), split by the shape of the
-- second argument. `replyJunk` is Reply on a value outside
-- MReq \cup Val \cup {NoVal}.
immutable relation sendRd : proc → adr → memIntT → memIntT → Bool
immutable relation sendWr : proc → adr → val → memIntT → memIntT → Bool
immutable relation replyRd : proc → adr → memIntT → memIntT → Bool
immutable relation replyWr : proc → adr → val → memIntT → memIntT → Bool
immutable relation replyVal : proc → val → memIntT → memIntT → Bool
immutable relation replyNoVal : proc → memIntT → memIntT → Bool
immutable relation replyJunk : proc → memIntT → memIntT → Bool
-- CONSTANT InitMemInt
immutable relation initMemInt : memIntT → Bool
-- Canonical contents of fields absent from a tagged TLA+ buffer value.
immutable individual unusedAdr : adr
immutable individual unusedVal : val

individual memInt : memIntT
-- mem : [Adr -> ...]; `memJunk a` means mem[a] \notin Val.
function mem : adr → val
relation memJunk : adr → Bool
function ctl : proc → ctlT
-- buf[p]: tag + fields; `bufJunk p` means buf[p] \notin MReq \cup Val \cup {NoVal}
-- (the other fields are then meaningless).
function bufKind : proc → bufKindT
function bufAdr : proc → adr
function bufVal : proc → val
relation bufJunk : proc → Bool

#gen_state

-- IInit == mem \in [Adr->Val] /\ ctl = [p |-> "rdy"] /\ buf = [p |-> NoVal]
--          /\ memInt \in InitMemInt
after_init {
  mem A := *
  memJunk A := false
  ctl P := rdy
  bufKind P := BkNoVal
  bufAdr P := unusedAdr
  bufVal P := unusedVal
  bufJunk P := false
  memInt := *
  assume initMemInt memInt
}

-- Req(p) == ctl[p] = "rdy" /\ \E req \in MReq : Send(p, req, memInt, memInt')
--   /\ buf' = [buf EXCEPT ![p] = req] /\ ctl' = [ctl EXCEPT ![p] = "busy"]
-- split on the two halves of MReq.
action ReqRd (p : proc) (a : adr) (m : memIntT) {
  require ctl p = rdy
  require sendRd p a memInt m
  memInt := m
  bufKind p := BkRd
  bufAdr p := a
  bufVal p := unusedVal
  bufJunk p := false
  ctl p := busy
}

action ReqWr (p : proc) (a : adr) (v : val) (m : memIntT) {
  require ctl p = rdy
  require sendWr p a v memInt m
  memInt := m
  bufKind p := BkWr
  bufAdr p := a
  bufVal p := v
  bufJunk p := false
  ctl p := busy
}

-- Do(p) when buf[p] \in MReq, split on buf[p].op = "Wr".
action DoWr (p : proc) {
  require ctl p = busy
  require ¬ bufJunk p ∧ bufKind p = BkWr
  mem (bufAdr p) := bufVal p
  memJunk (bufAdr p) := false
  bufKind p := BkNoVal
  bufAdr p := unusedAdr
  bufVal p := unusedVal
  ctl p := done
}

action DoRd (p : proc) {
  require ctl p = busy
  require ¬ bufJunk p ∧ bufKind p = BkRd
  bufKind p := BkVal
  bufVal p := mem (bufAdr p)
  bufJunk p := memJunk (bufAdr p)
  bufAdr p := unusedAdr
  ctl p := done
}

-- Do(p) when buf[p] is not a record of MReq: buf[p].op, .adr and .val are
-- unspecified TLA+ values, modelled as nondeterministic choices.
-- If buf[p].op = "Wr": mem' = [mem EXCEPT ![x] = y] for unspecified x, y
-- (`hit` says whether x \in Adr; y may lie outside Val), buf'[p] = NoVal.
action DoUnspecWr (p : proc) (hit : Bool) (a : adr) (y : val) (yJunk : Bool) {
  require ctl p = busy
  require bufJunk p ∨ bufKind p = BkVal ∨ bufKind p = BkNoVal
  if hit then
    mem a := y
    memJunk a := yJunk
  bufKind p := BkNoVal
  bufAdr p := unusedAdr
  bufVal p := unusedVal
  bufJunk p := false
  ctl p := done
}

-- If buf[p].op /= "Wr": mem unchanged, buf'[p] = mem[x] for an unspecified
-- x (an arbitrary value when x \notin Adr), so buf'[p] is arbitrary.
action DoUnspecRd (p : proc) (k : bufKindT) (a : adr) (y : val) (j : Bool) {
  require ctl p = busy
  require bufJunk p ∨ bufKind p = BkVal ∨ bufKind p = BkNoVal
  bufKind p := k
  bufAdr p := if ¬ j ∧ (k = BkRd ∨ k = BkWr) then a else unusedAdr
  bufVal p := if ¬ j ∧ (k = BkWr ∨ k = BkVal) then y else unusedVal
  bufJunk p := j
  ctl p := done
}

-- Rsp(p) == ctl[p] = "done" /\ Reply(p, buf[p], memInt, memInt')
--   /\ ctl' = [ctl EXCEPT ![p] = "rdy"] /\ UNCHANGED <<mem, buf>>
action Rsp (p : proc) (m : memIntT) {
  require ctl p = done
  require (bufJunk p ∧ replyJunk p memInt m) ∨
    (¬ bufJunk p ∧
      ((bufKind p = BkRd ∧ replyRd p (bufAdr p) memInt m) ∨
       (bufKind p = BkWr ∧ replyWr p (bufAdr p) (bufVal p) memInt m) ∨
       (bufKind p = BkVal ∧ replyVal p (bufVal p) memInt m) ∨
       (bufKind p = BkNoVal ∧ replyNoVal p memInt m)))
  memInt := m
  ctl p := rdy
}

-- TypeInvariant == mem \in [Adr->Val] /\ ctl \in [Proc -> {"rdy","busy","done"}]
--                  /\ buf \in [Proc -> MReq \cup Val \cup {NoVal}]
-- The function shapes, `ctl`'s range and `bufKind`'s cases are sort facts;
-- what remains is that no cell of `mem` and no `buf[p]` is out of type.
safety [TypeInvariant]
  (∀ a, ¬ memJunk a) ∧ (∀ p, ¬ bufJunk p)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsInternalMemoryConcrete
