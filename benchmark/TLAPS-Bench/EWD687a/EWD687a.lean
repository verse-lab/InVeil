import VeilRefinement.Frontend

/-! Source EWD687a_proof.tla,
EWD687a_proof/EWD687a.tla and EWD687a_proofDefs.tla.
Counters use Int without saturating subtraction; only DT1Inv is supplied as a safety target.
upEdge is an optional pair, so clearing an edge leaves no hidden stale endpoint. -/
veil module EWD687a

type proc

-- CONSTANTS Procs, Leader, Edges
immutable individual leader : proc
-- <<a, b>> \in Edges
immutable relation edge : proc → proc → Bool

relation active : proc → Bool
function msgs : proc → proc → Int
function acks : proc → proc → Int
function sentUnacked : proc → proc → Int
function rcvdUnacked : proc → proc → Int
-- Exact partial-function domain is Procs \ {Leader}; the value at Leader
-- is a fixed unspecified read, never a fresh action choice.
function upEdge : proc → Option (proc × proc)
immutable individual outsideUp : Option (proc × proc)

#gen_state

-- ASSUME EdgeFacts: every edge is in Procs \X Procs (by sort) with
-- e[1] # e[2]; Leader \in Procs (by sort); InEdges(Leader) = {}.
assumption [edge_irreflexive] ∀ a b, edge a b → a ≠ b
assumption [leader_no_in_edges] ∀ a, ¬ edge a leader

-- neutral(p) == ~ active[p] /\ \A e \in InEdges(p) : rcvdUnacked[e] = 0
--                           /\ \A e \in OutEdges(p) : sentUnacked[e] = 0
ghost relation neutral (p : proc) :=
  ¬ active p ∧ (∀ a, edge a p → rcvdUnacked a p = (0 : Int)) ∧
    (∀ b, edge p b → sentUnacked p b = (0 : Int))

after_init {
  active P := P = leader
  msgs A B := (0 : Int)
  acks A B := (0 : Int)
  sentUnacked A B := (0 : Int)
  rcvdUnacked A B := (0 : Int)
  upEdge P := if P = leader then outsideUp else none
}

-- SendMsg(p) with `\E e \in OutEdges(p)`, e = <<p, q>>.
action SendMsg (p : proc) (q : proc) {
  require active p
  require edge p q
  sentUnacked p q := sentUnacked p q + (1 : Int)
  msgs p q := msgs p q + (1 : Int)
}

-- RcvAck(p) with `\E e \in OutEdges(p)`, e = <<p, q>>.
action RcvAck (p : proc) (q : proc) {
  require edge p q
  require acks p q > (0 : Int)
  acks p q := acks p q - (1 : Int)
  sentUnacked p q := sentUnacked p q - (1 : Int)
}

-- SendAck(p) with `\E e \in InEdges(p)`, e = <<s, p>>. `e = upEdge[p]` is
-- false when `upEdge[p] = NotAnEdge`. The `UP` conjunct tests `neutral(p)`
-- in the post-state, so it follows the counter updates.
action SendAck (p : proc) (s : proc) {
  require edge s p
  require rcvdUnacked s p > (0 : Int)
  require (upEdge p = some (s, p)) →
    (rcvdUnacked s p > (1 : Int) ∨
     (¬ active p ∧
      (∀ d, edge d p ∧ d ≠ s → rcvdUnacked d p = (0 : Int)) ∧
      (∀ d, edge p d → sentUnacked p d = (0 : Int))))
  rcvdUnacked s p := rcvdUnacked s p - (1 : Int)
  acks s p := acks s p + (1 : Int)
  if neutral p then
    upEdge p := if p = leader then upEdge p else none
}

-- RcvMsg(p) with `\E e \in InEdges(p)`, e = <<s, p>>. `neutral(p)` is
-- tested in the pre-state, so the `upEdge` update comes first (it reads
-- none of the variables written after it).
action RcvMsg (p : proc) (s : proc) {
  require edge s p
  require msgs s p > (0 : Int)
  if neutral p then
    upEdge p := if p = leader then upEdge p else some (s, p)
  msgs s p := msgs s p - (1 : Int)
  rcvdUnacked s p := rcvdUnacked s p + (1 : Int)
  active p := true
}

action Idle (p : proc) {
  require active p
  active p := false
}

-- DT1Inv is the source main safety property for termination detection.
safety [DT1Inv]
  neutral leader → ∀ p, p ≠ leader → neutral p

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end EWD687a
