import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `dbft.tla` (NeoSPCC, nspcc-dev/dbft `3baff19bed01379919535c7f1193c2e1c0e11217`,
`formal-models/dbft/`): the basic dBFT 2.0 model of a single block's acceptance, with nodes that may
become faulty (`RMFault`, the `RMFaulty*` actions) or die (`RMDead`). The properties are the source's
invariants `InvTwoBlocksAccepted` and `InvFaultNodesCount`; `TerminationRequirement` (liveness) is not
part of this package. The source is in `reference/`; the mapping and the encoding decisions are in
PORTING_NOTES.md.

* Nodes are the sort `node`, which is the set `RM` (`[RM_all]`); `idx : node → Int` is the node's
  index (the source's nodes are the integers `0..N-1`, and the primary of view `v` is `v % N`).
  Sets of nodes are the sort `nodeSet` (`TLA.FinSet`), and `Cardinality` is `FinSet.card`.
  `RMFault` and `RMDead` are constant `nodeSet`s.
* `N`, `F` and `M` are the constants `nN`, `fF` and `mM`, with their definitions as assumptions.
* `rmState[r]` is its two fields: `rmState[r].type` is `rmType r` and `rmState[r].view` is `rmView r`.
* Views are `0..MaxView`, the range of the injective `viewOf` on the sort `vw`: the source's
  `MaxViewConstraint` (the launch model's state constraint). A view change that would leave the
  range is disabled.
* `msgs` is the relation `msgs t r v`, keyed by the complete message `[type |-> t, rm |-> r,
  view |-> v]`.
* `Cardinality` of a set defined by the state is compared through its subsets: `Cardinality(S) >= k`
  is "some `nodeSet` whose members are all in `S` has at least `k` members", and
  `Cardinality(S) < k` its negation. -/
veil module DbftConcrete

type node
type nodeSet
type vw
instantiate ns : TLA.FinSet node nodeSet
open TLA

-- RMStates.type == {"initialized", "prepareSent", "commitSent", "cv", "blockAccepted", "bad", "dead"}
enum rmKind = { initialized, prepareSent, commitSent, cv, blockAccepted, bad, dead }
-- Messages.type == {"PrepareRequest", "PrepareResponse", "Commit", "ChangeView"}
enum msgKind = { PrepareRequest, PrepareResponse, Commit, ChangeView }

-- CONSTANTS RM, RMFault, RMDead, MaxView
immutable individual RM : nodeSet
immutable individual RMFault : nodeSet
immutable individual RMDead : nodeSet
immutable individual MaxView : Int
-- N == Cardinality(RM), F == (N - 1) \div 3, M == N - F
immutable individual nN : Int
immutable individual fF : Int
immutable individual mM : Int
-- The node's index: RM \subseteq Nat.
immutable function idx : node → Int
-- Views = 0..MaxView, through the index sort.
immutable function viewOf : vw → Int
-- `\cup` on sets of nodes: `TLA.FinSet` has no union operation.
immutable function setUnion : nodeSet → nodeSet → nodeSet

-- VARIABLE rmState \in [RM -> RMStates]: rmState[r] = [type |-> rmType r, view |-> viewOf (rmView r)].
function rmType : node → rmKind
function rmView : node → vw
-- VARIABLE msgs \subseteq Messages: [type |-> t, rm |-> r, view |-> viewOf v] \in msgs is `msgs t r v`.
relation msgs : msgKind → node → vw → Bool

#gen_state

prove_on_instantiation { nodeSet := Finset node }

-- N == Cardinality(RM); F == (N - 1) \div 3 (the floor quotient, as N - 1 >= 0); M == N - F.
assumption [N_def] nN = FinSet.card RM
assumption [F_def] 3 * fF ≤ nN - 1 ∧ nN - 1 < 3 * fF + 3
assumption [M_def] mM = nN - fF
-- ASSUME
--   /\ RM \subseteq Nat
assumption [RM_Nat] ∀ r : node, 0 ≤ idx r
--   /\ N >= 4
assumption [N_ge_4] nN ≥ 4
--   /\ 0 \in RM
assumption [zero_in_RM] ∃ r : node, idx r = 0
--   /\ RMFault \subseteq RM, RMDead \subseteq RM: `RMFault` and `RMDead` are `nodeSet`s.
--   /\ Cardinality(RMFault) <= F
assumption [RMFault_card] FinSet.card RMFault ≤ fF
--   /\ Cardinality(RMDead) <= F
assumption [RMDead_card] FinSet.card RMDead ≤ fF
--   /\ Cardinality(RMFault \cup RMDead) <= F
assumption [RMFault_RMDead_card] FinSet.card (setUnion RMFault RMDead) ≤ fF
--   /\ MaxView \in Nat
assumption [MaxView_Nat] 0 ≤ MaxView
--   /\ MaxView <= 2 is not ported: the source's comment and README say it only keeps TLC's
--   state space small. Without it `MaxView` is arbitrary, so a proof covers every view bound and
--   hence the unbounded `Spec` (see PORTING_NOTES, "The view bound").

-- The encoding: `node` is RM, whose members are the indexes 0..N-1 ("RM is the set of consensus node
-- indexes starting from 0", and the nodes that `GetPrimary` can return); `vw` indexes 0..MaxView one
-- to one.
assumption [RM_all] ∀ r : node, FinSet.mem r RM
assumption [idx_range] ∀ r : node, idx r < nN
assumption [idx_injective] ∀ r q : node, idx r = idx q → r = q
assumption [viewOf_range] ∀ v : vw, 0 ≤ viewOf v ∧ viewOf v ≤ MaxView
assumption [viewOf_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxView → ∃ v : vw, viewOf v = x
assumption [viewOf_injective] ∀ v w : vw, viewOf v = viewOf w → v = w

-- TLA+ finite sets of nodes: extensionality, the members of `\cap` and `\cup`, and the cardinality
-- laws that `TLA.LawfulTSet` states for TLA+'s finite sets.
assumption [set_extensional] ∀ (a b : nodeSet), (∀ x : node, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_inter] ∀ (x : node) (a b : nodeSet),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_union] ∀ (x : node) (a b : nodeSet),
  FinSet.mem x (setUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : nodeSet, 0 ≤ FinSet.card s
assumption [set_card_subset] ∀ (a b : nodeSet),
  (∀ x : node, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b
assumption [set_card_union] ∀ (a b : nodeSet),
  FinSet.card (setUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b

-- Init ==
--   /\ rmState = [r \in RM |-> [type |-> "initialized", view |-> 0]]
--   /\ msgs = {}
after_init {
  let v0 : vw :| viewOf v0 = 0
  rmType R := initialized
  rmView R := v0
  msgs T R V := false
}

-- IsPrimary(r) == rmState[r].view % N = r
ghost relation IsPrimary (r : node) := viewOf (rmView r) % nN = idx r

-- GetPrimary(view) == CHOOSE r \in RM : view % N = r: the node whose index is `view % N`, unique by
-- [idx_injective].
-- PrepareRequestSentOrReceived(r) ==
--   [type |-> "PrepareRequest", rm |-> GetPrimary(rmState[r].view), view |-> rmState[r].view] \in msgs
ghost relation PrepareRequestSentOrReceived (r : node) :=
  ∃ p : node, idx p = viewOf (rmView r) % nN ∧ msgs PrepareRequest p (rmView r)

-- CountCommitted(r) ==
--   Cardinality({rm \in RM : Cardinality({msg \in msgs : msg.rm = rm /\ msg.type = "Commit"}) /= 0})
-- MoreThanFNodesCommitted(r) == CountCommitted(r) > F (neither depends on r)
ghost relation MoreThanFNodesCommitted (_r : node) :=
  ∃ Q : nodeSet, FinSet.card Q > fF ∧ ∀ n : node, FinSet.mem n Q → ∃ v : vw, msgs Commit n v

-- Next == \/ Terminating
--         \/ \E r \in RM: RMSendPrepareRequest(r) \/ ... \/ RMFaultySendPResp(r)
-- One action per disjunct, with the parameter r.

-- RMSendPrepareRequest(r) ==
--   /\ rmState[r].type = "initialized"
--   /\ IsPrimary(r)
--   /\ rmState' = [rmState EXCEPT ![r].type = "prepareSent"]
--   /\ msgs' = msgs \cup {[type |-> "PrepareRequest", rm |-> r, view |-> rmState[r].view]}
--   /\ UNCHANGED <<>>
action RMSendPrepareRequest (r : node) {
  require rmType r = initialized
  require IsPrimary r
  msgs PrepareRequest r (rmView r) := true
  rmType r := prepareSent
}

-- RMSendPrepareResponse(r) ==
--   /\ \/ rmState[r].type = "initialized"
--      \/ /\ rmState[r].type = "cv"
--         /\ MoreThanFNodesCommitted(r)
--   /\ \neg IsPrimary(r)
--   /\ PrepareRequestSentOrReceived(r)
--   /\ rmState' = [rmState EXCEPT ![r].type = "prepareSent"]
--   /\ msgs' = msgs \cup {[type |-> "PrepareResponse", rm |-> r, view |-> rmState[r].view]}
--   /\ UNCHANGED <<>>
action RMSendPrepareResponse (r : node) {
  require rmType r = initialized ∨ (rmType r = cv ∧ MoreThanFNodesCommitted r)
  require ¬ IsPrimary r
  require PrepareRequestSentOrReceived r
  msgs PrepareResponse r (rmView r) := true
  rmType r := prepareSent
}

-- RMSendCommit(r) ==
--   /\ \/ rmState[r].type = "prepareSent"
--      \/ /\ rmState[r].type = "cv"
--         /\ MoreThanFNodesCommitted(r)
--   /\ Cardinality({
--                    msg \in msgs : /\ (msg.type = "PrepareResponse" \/ msg.type = "PrepareRequest")
--                                   /\ msg.view = rmState[r].view
--                  }) >= M
--   /\ PrepareRequestSentOrReceived(r)
--   /\ rmState' = [rmState EXCEPT ![r].type = "commitSent"]
--   /\ msgs' = msgs \cup {[type |-> "Commit", rm |-> r, view |-> rmState[r].view]}
--   /\ UNCHANGED <<>>
-- The set of messages is the disjoint union of the PrepareResponse and the PrepareRequest messages of
-- the view, each set in one-to-one correspondence with its senders: its cardinality is at least M iff
-- a set A of PrepareResponse senders and a set B of PrepareRequest senders have
-- Cardinality(A) + Cardinality(B) >= M.
action RMSendCommit (r : node) {
  require rmType r = prepareSent ∨ (rmType r = cv ∧ MoreThanFNodesCommitted r)
  require ∃ (A B : nodeSet), FinSet.card A + FinSet.card B ≥ mM ∧
    (∀ n : node, FinSet.mem n A → msgs PrepareResponse n (rmView r)) ∧
    (∀ n : node, FinSet.mem n B → msgs PrepareRequest n (rmView r))
  require PrepareRequestSentOrReceived r
  msgs Commit r (rmView r) := true
  rmType r := commitSent
}

-- RMAcceptBlock(r) ==
--   /\ rmState[r].type /= "bad"
--   /\ rmState[r].type /= "dead"
--   /\ PrepareRequestSentOrReceived(r)
--   /\ Cardinality({msg \in msgs : msg.type = "Commit" /\ msg.view = rmState[r].view}) >= M
--   /\ rmState' = [rmState EXCEPT ![r].type = "blockAccepted"]
--   /\ UNCHANGED <<msgs>>
-- The Commit messages of one view correspond one to one with their senders.
action RMAcceptBlock (r : node) {
  require rmType r ≠ bad
  require rmType r ≠ dead
  require PrepareRequestSentOrReceived r
  require ∃ Q : nodeSet, FinSet.card Q ≥ mM ∧ ∀ n : node, FinSet.mem n Q → msgs Commit n (rmView r)
  rmType r := blockAccepted
}

-- RMSendChangeView(r) ==
--   /\ \/ (rmState[r].type = "initialized" /\ \neg IsPrimary(r))
--      \/ rmState[r].type = "prepareSent"
--   /\ LET cv == [type |-> "ChangeView", rm |-> r, view |-> rmState[r].view]
--      IN /\ cv \notin msgs
--         /\ rmState' = [rmState EXCEPT ![r].type = "cv"]
--         /\ msgs' = msgs \cup {[type |-> "ChangeView", rm |-> r, view |-> rmState[r].view]}
action RMSendChangeView (r : node) {
  require (rmType r = initialized ∧ ¬ IsPrimary r) ∨ rmType r = prepareSent
  require ¬ msgs ChangeView r (rmView r)
  msgs ChangeView r (rmView r) := true
  rmType r := cv
}

-- RMReceiveChangeView(r) ==
--   /\ rmState[r].type /= "bad"
--   /\ rmState[r].type /= "dead"
--   /\ rmState[r].type /= "blockAccepted"
--   /\ rmState[r].type /= "commitSent"
--   /\ Cardinality({
--                   rm \in RM : Cardinality({
--                                             msg \in msgs : /\ msg.type = "ChangeView"
--                                                            /\ msg.rm = rm
--                                                            /\ GetNewView(msg.view) >= GetNewView(rmState[r].view)
--                                          }) /= 0
--                  }) >= M
--   /\ rmState' = [rmState EXCEPT ![r].type = "initialized", ![r].view = GetNewView(rmState[r].view)]
--   /\ UNCHANGED <<msgs>>
-- GetNewView(oldView) == oldView + 1. The new view must be at most MaxView (MaxViewConstraint).
action RMReceiveChangeView (r : node) {
  require rmType r ≠ bad
  require rmType r ≠ dead
  require rmType r ≠ blockAccepted
  require rmType r ≠ commitSent
  require ∃ Q : nodeSet, FinSet.card Q ≥ mM ∧ ∀ n : node, FinSet.mem n Q →
    ∃ v : vw, msgs ChangeView n v ∧ viewOf v + 1 ≥ viewOf (rmView r) + 1
  require viewOf (rmView r) + 1 ≤ MaxView
  let nv : vw :| viewOf nv = viewOf (rmView r) + 1
  rmType r := initialized
  rmView r := nv
}

-- RMBeBad(r) ==
--   /\ r \in RMFault
--   /\ Cardinality({rm \in RM : rmState[rm].type = "bad"}) < F
--   /\ rmState' = [rmState EXCEPT ![r].type = "bad"]
--   /\ UNCHANGED <<msgs>>
action RMBeBad (r : node) {
  require FinSet.mem r RMFault
  require ¬ ∃ Q : nodeSet, FinSet.card Q ≥ fF ∧ ∀ n : node, FinSet.mem n Q → rmType n = bad
  rmType r := bad
}

-- RMFaultySendCV(r) ==
--   /\ rmState[r].type = "bad"
--   /\ LET cv == [type |-> "ChangeView", rm |-> r, view |-> rmState[r].view]
--      IN /\ cv \notin msgs
--         /\ msgs' = msgs \cup {cv}
--         /\ UNCHANGED <<rmState>>
action RMFaultySendCV (r : node) {
  require rmType r = bad
  require ¬ msgs ChangeView r (rmView r)
  msgs ChangeView r (rmView r) := true
}

-- RMFaultyDoCV(r) ==
--   /\ rmState[r].type = "bad"
--   /\ rmState' = [rmState EXCEPT ![r].view = GetNewView(rmState[r].view)]
--   /\ UNCHANGED <<msgs>>
-- The new view must be at most MaxView (MaxViewConstraint).
action RMFaultyDoCV (r : node) {
  require rmType r = bad
  require viewOf (rmView r) + 1 ≤ MaxView
  let nv : vw :| viewOf nv = viewOf (rmView r) + 1
  rmView r := nv
}

-- RMFaultySendPReq(r) ==
--   /\ rmState[r].type = "bad"
--   /\ IsPrimary(r)
--   /\ LET pReq == [type |-> "PrepareRequest", rm |-> r, view |-> rmState[r].view]
--      IN /\ pReq \notin msgs
--         /\ msgs' = msgs \cup {pReq}
--         /\ UNCHANGED <<rmState>>
action RMFaultySendPReq (r : node) {
  require rmType r = bad
  require IsPrimary r
  require ¬ msgs PrepareRequest r (rmView r)
  msgs PrepareRequest r (rmView r) := true
}

-- RMFaultySendPResp(r) ==
--   /\ rmState[r].type = "bad"
--   /\ \neg IsPrimary(r)
--   /\ LET pResp == [type |-> "PrepareResponse", rm |-> r, view |-> rmState[r].view]
--      IN /\ pResp \notin msgs
--         /\ msgs' = msgs \cup {pResp}
--         /\ UNCHANGED <<rmState>>
action RMFaultySendPResp (r : node) {
  require rmType r = bad
  require ¬ IsPrimary r
  require ¬ msgs PrepareResponse r (rmView r)
  msgs PrepareResponse r (rmView r) := true
}

-- RMFaultySendCommit(r) ==
--   /\ rmState[r].type = "bad"
--   /\ LET commit == [type |-> "Commit", rm |-> r, view |-> rmState[r].view]
--      IN /\ commit \notin msgs
--         /\ msgs' = msgs \cup {commit}
--         /\ UNCHANGED <<rmState>>
action RMFaultySendCommit (r : node) {
  require rmType r = bad
  require ¬ msgs Commit r (rmView r)
  msgs Commit r (rmView r) := true
}

-- RMDie(r) ==
--   /\ r \in RMDead
--   /\ Cardinality({rm \in RM : rmState[rm].type = "dead"}) < F
--   /\ rmState' = [rmState EXCEPT ![r].type = "dead"]
--   /\ UNCHANGED <<msgs>>
action RMDie (r : node) {
  require FinSet.mem r RMDead
  require ¬ ∃ Q : nodeSet, FinSet.card Q ≥ fF ∧ ∀ n : node, FinSet.mem n Q → rmType n = dead
  rmType r := dead
}

-- Terminating ==
--   /\ Cardinality({rm \in RM : rmState[rm].type = "blockAccepted"}) >= M
--   /\ UNCHANGED <<msgs, rmState>>
-- A stuttering step, kept as the source's disjunct of Next: it changes nothing.
action Terminating {
  require ∃ Q : nodeSet, FinSet.card Q ≥ mM ∧ ∀ n : node, FinSet.mem n Q → rmType n = blockAccepted
}

-- InvTwoBlocksAccepted == \A r1 \in RM:
--                   \A r2 \in RM \ {r1}:
--                   \/ rmState[r1].type /= "blockAccepted"
--                   \/ rmState[r2].type /= "blockAccepted"
--                   \/ rmState[r1].view = rmState[r2].view
safety [InvTwoBlocksAccepted] ∀ (r1 r2 : node), r1 ≠ r2 →
  rmType r1 ≠ blockAccepted ∨ rmType r2 ≠ blockAccepted ∨ rmView r1 = rmView r2

-- InvFaultNodesCount == Cardinality({
--                                     r \in RM : rmState[r].type = "bad" \/ rmState[r].type = "dead"
--                                  }) <= F
-- Every set of nodes in state "bad" or "dead" has at most F members.
safety [InvFaultNodesCount] ∀ Q : nodeSet,
  (∀ n : node, FinSet.mem n Q → rmType n = bad ∨ rmType n = dead) → FinSet.card Q ≤ fF

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DbftConcrete
