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

/-! Source EWD687a_proof.tla,
EWD687a_proof/EWD687a.tla and EWD687a_proofDefs.tla.
Counters use Int without saturating subtraction; only DT1Inv is supplied as a safety target.
upEdge is an optional pair, so clearing an edge leaves no hidden stale endpoint. -/

veil module EWD687a

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for version 0 (EWD687a, Dijkstra-Scholten termination detection).

-- Counters: per pair, every sent-but-unacked message is in flight, received-unacked, or acked in flight.
invariant [counters] ∀ A B, sentUnacked A B = rcvdUnacked A B + acks A B + msgs A B
invariant [msgs_nonneg] ∀ A B, (0 : Int) ≤ msgs A B
invariant [acks_nonneg] ∀ A B, (0 : Int) ≤ acks A B
invariant [rcvd_nonneg] ∀ A B, (0 : Int) ≤ rcvdUnacked A B
-- Pairs that are not edges never carry anything.
invariant [nonedge_sent_zero] ∀ A B, ¬ edge A B → sentUnacked A B = (0 : Int)

-- upEdge of a non-leader points along an in-edge with a received-unacked message.
invariant [upEdge_target] ∀ P A B, P ≠ leader → upEdge P = some (A, B) → B = P
invariant [upEdge_edge] ∀ P A, P ≠ leader → upEdge P = some (A, P) → edge A P
invariant [upEdge_rcvd] ∀ P A, P ≠ leader → upEdge P = some (A, P) → (0 : Int) < rcvdUnacked A P
-- A non-leader has an upEdge exactly when it is not neutral.
invariant [nonneutral_upEdge] ∀ P, P ≠ leader → ¬ neutral P → ∃ A, upEdge P = some (A, P)
invariant [neutral_upEdge] ∀ P, P ≠ leader → neutral P → upEdge P = none
-- The leader's upEdge never changes.
invariant [leader_upEdge] upEdge leader = outsideUp

-- Acyclicity of the upEdge forest (not first-order over v0's fields): some rank decreases along upEdge.
invariant [upEdge_ranked] ∃ rank : proc → Nat, ∀ P A, P ≠ leader → upEdge P = some (A, P) → rank A < rank P

-- DT1Inv follows in one state by induction on the rank (the parent of a non-neutral non-leader is non-neutral).
derive [DT1Inv] from [upEdge_ranked, nonneutral_upEdge, upEdge_target, upEdge_edge, upEdge_rcvd, counters, acks_nonneg, msgs_nonneg]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem DT1Inv_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited ρ_sub th) →
        (@upEdge_ranked ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@nonneutral_upEdge ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@upEdge_target ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@upEdge_edge ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@upEdge_rcvd ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@counters ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@acks_nonneg ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@msgs_nonneg ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@DT1Inv ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hl h1 h2
  obtain ⟨rank, hr⟩ := h_upEdge_ranked
  have key : ∀ n, ∀ p, rank p = n → p ≠ th.leader →
      (st.active p = false ∧ (∀ a, th.edge a p = true → st.rcvdUnacked a p = 0) ∧
        ∀ b, th.edge p b = true → st.sentUnacked p b = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hpl
      by_contra hn
      obtain ⟨A, hA⟩ := h_nonneutral_upEdge p hpl (fun a b => by
        by_contra hx
        apply hn
        refine ⟨a, b, fun x hx' => ?_⟩
        by_contra h0
        exact hx ⟨x, hx', h0⟩)
      have he := h_upEdge_edge p A hpl hA
      have hrc := h_upEdge_rcvd p A hpl hA
      have hc := h_counters A p
      have h3 := h_acks_nonneg A p
      have h4 := h_msgs_nonneg A p
      have hpos : 0 < st.sentUnacked A p := by omega
      have hrk := hr p A hpl hA
      by_cases hAl : A = th.leader
      · subst hAl
        have := h2 p he
        omega
      · have := ih (rank A) (by omega) A rfl hAl
        have := this.2.2 p he
        omega
  intro p hpl
  exact key _ p rfl hpl

prove_veil_invariant_goals initializer [upEdge_target, upEdge_edge, upEdge_rcvd, nonneutral_upEdge, upEdge_ranked] using wp by
  unveil_named
  case upEdge_target =>
    intros; simp_all
  case upEdge_edge =>
    intros; simp_all
  case upEdge_rcvd =>
    intros; simp_all
  case nonneutral_upEdge =>
    intros; simp_all
  case upEdge_ranked =>
    first | (refine ⟨fun _ => 0, ?_⟩; intros; simp_all) | (intros; refine ⟨fun _ => 0, ?_⟩; intros; simp_all)

@[veil]
theorem RcvMsg_upEdge_ranked (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc) ρ]
    [SendAck_dec_1 : veil_delta% @EWD687a.SendAck._veil_dec_type_1 proc χ χ_rep] :
    ∀ (p : proc) (s : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RcvMsg.ext ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub SendAck_dec_1 p s)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@upEdge_ranked ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [upEdge_ranked, upEdge_rcvd, upEdge_edge, counters, acks_nonneg, msgs_nonneg] (assumptions := [edge_irreflexive])
  intro he hm
  split
  · rename_i hn
    obtain ⟨rank, hr⟩ := h_upEdge_ranked
    have hsp : s ≠ p := fun h => h_edge_irreflexive s p he h
    refine ⟨Function.update rank p (rank s + 1), fun P A hP hu => ?_⟩
    by_cases hpP : p = P
    · subst hpP
      simp [hP] at hu
      obtain ⟨rfl, -⟩ := hu
      rw [Function.update_of_ne hsp, Function.update_self]
      omega
    · simp [hpP] at hu
      have hAp : A ≠ p := by
        rintro rfl
        have h0 := h_upEdge_rcvd P A hP hu
        have h1 := hn.2.2 P (h_upEdge_edge P A hP hu)
        have h2 := h_counters A P
        have h3 := h_acks_nonneg A P
        have h4 := h_msgs_nonneg A P
        omega
      rw [Function.update_of_ne hAp, Function.update_of_ne (Ne.symm hpP)]
      exact hr P A hP hu
  · exact h_upEdge_ranked

@[veil]
theorem SendAck_upEdge_ranked (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc) ρ]
    [SendAck_dec_0 : veil_delta% @EWD687a.SendAck._veil_dec_type_0 proc χ χ_rep]
    [SendAck_dec_1 : veil_delta% @EWD687a.SendAck._veil_dec_type_1 proc χ χ_rep] :
    ∀ (p : proc) (s : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SendAck.ext ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub SendAck_dec_0 SendAck_dec_1 p
          s)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@upEdge_ranked ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [upEdge_ranked]
  intro he hr hh
  split
  · obtain ⟨rank, hrk⟩ := h_upEdge_ranked
    refine ⟨rank, fun P A hP hu => ?_⟩
    apply hrk P A hP
    by_cases hpP : p = P
    · subst hpP
      simp [hP] at hu
    · simpa [hpP] using hu
  · exact h_upEdge_ranked
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/dijkstra-scholten-ewd687a-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end EWD687a
