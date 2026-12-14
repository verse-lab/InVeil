import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet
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

/-! Translation of `boscoModel.tla` and
    `boscoDefs.tla` (`TypeOK`, `Lemma3_0`, `Lemma3_1`, `Lemma4_0`,
    `Lemma4_1`).

    * `P == 1..N`, `Corr == 1..N-F`, `Faulty == N-F+1..N`. Process
      identities are only compared for equality, so processes are the
      uninterpreted sort `proc`; `allProcs` is the set of all of them
      (`Cardinality = N`), `corr` a subset with `N - F` elements and `faulty`
      its complement with `F` elements. Sets of processes are
      `TLA.FinSet proc pset` values and `Cardinality` is `FinSet.card` (an
      `Int`); the `set_*` assumptions are the laws of finite sets the model
      uses, and hand proofs see `pset` as `Finset proc`.
    * `M == {"ECHO0", "ECHO1"}`. A set of messages `S \subseteq P \X M` is
      the pair of sender sets `{p : <<p,"ECHO0">> \in S}` and
      `{p : <<p,"ECHO1">> \in S}`; this is a bijection. Hence `sent` is
      `sentE0`/`sentE1`, `rcvd[i]` is `rcvdE0 i`/`rcvdE1 i`,
      `rcvd0(self) = Cardinality(r0)`, `rcvd1(self) = Cardinality(r1)` and
      `rcvd01(self) = Cardinality(r0 \cup r1)` for the new sets `r0`, `r1`.
    * `N`, `T`, `F` are renamed `nN`, `tT`, `fF` (a capitalised single letter
      is an implicitly quantified variable in Veil). They are `Nat`;
      `\div` on naturals is Lean's `/`. A cardinality is compared with
      `(nN : Int) - tT` and `(nN : Int) - fF`, TLA+'s integer subtraction. -/
veil module Bosco

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type proc
type pset
instantiate pSet : TLA.FinSet proc pset
open TLA

enum pcT = {V0, V1, S0, S1, D0, D1, U0, U1}

-- CONSTANTS N, T, F
immutable individual nN : Nat
immutable individual tT : Nat
immutable individual fF : Nat
-- the defined constants moreNplus3Tdiv2, moreNminusTdiv2
immutable individual moreNplus3Tdiv2 : Nat
immutable individual moreNminusTdiv2 : Nat
-- P, Corr, Faulty
immutable individual allProcs : pset
immutable individual corr : pset
immutable individual faulty : pset

-- pc \in [Corr -> {...}] (values outside `corr` stay at the canonical V0)
function pc : proc → pcT
-- rcvd[i], split by message kind
function rcvdE0 : proc → pset
function rcvdE1 : proc → pset
-- sent, split by message kind
individual sentE0 : pset
individual sentE1 : pset

#gen_state

prove_on_instantiation { pset := Finset proc }

-- The laws of finite sets (`TLA.LawfulFinSet`) for the operations the model
-- uses: `{}`, `S \cup {x}`, `\cup`, `Cardinality` (with `\cap` in the law of
-- `Cardinality(S \cup T)`) and `\subseteq` (as pointwise membership).
assumption [set_mem_empty] ∀ x : proc, ¬ FinSet.mem x (FinSet.empty : pset)
assumption [set_mem_insert] ∀ (x y : proc) (s : pset),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [set_mem_inter] ∀ (x : proc) (a b : pset),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_mem_union] ∀ (x : proc) (a b : pset),
  FinSet.mem x (FinSet.union a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : pset, 0 ≤ FinSet.card s
assumption [set_card_empty] FinSet.card (FinSet.empty : pset) = 0
assumption [set_card_insert] ∀ (x : proc) (s : pset),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [set_card_union] ∀ a b : pset,
  FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_le_of_subset] ∀ a b : pset,
  (∀ x : proc, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

-- moreNplus3Tdiv2 == (N + 3 * T) \div 2 + 1, moreNminusTdiv2 == (N - T) \div 2 + 1
assumption [moreNplus3Tdiv2_def] moreNplus3Tdiv2 = (nN + 3 * tT) / 2 + 1
assumption [moreNminusTdiv2_def] moreNminusTdiv2 = (nN - tT) / 2 + 1
-- ASSUME ParamsInNat: sort facts. ASSUME ResilienceCondition:
assumption [ResilienceCondition] nN > 3 * tT ∧ tT ≥ fF
-- ASSUME MoreNplus3Tdiv2Def
assumption [MoreNplus3Tdiv2Def]
  2 * moreNplus3Tdiv2 = nN + 3 * tT + 1 ∨ 2 * moreNplus3Tdiv2 = nN + 3 * tT + 2
-- ASSUME MoreNminusTdiv2Def
assumption [MoreNminusTdiv2Def]
  2 * moreNminusTdiv2 = nN - tT + 1 ∨ 2 * moreNminusTdiv2 = nN - tT + 2
-- P == 1 .. N
assumption [P_all] ∀ p : proc, FinSet.mem p allProcs
assumption [P_card] FinSet.card allProcs = (nN : Int)
-- Corr == 1 .. N - F, Faulty == N - F + 1 .. N (= P \ Corr; its cardinality
-- `F` follows from the set laws, `P_all`, `P_card` and `Corr_card`)
assumption [Corr_card] FinSet.card corr = (nN : Int) - fF
assumption [Faulty_compl] ∀ p : proc, FinSet.mem p faulty ↔ ¬ FinSet.mem p corr

-- Init
after_init {
  let chooseV1 ← pick (proc → Bool)
  pc Q := if FinSet.mem Q corr ∧ chooseV1 Q then V1 else V0
  sentE0 := FinSet.empty
  sentE1 := FinSet.empty
  rcvdE0 Q := FinSet.empty
  rcvdE1 Q := FinSet.empty
}

-- `Step(self) == Receive(self) /\ (UponV0 \/ ... \/ (pc' = pc /\ sent' = sent))`
-- for `self \in Corr`: one action per disjunct. `Receive(self)` is the choice
-- of `r` (as `r0`, `r1`) with `r \subseteq sent \cup Faulty \X M` and
-- `rcvd[self] \subseteq r`, followed by `rcvd' = [rcvd EXCEPT ![self] = r]`;
-- `rcvd0`, `rcvd1`, `rcvd01` read `rcvd'`, i.e. the new sets.

procedure Receive (self : proc) {
  let r0 :| (∀ p, FinSet.mem p r0 → FinSet.mem p (FinSet.union sentE0 faulty)) ∧
    (∀ p, FinSet.mem p (rcvdE0 self) → FinSet.mem p r0)
  let r1 :| (∀ p, FinSet.mem p r1 → FinSet.mem p (FinSet.union sentE1 faulty)) ∧
    (∀ p, FinSet.mem p (rcvdE1 self) → FinSet.mem p r1)
  rcvdE0 self := r0
  rcvdE1 self := r1
}

-- UponV0(self)
action UponV0 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = V0
  sentE0 := FinSet.insert self sentE0
  pc self := S0
}

-- UponV1(self)
action UponV1 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = V1
  pc self := S1
  sentE1 := FinSet.insert self sentE1
}

-- UponOneStep0(self)
action UponOneStep0 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = S0 ∨ pc self = S1
  require FinSet.card (FinSet.union (rcvdE0 self) (rcvdE1 self)) ≥ (nN : Int) - tT
  require FinSet.card (rcvdE0 self) ≥ moreNplus3Tdiv2
  pc self := D0
}

-- UponOneStep1(self)
action UponOneStep1 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = S0 ∨ pc self = S1
  require FinSet.card (FinSet.union (rcvdE0 self) (rcvdE1 self)) ≥ (nN : Int) - tT
  require FinSet.card (rcvdE1 self) ≥ moreNplus3Tdiv2
  pc self := D1
}

-- UponUnderlying0(self)
action UponUnderlying0 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = S0 ∨ pc self = S1
  require FinSet.card (FinSet.union (rcvdE0 self) (rcvdE1 self)) ≥ (nN : Int) - tT
  require FinSet.card (rcvdE0 self) ≥ moreNminusTdiv2
  require FinSet.card (rcvdE1 self) < moreNminusTdiv2
  require FinSet.card (rcvdE0 self) < moreNplus3Tdiv2
  require FinSet.card (rcvdE1 self) < moreNplus3Tdiv2
  pc self := U0
}

-- UponUnderlying1(self)
action UponUnderlying1 (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = S0 ∨ pc self = S1
  require FinSet.card (FinSet.union (rcvdE0 self) (rcvdE1 self)) ≥ (nN : Int) - tT
  require FinSet.card (rcvdE1 self) ≥ moreNminusTdiv2
  require FinSet.card (rcvdE0 self) < moreNminusTdiv2
  require FinSet.card (rcvdE0 self) < moreNplus3Tdiv2
  require FinSet.card (rcvdE1 self) < moreNplus3Tdiv2
  pc self := U1
}

-- UponUnderlyingUndecided(self); its inner disjunction is decided by
-- `pc[self]`, which the first guard restricts to `S0`/`S1`.
action UponUnderlyingUndecided (self : proc) {
  require FinSet.mem self corr
  Receive self
  require pc self = S0 ∨ pc self = S1
  require FinSet.card (FinSet.union (rcvdE0 self) (rcvdE1 self)) ≥ (nN : Int) - tT
  require FinSet.card (rcvdE0 self) ≥ moreNminusTdiv2
  require FinSet.card (rcvdE1 self) ≥ moreNminusTdiv2
  require FinSet.card (rcvdE0 self) < moreNplus3Tdiv2
  require FinSet.card (rcvdE1 self) < moreNplus3Tdiv2
  if pc self = S0 then
    pc self := U0
  else
    pc self := U1
}

-- the last disjunct of Step(self): pc' = pc /\ sent' = sent
action ReceiveOnly (self : proc) {
  require FinSet.mem self corr
  Receive self
}

-- Membership in the encoded product is carried by the sender sort and the two
-- message-kind fields. The domains of pc and rcvd are projected to Corr.
safety [TypeOK]
    (∀ p, FinSet.mem p sentE0 ∨ FinSet.mem p sentE1 → FinSet.mem p allProcs) ∧
    (∀ self, FinSet.mem self corr →
      (pc self = V0 ∨ pc self = V1 ∨ pc self = S0 ∨ pc self = S1 ∨
       pc self = D0 ∨ pc self = D1 ∨ pc self = U0 ∨ pc self = U1) ∧
      ∀ p, FinSet.mem p (rcvdE0 self) ∨ FinSet.mem p (rcvdE1 self) →
        FinSet.mem p allProcs)

-- Lemma3_0
safety [Lemma3_0]
  (∃ s, FinSet.mem s corr ∧ pc s = D0) → (∀ s, FinSet.mem s corr → pc s ≠ D1)

-- Lemma3_1
safety [Lemma3_1]
  (∃ s, FinSet.mem s corr ∧ pc s = D1) → (∀ s, FinSet.mem s corr → pc s ≠ D0)

-- Lemma4_0
safety [Lemma4_0]
  (∃ s, FinSet.mem s corr ∧ pc s = D0) → (∀ s, FinSet.mem s corr → pc s ≠ U1)

-- Lemma4_1
safety [Lemma4_1]
  (∃ s, FinSet.mem s corr ∧ pc s = D1) → (∀ s, FinSet.mem s corr → pc s ≠ U0)

-- Bosco: baseline invariant (direct route, concrete model only).
--
-- Argument. A correct process echoes at most once, and only the value it
-- started with (V0 -> S0 sends ECHO0, V1 -> S1 sends ECHO1; pc never returns to
-- V0/V1), so no correct process is in both sentE0 and sentE1. Every received
-- echo comes from `sent` or from a faulty process. Hence for any p, q:
--   |rcvdE0 p| + |rcvdE1 q| = |rcvdE0 p ∪ rcvdE1 q| + |rcvdE0 p ∩ rcvdE1 q|
--                          <= N + |faulty| = N + F          (card_bound)
-- A decision (D0/D1) records > (N+3T)/2 echoes of its value and an underlying
-- choice (U0/U1) records > (N-T)/2 echoes of its value; rcvd only grows, so
-- these lower bounds persist. With 2*m3 >= N+3T+1, 2*mm >= N-T+1 and F <= T,
-- two such bounds of opposite values contradict card_bound (Lemma3_*, Lemma4_*).

-- Representation/argument: a correct process that has not echoed yet is in
-- V0/V1 and in neither sent set (needed by sent_disj at UponV0/UponV1).
invariant [V_not_sent0] ∀ P, FinSet.mem P corr → (pc P = V0 ∨ pc P = V1) → ¬ FinSet.mem P sentE0
invariant [V_not_sent1] ∀ P, FinSet.mem P corr → (pc P = V0 ∨ pc P = V1) → ¬ FinSet.mem P sentE1

-- Argument: a correct process echoes at most one value.
-- components: sent
invariant [sent_disj] ∀ P, FinSet.mem P corr → FinSet.mem P sentE0 → ¬ FinSet.mem P sentE1

-- Argument: received echoes were sent, or come from a faulty process.
-- components: rcvd
invariant [rcvd0_sub] ∀ Q P, FinSet.mem P (rcvdE0 Q) → FinSet.mem P sentE0 ∨ FinSet.mem P faulty
-- components: rcvd
invariant [rcvd1_sub] ∀ Q P, FinSet.mem P (rcvdE1 Q) → FinSet.mem P sentE1 ∨ FinSet.mem P faulty

-- Argument: a decision / underlying choice records its quorum (rcvd only grows).
-- components: quorum
invariant [D0_card] ∀ Q, FinSet.mem Q corr → pc Q = D0 → FinSet.card (rcvdE0 Q) ≥ (moreNplus3Tdiv2 : Int)
-- components: quorum
invariant [D1_card] ∀ Q, FinSet.mem Q corr → pc Q = D1 → FinSet.card (rcvdE1 Q) ≥ (moreNplus3Tdiv2 : Int)
-- components: quorum
invariant [U0_card] ∀ Q, FinSet.mem Q corr → pc Q = U0 → FinSet.card (rcvdE0 Q) ≥ (moreNminusTdiv2 : Int)
-- components: quorum
invariant [U1_card] ∀ Q, FinSet.mem Q corr → pc Q = U1 → FinSet.card (rcvdE1 Q) ≥ (moreNminusTdiv2 : Int)

-- Counting (single state): echoes of 0 seen by P and echoes of 1 seen by Q
-- overlap only in faulty processes.
-- components: quorum
invariant [card_bound] ∀ P Q, FinSet.card (rcvdE0 P) + FinSet.card (rcvdE1 Q) ≤ (nN : Int) + (fF : Int)

derive [card_bound] from [rcvd0_sub, rcvd1_sub, sent_disj]
derive [TypeOK] from []
derive [Lemma3_0] from [D0_card, D1_card, card_bound]
derive [Lemma3_1] from [D0_card, D1_card, card_bound]
derive [Lemma4_0] from [D0_card, U1_card, card_bound]
derive [Lemma4_1] from [D1_card, U0_card, card_bound]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem card_bound_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc (Finset proc) pcT __veil_f)
          (State.Label.toCodomain proc (Finset proc) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc (Finset proc) pcT __veil_f)
          (State.Label.toCodomain proc (Finset proc) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
            (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
            (@_root_.Bosco.proof_inst.pset_inhabited proc)
            (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@sent_disj ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
                (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
                (@_root_.Bosco.proof_inst.pset_inhabited proc)
                (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@card_bound ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
                (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
                (@_root_.Bosco.proof_inst.pset_inhabited proc)
                (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨-, hui, hmono, -, -, -, -, -, hall, hcard, hcorr, hfc⟩ := has
  have hI : (th.faulty ∩ th.corr).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    exact (hfc x).1 hx.1 hx.2
  have hU : (th.faulty ∪ th.corr).card = th.nN := by
    have : th.faulty ∪ th.corr = th.allProcs := by
      ext x; simp [hall x]; by_cases h : x ∈ th.corr
      · simp [h]
      · simp [h, (hfc x).2 h]
    rw [this, hcard]
  have hf := hui th.faulty th.corr
  have hAB := hui (st.rcvdE0 P) (st.rcvdE1 Q)
  have hAB1 : (st.rcvdE0 P ∪ st.rcvdE1 Q).card ≤ th.allProcs.card :=
    hmono _ _ (fun x _ => hall x)
  have hAB2 : (st.rcvdE0 P ∩ st.rcvdE1 Q).card ≤ th.faulty.card := by
    apply hmono
    intro x hx
    rw [Finset.mem_inter] at hx
    by_contra hnf
    have hc : x ∈ th.corr := by
      by_contra hc; exact hnf ((hfc x).2 hc)
    rcases h_rcvd0_sub P x hx.1 with h0 | h0
    · rcases h_rcvd1_sub Q x hx.2 with h1 | h1
      · exact h_sent_disj x hc h0 h1
      · exact hnf h1
    · exact hnf h0
  rw [hcard] at hAB1
  have : (th.faulty.card : ℤ) + th.nN - th.faulty.card = th.nN := by omega
  have hc2 : ((th.faulty ∪ th.corr).card : ℤ) = th.nN := by exact_mod_cast hU
  have hi2 : ((th.faulty ∩ th.corr).card : ℤ) = 0 := by exact_mod_cast hI
  omega
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/bosco-byzantine-consensus-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Bosco
