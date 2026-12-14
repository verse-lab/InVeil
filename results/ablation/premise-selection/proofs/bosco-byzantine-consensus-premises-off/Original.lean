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
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet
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

-- The build's draft invariant
-- ===== Representation: who sends echoes =====
-- Only correct processes run UponV0/UponV1 (guard `FinSet.mem self corr`).
invariant [sent0_corr] ∀ p : proc, FinSet.mem p sentE0 → FinSet.mem p corr
invariant [sent1_corr] ∀ p : proc, FinSet.mem p sentE1 → FinSet.mem p corr
-- A process that sent an echo has left V0/V1 for good (needed for disjointness:
-- UponV1 fires with pc = V1, so its sender is not yet in sentE0, and vice versa).
invariant [sent0_notV1] ∀ p : proc, FinSet.mem p sentE0 → pc p ≠ V1
invariant [sent1_notV0] ∀ p : proc, FinSet.mem p sentE1 → pc p ≠ V0
-- Argument: a correct process sends at most one kind of echo.
invariant [sent_disj] ∀ p : proc, FinSet.mem p sentE0 → ¬ FinSet.mem p sentE1

-- ===== Representation: received echoes come from senders or faulty processes =====
-- (the Receive pick condition, kept as sentE0/sentE1 only grow)
invariant [rcvd0_sub] ∀ (s p : proc), FinSet.mem p (rcvdE0 s) → FinSet.mem p (FinSet.union sentE0 faulty)
invariant [rcvd1_sub] ∀ (s p : proc), FinSet.mem p (rcvdE1 s) → FinSet.mem p (FinSet.union sentE1 faulty)

-- ===== Argument: a decision / underlying value certifies many received echoes =====
-- Set by the guard of the deciding action; kept by ReceiveOnly since rcvd only grows.
invariant [D0_rcvd] ∀ s : proc, FinSet.mem s corr → pc s = D0 → FinSet.card (rcvdE0 s) ≥ moreNplus3Tdiv2
invariant [D1_rcvd] ∀ s : proc, FinSet.mem s corr → pc s = D1 → FinSet.card (rcvdE1 s) ≥ moreNplus3Tdiv2
invariant [U0_rcvd] ∀ s : proc, FinSet.mem s corr → pc s = U0 → FinSet.card (rcvdE0 s) ≥ moreNminusTdiv2
invariant [U1_rcvd] ∀ s : proc, FinSet.mem s corr → pc s = U1 → FinSet.card (rcvdE1 s) ≥ moreNminusTdiv2

-- ===== Single-state consequences (derivations) =====
-- the decision bounds carried to the (monotone) sent sets
invariant [D0_sent] ∀ s : proc, FinSet.mem s corr → pc s = D0 →
  FinSet.card (FinSet.union sentE0 faulty) ≥ moreNplus3Tdiv2
invariant [D1_sent] ∀ s : proc, FinSet.mem s corr → pc s = D1 →
  FinSet.card (FinSet.union sentE1 faulty) ≥ moreNplus3Tdiv2
invariant [U0_sent] ∀ s : proc, FinSet.mem s corr → pc s = U0 →
  FinSet.card (FinSet.union sentE0 faulty) ≥ moreNminusTdiv2
invariant [U1_sent] ∀ s : proc, FinSet.mem s corr → pc s = U1 →
  FinSet.card (FinSet.union sentE1 faulty) ≥ moreNminusTdiv2
derive [D0_sent] from [D0_rcvd, rcvd0_sub]
derive [D1_sent] from [D1_rcvd, rcvd1_sub]
derive [U0_sent] from [U0_rcvd, rcvd0_sub]
derive [U1_sent] from [U1_rcvd, rcvd1_sub]

-- counting correct senders: |sentE0| + |sentE1| ≤ |corr| = N - F
invariant [sent_union_le] FinSet.card (FinSet.union sentE0 sentE1) ≤ FinSet.card corr
invariant [sent_inter_zero] FinSet.card (FinSet.inter sentE0 sentE1) = 0
invariant [card_sent] FinSet.card sentE0 + FinSet.card sentE1 ≤ (nN : Int) - fF
derive [sent_union_le] from [sent0_corr, sent1_corr]
derive [sent_inter_zero] from [sent_disj]
derive [card_sent] from [sent_union_le, sent_inter_zero]

invariant [faulty_corr_union] FinSet.card (FinSet.union faulty corr) = (nN : Int)
invariant [faulty_corr_inter] FinSet.card (FinSet.inter faulty corr) = 0
invariant [card_faulty] FinSet.card faulty = (fF : Int)
derive [faulty_corr_union] from []
derive [faulty_corr_inter] from []
derive [card_faulty] from [faulty_corr_union, faulty_corr_inter]

-- ===== The target's safety clauses =====
-- D0 and D1: 2·(M3 − F) ≤ N − F contradicts 2·M3 ≥ N + 3T + 1, T ≥ F.
-- D0 and U1: (M3 − F) + (Mm − F) ≤ N − F contradicts M3 + Mm ≥ N + T + 1, T ≥ F.
derive [Lemma3_0] from [D0_sent, D1_sent, card_sent, card_faulty]
derive [Lemma3_1] from [D0_sent, D1_sent, card_sent, card_faulty]
derive [Lemma4_0] from [D0_sent, U1_sent, card_sent, card_faulty]
derive [Lemma4_1] from [D1_sent, U0_sent, card_sent, card_faulty]
derive [TypeOK] from []
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem UponV0_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV0_U1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV1_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV0_U0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV0_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV1_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponOneStep0_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV1_U0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponV1_U1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponOneStep0_U1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponOneStep1_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponOneStep1_U0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying0_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying0_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying0_U1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying1_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying1_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlying1_U0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U0_rcvd]
  intros
  rename_i s hs hpc
  by_cases h : self = s
  · subst h
    simp only [if_true] at hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    simp_all
  · simp_all

@[veil]
theorem UponUnderlyingUndecided_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlyingUndecided.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intros
  have hd := pcT_Enum.distinct
  simp [distinctN, distinctPairs, andN] at hd
  by_cases hc : st.pc self = S0
  · rw [if_pos hc]
    intro s hs hpc
    by_cases h : self = s
    · subst h
      simp_all
    · simp_all
  · rw [if_neg hc]
    intro s hs hpc
    by_cases h : self = s
    · subst h
      simp_all
    · simp_all

@[veil]
theorem UponUnderlyingUndecided_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlyingUndecided.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intros
  have hd := pcT_Enum.distinct
  simp [distinctN, distinctPairs, andN] at hd
  by_cases hc : st.pc self = S0
  · rw [if_pos hc]
    intro s hs hpc
    by_cases h : self = s
    · subst h
      simp_all
    · simp_all
  · rw [if_neg hc]
    intro s hs hpc
    by_cases h : self = s
    · subst h
      simp_all
    · simp_all

@[veil]
theorem UponV1_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponUnderlyingUndecided_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlyingUndecided.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponUnderlying1_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponUnderlying0_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponOneStep0_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponV0_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponV1_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponOneStep1_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem ReceiveOnly_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponV0_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponV0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponOneStep0_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponUnderlying1_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponUnderlying0_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlying0.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem UponUnderlyingUndecided_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponUnderlyingUndecided.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem UponOneStep1_rcvd1_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UponOneStep1.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd1_sub]
  intros
  aesop

@[veil]
theorem ReceiveOnly_rcvd0_sub (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rcvd0_sub]
  intros
  aesop

@[veil]
theorem ReceiveOnly_D1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D1_rcvd]
  intro hcorr hr0a hr0b hr1a hr1b s hs hpc
  by_cases h : self = s
  · subst h
    rw [if_pos rfl]
    exact le_trans (h_D1_rcvd self hs hpc) (Finset.card_le_card (by intro p hp; exact hr1b p hp))
  · rw [if_neg h]
    exact h_D1_rcvd s hs hpc

@[veil]
theorem ReceiveOnly_D0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [D0_rcvd]
  intro hcorr hr0a hr0b hr1a hr1b s hs hpc
  by_cases h : self = s
  · subst h
    rw [if_pos rfl]
    exact le_trans (h_D0_rcvd self hs hpc) (Finset.card_le_card (by intro p hp; exact hr0b p hp))
  · rw [if_neg h]
    exact h_D0_rcvd s hs hpc

@[veil]
theorem ReceiveOnly_U0_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U0_rcvd]
  intro hcorr hr0a hr0b hr1a hr1b s hs hpc
  by_cases h : self = s
  · subst h
    rw [if_pos rfl]
    exact le_trans (h_U0_rcvd self hs hpc) (Finset.card_le_card (by intro p hp; exact hr0b p hp))
  · rw [if_neg h]
    exact h_U0_rcvd s hs hpc

@[veil]
theorem ReceiveOnly_U1_rcvd (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc (Finset proc) pcT) ρ]
    [Receive_dec_0 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_0 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep]
    [Receive_dec_1 :
      veil_delta%
        @Bosco.Receive._veil_dec_type_1 proc (Finset proc) pcT χ
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) χ_rep] :
    ∀ (self : proc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReceiveOnly.ext ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub Receive_dec_0 Receive_dec_1 self)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
          (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
          (@_root_.Bosco.proof_inst.pset_inhabited proc)
          (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [U1_rcvd]
  intro hcorr hr0a hr0b hr1a hr1b s hs hpc
  by_cases h : self = s
  · subst h
    rw [if_pos rfl]
    exact le_trans (h_U1_rcvd self hs hpc) (Finset.card_le_card (by intro p hp; exact hr1b p hp))
  · rw [if_neg h]
    exact h_U1_rcvd s hs hpc

@[veil]
theorem U0_sent_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
        (@U0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
            (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
            (@_root_.Bosco.proof_inst.pset_inhabited proc)
            (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@U0_sent ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hs hpc
  exact le_trans (h_U0_rcvd _ hs hpc) (Finset.card_le_card (by intro p hp; simpa using h_rcvd0_sub _ p hp))

@[veil]
theorem D1_sent_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
        (@D1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
            (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
            (@_root_.Bosco.proof_inst.pset_inhabited proc)
            (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@D1_sent ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hs hpc
  exact le_trans (h_D1_rcvd _ hs hpc) (Finset.card_le_card (by intro p hp; simpa using h_rcvd1_sub _ p hp))

@[veil]
theorem D0_sent_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
        (@D0_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
            (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
            (@_root_.Bosco.proof_inst.pset_inhabited proc)
            (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@rcvd0_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@D0_sent ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hs hpc
  exact le_trans (h_D0_rcvd _ hs hpc) (Finset.card_le_card (by intro p hp; simpa using h_rcvd0_sub _ p hp))

@[veil]
theorem U1_sent_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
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
        (@U1_rcvd ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
            (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
            (@_root_.Bosco.proof_inst.pset_inhabited proc)
            (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@rcvd1_sub ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@U1_sent ρ σ proc proc_dec_eq proc_inhabited (Finset proc)
              (@_root_.Bosco.proof_inst.pset_dec_eq proc proc_dec_eq)
              (@_root_.Bosco.proof_inst.pset_inhabited proc)
              (@_root_.Bosco.proof_inst.pSet proc proc_dec_eq) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hs hpc
  exact le_trans (h_U1_rcvd _ hs hpc) (Finset.card_le_card (by intro p hp; simpa using h_rcvd1_sub _ p hp))
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/bosco-byzantine-consensus-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Bosco
