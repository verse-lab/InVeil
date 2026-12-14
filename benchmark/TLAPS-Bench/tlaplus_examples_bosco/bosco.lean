import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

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
veil module BoscoConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BoscoConcrete
