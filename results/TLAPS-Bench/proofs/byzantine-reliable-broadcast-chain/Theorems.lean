import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `bcastByzModel.tla`
    (`SpecNoBcast`) and `bcastByzDefs.tla` (`TypeOK`, `FCConstraints`,
    `Unforg`).

    * `Proc == 1..N`. Process identities are only compared for equality, so
      processes are the uninterpreted sort `proc`, and `allProcs` is the
      finite set of all of them with `Cardinality(allProcs) = N`. Sets of
      processes are `TLA.FinSet proc pset` values and `Cardinality` is
      `FinSet.card` (an `Int`); the `set_*` assumptions are the laws of finite
      sets the model uses, and hand proofs see `pset` as `Finset proc`.
    * `M == {"ECHO"}` is a singleton, so a message `<<p, "ECHO">>` is
      identified with its sender `p`: `sent`, `rcvd[i]` and
      `ByzMsgs == Faulty \X M` are sets of processes (`ByzMsgs` is `faulty`).
    * `N`, `T`, `F` are renamed `nN`, `tT`, `fF`: a capitalised single letter
      is an implicitly quantified variable in Veil. They are `Nat`; a
      cardinality is compared with `(nN : Int) - fF`, `(nN : Int) - tT`,
      `(nN : Int) - 2 * tT`, TLA+'s integer subtraction. -/
veil module BcastByz

type proc
type pset
instantiate pSet : TLA.FinSet proc pset
open TLA

enum pcT = {V0, V1, SE, AC}

-- CONSTANTS N, T, F
immutable individual nN : Nat
immutable individual tT : Nat
immutable individual fF : Nat
-- Proc == 1 .. N
immutable individual allProcs : pset

individual corr : pset
individual faulty : pset
function pc : proc → pcT
-- rcvd[i] \subseteq Proc \X M, i.e. a set of senders
function rcvd : proc → pset
-- sent \subseteq Proc \X M, i.e. a set of senders
individual sent : pset

#gen_state

prove_on_instantiation { pset := Finset proc }

-- The laws of finite sets (`TLA.LawfulFinSet`) for the operations the model
-- uses: `{}`, `S \cup {x}`, `\cup`, `\` (set difference), `Cardinality`
-- (with `\cap` in the laws of `Cardinality(S \cup T)` and
-- `Cardinality(S \ T)`) and `\subseteq` (as pointwise membership).
assumption [set_mem_empty] ∀ x : proc, ¬ FinSet.mem x (FinSet.empty : pset)
assumption [set_mem_insert] ∀ (x y : proc) (s : pset),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [set_mem_inter] ∀ (x : proc) (a b : pset),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_mem_union] ∀ (x : proc) (a b : pset),
  FinSet.mem x (FinSet.union a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_mem_diff] ∀ (x : proc) (a b : pset),
  FinSet.mem x (FinSet.diff a b) ↔ FinSet.mem x a ∧ ¬ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : pset, 0 ≤ FinSet.card s
assumption [set_card_empty] FinSet.card (FinSet.empty : pset) = 0
assumption [set_card_insert] ∀ (x : proc) (s : pset),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [set_card_union] ∀ a b : pset,
  FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_diff] ∀ a b : pset,
  FinSet.card (FinSet.diff a b) + FinSet.card (FinSet.inter a b) = FinSet.card a
assumption [set_card_le_of_subset] ∀ a b : pset,
  (∀ x : proc, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

-- ASSUME NTF == N \in Nat /\ T \in Nat /\ F \in Nat /\ (N > 3 * T) /\ (T >= F) /\ (F >= 0)
assumption [NTF] nN > 3 * tT ∧ tT ≥ fF
-- Proc == 1 .. N: every process is in `allProcs`, which has `N` elements.
assumption [ProcAll] ∀ p : proc, FinSet.mem p allProcs
assumption [ProcCard] FinSet.card allProcs = (nN : Int)

-- SpecNoBcast's initial predicate `InitNoBcast == pc \in [Proc -> {"V0"}] /\ Init`.
after_init {
  sent := FinSet.empty
  pc P := V0
  rcvd P := FinSet.empty
  -- Corr \in SUBSET Proc /\ Cardinality(Corr) = N - F
  let c :| FinSet.card c = (nN : Int) - fF
  corr := c
  -- Faulty = Proc \ Corr
  faulty := FinSet.diff allProcs c
}

-- `Step(self) == ReceiveFromAnySender(self) /\ (UponV1 \/ UponNonFaulty \/
-- UponAcceptNotSentBefore \/ UponAcceptSentBefore)` for `self \in Corr`.
-- Each disjunct is one action; `ReceiveFromAnySender(self)` is the choice of
-- `newMessages \in SUBSET (sent \cup ByzMsgs)` and the update of `rcvd[self]`,
-- and the `Cardinality(rcvd'[self])` guards read the updated set.

-- UponV1(self)
action UponV1 (self : proc) {
  require FinSet.mem self corr
  let nm :| ∀ p, FinSet.mem p nm → FinSet.mem p (FinSet.union sent faulty)
  rcvd self := FinSet.union (rcvd self) nm
  require pc self = V1
  pc self := SE
  sent := FinSet.insert self sent
}

-- UponNonFaulty(self)
action UponNonFaulty (self : proc) {
  require FinSet.mem self corr
  let nm :| ∀ p, FinSet.mem p nm → FinSet.mem p (FinSet.union sent faulty)
  rcvd self := FinSet.union (rcvd self) nm
  require pc self = V0 ∨ pc self = V1
  require FinSet.card (rcvd self) ≥ (nN : Int) - 2 * tT
  require FinSet.card (rcvd self) < (nN : Int) - tT
  pc self := SE
  sent := FinSet.insert self sent
}

-- UponAcceptNotSentBefore(self)
action UponAcceptNotSentBefore (self : proc) {
  require FinSet.mem self corr
  let nm :| ∀ p, FinSet.mem p nm → FinSet.mem p (FinSet.union sent faulty)
  rcvd self := FinSet.union (rcvd self) nm
  require pc self = V0 ∨ pc self = V1
  require FinSet.card (rcvd self) ≥ (nN : Int) - tT
  pc self := AC
  sent := FinSet.insert self sent
}

-- UponAcceptSentBefore(self)
action UponAcceptSentBefore (self : proc) {
  require FinSet.mem self corr
  let nm :| ∀ p, FinSet.mem p nm → FinSet.mem p (FinSet.union sent faulty)
  rcvd self := FinSet.union (rcvd self) nm
  require pc self = SE
  require FinSet.card (rcvd self) ≥ (nN : Int) - tT
  pc self := AC
}

-- The source's second Next disjunct is an unconditional stutter.
action stutter { pure () }

-- `FCConstraints_TypeOK_SpecNoBcast == SpecNoBcast => [](FCConstraints /\ TypeOK)`.
-- Sort facts omitted: `Corr`, `Faulty \subseteq Proc`, `IsFiniteSet(Corr)`,
-- `IsFiniteSet(Faulty)`, `ByzMsgs \subseteq Proc \X M`, `IsFiniteSet(ByzMsgs)`,
-- `Cardinality(ByzMsgs) = Cardinality(Faulty)` (`ByzMsgs` is `faulty`),
-- `pc \in [Proc -> {...}]`, `sent \subseteq Proc \X M`.
safety [FCConstraints_TypeOK_SpecNoBcast]
  -- FCConstraints
  (∀ p, FinSet.mem p corr ∨ FinSet.mem p faulty) ∧
  (∀ p, FinSet.mem p faulty ↔ ¬ FinSet.mem p corr) ∧
  FinSet.card corr ≥ (nN : Int) - tT ∧
  FinSet.card faulty ≤ (tT : Int) ∧
  -- TypeOK: rcvd \in [Proc -> SUBSET (sent \cup ByzMsgs)]
  (∀ i p, FinSet.mem p (rcvd i) → FinSet.mem p sent ∨ FinSet.mem p faulty)

-- Unforg == \A i \in Proc : i \in Corr => pc[i] /= "AC"
safety [Unforg]
  FinSet.mem I corr → pc I ≠ AC

#gen_spec

namespace ByzantineBroadcastGoals

variable {proc pset : Type} [FinSet proc pset]

abbrev BroadcastState (proc pset : Type) := State (FieldAbstractType proc pset pcT_IndT)
abbrev BroadcastTheory (proc pset : Type) := Theory proc pset pcT_IndT

def complement (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) : Prop :=
  ∀ p, FinSet.mem p s.faulty = true ↔
    FinSet.mem p th.allProcs = true ∧ FinSet.mem p s.corr = false

def FCConstraints (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) : Prop :=
  (∀ p, FinSet.mem p s.corr = true ∨ FinSet.mem p s.faulty = true) ∧
  complement th s ∧ FinSet.card s.corr ≥ (th.nN : Int) - th.tT ∧ FinSet.card s.faulty ≤ (th.tT : Int)

def TypeOK (s : BroadcastState proc pset) : Prop :=
  ∀ i p, FinSet.mem p (s.rcvd i) = true →
    FinSet.mem p s.sent = true ∨ FinSet.mem p s.faulty = true

/-- The broader `Init` used by the source's lemma, with both initial labels
    allowed. The no-broadcast safety package initializes all labels to V0. -/
def Init (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) : Prop :=
  (∀ a, FinSet.mem a s.sent = false) ∧
  (∀ p, s.pc p = pcT_IndT.V0 ∨ s.pc p = pcT_IndT.V1) ∧
  (∀ p a, FinSet.mem a (s.rcvd p) = false) ∧
  FinSet.card s.corr = (th.nN : Int) - th.fF ∧ complement th s

def IndInv_Unforg_NoBcast (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) : Prop :=
  TypeOK s ∧ FCConstraints th s ∧ (∀ a, FinSet.mem a s.sent = false) ∧
  ∀ p, s.pc p = pcT_IndT.V0

/-- Since this definition requires `sent = {}`, the source's range
    `sent ∪ SUBSET ByzMsgs` is exactly the subsets of faulty ECHO senders. -/
def IndInv_Unforg_NoBcast_TLC (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) :
    Prop :=
  (∀ p, s.pc p = pcT_IndT.V0) ∧ FinSet.card s.corr ≥ (th.nN : Int) - th.tT ∧ complement th s ∧
  (∀ p, s.pc p ≠ pcT_IndT.AC) ∧ (∀ a, FinSet.mem a s.sent = false) ∧
  ∀ p a, FinSet.mem a (s.rcvd p) = true → FinSet.mem a s.faulty = true

variable [Inhabited proc] [Inhabited pset]

def FCConstraints_TypeOK_Init (th : BroadcastTheory proc pset) (s : BroadcastState proc pset) :
    Prop :=
  (relationalTransitionSystem proc pset pcT_IndT).assumptions th →
    Init th s → FCConstraints th s ∧ TypeOK s

def FCConstraints_TypeOK_IndInv_Unforg_NoBcast (th : BroadcastTheory proc pset)
    (s : BroadcastState proc pset) : Prop :=
  IndInv_Unforg_NoBcast th s → FCConstraints th s ∧ TypeOK s

def FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC (th : BroadcastTheory proc pset)
    (s : BroadcastState proc pset) : Prop :=
  (relationalTransitionSystem proc pset pcT_IndT).assumptions th →
    IndInv_Unforg_NoBcast_TLC th s → FCConstraints th s

end ByzantineBroadcastGoals

theorem_goal [FCConstraints_TypeOK_Init]
  ∀ (th : Theory proc pset pcT_IndT) (s : State (FieldAbstractType proc pset pcT_IndT)),
    ByzantineBroadcastGoals.FCConstraints_TypeOK_Init th s

theorem_goal [FCConstraints_TypeOK_IndInv_Unforg_NoBcast]
  ∀ (th : Theory proc pset pcT_IndT) (s : State (FieldAbstractType proc pset pcT_IndT)),
    ByzantineBroadcastGoals.FCConstraints_TypeOK_IndInv_Unforg_NoBcast th s

theorem_goal [FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC]
  ∀ (th : Theory proc pset pcT_IndT) (s : State (FieldAbstractType proc pset pcT_IndT)),
    ByzantineBroadcastGoals.FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC th s

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [FCConstraints_TypeOK_Init]
  unfold FCConstraints_TypeOK_Init.ProofObligation
  intro proc _ _ pset _ _ pSet pcT _ _ _ th0 hA0
  unfold FCConstraints_TypeOK_Init.Predicate
  intro th s
  unfold ByzantineBroadcastGoals.FCConstraints_TypeOK_Init
  intro hA hI
  simp only [relationalTransitionSystem, Assumptions] at hA
  obtain ⟨hme, hmi, hmint, hmu, hmd, hcn, hce, hci, hcu, hcd, hcs, hNTF, hPA, hPC⟩ := hA
  simp only [set_mem_empty, set_mem_insert, set_mem_inter, set_mem_union, set_mem_diff, set_card_nonneg, set_card_empty, set_card_insert, set_card_union, set_card_diff, set_card_le_of_subset, NTF, ProcAll, ProcCard] at hme hmi hmint hmu hmd hcn hce hci hcu hcd hcs hNTF hPA hPC
  obtain ⟨hsent, hpc, hrcvd, hcard, hcomp⟩ := hI
  unfold ByzantineBroadcastGoals.complement at hcomp
  unfold ByzantineBroadcastGoals.FCConstraints ByzantineBroadcastGoals.TypeOK ByzantineBroadcastGoals.complement
  have hPA' : ∀ p, FinSet.mem p th.allProcs = true := hPA
  have hPC' : FinSet.card th.allProcs = (th.nN : Int) := hPC
  have hN1 : th.nN > 3 * th.tT := hNTF.1
  have hN2 : th.tT ≥ th.fF := hNTF.2
  have hU : FinSet.card (FinSet.union s.faulty s.corr) ≤ FinSet.card th.allProcs :=
    hcs _ _ (fun x _ => hPA' x)
  have hI0 : FinSet.card (FinSet.inter s.faulty s.corr) ≤ FinSet.card (FinSet.empty : pset) := by
    apply hcs
    intro x hx
    rw [hmint] at hx
    obtain ⟨h1, h2⟩ := hx
    have h3 := ((hcomp x).1 h1).2
    simp [h3] at h2
  have hCU := hcu s.faulty s.corr
  have hIn := hcn (FinSet.inter s.faulty s.corr)
  refine ⟨⟨?_, hcomp, ?_, ?_⟩, ?_⟩
  · intro p
    cases h : FinSet.mem p s.corr
    · right; exact (hcomp p).2 ⟨hPA' p, h⟩
    · left; rfl
  · omega
  · omega
  · intro i p h
    simp [hrcvd i p] at h

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [FCConstraints_TypeOK_IndInv_Unforg_NoBcast]
  unfold FCConstraints_TypeOK_IndInv_Unforg_NoBcast.ProofObligation
  intro proc _ _ pset _ _ pSet pcT _ _ _ th0 hA0
  unfold FCConstraints_TypeOK_IndInv_Unforg_NoBcast.Predicate
  intro th s
  unfold ByzantineBroadcastGoals.FCConstraints_TypeOK_IndInv_Unforg_NoBcast ByzantineBroadcastGoals.IndInv_Unforg_NoBcast
  intro h
  exact ⟨h.2.1, h.1⟩

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC]
  unfold FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC.ProofObligation
  intro proc _ _ pset _ _ pSet pcT _ _ _ th0 hA0
  unfold FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC.Predicate
  intro th s
  unfold ByzantineBroadcastGoals.FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC ByzantineBroadcastGoals.IndInv_Unforg_NoBcast_TLC
  intro hA hI
  simp only [relationalTransitionSystem, Assumptions] at hA
  obtain ⟨hme, hmi, hmint, hmu, hmd, hcn, hce, hci, hcu, hcd, hcs, hNTF, hPA, hPC⟩ := hA
  simp only [set_mem_empty, set_mem_insert, set_mem_inter, set_mem_union, set_mem_diff, set_card_nonneg, set_card_empty, set_card_insert, set_card_union, set_card_diff, set_card_le_of_subset, NTF, ProcAll, ProcCard] at hme hmi hmint hmu hmd hcn hce hci hcu hcd hcs hNTF hPA hPC
  obtain ⟨hpc, hcard, hcomp, hnac, hsent, hrcvd⟩ := hI
  unfold ByzantineBroadcastGoals.complement at hcomp
  unfold ByzantineBroadcastGoals.FCConstraints ByzantineBroadcastGoals.complement
  have hPA' : ∀ p, FinSet.mem p th.allProcs = true := hPA
  have hPC' : FinSet.card th.allProcs = (th.nN : Int) := hPC
  have hN1 : th.nN > 3 * th.tT := hNTF.1
  have hN2 : th.tT ≥ th.fF := hNTF.2
  have hU : FinSet.card (FinSet.union s.faulty s.corr) ≤ FinSet.card th.allProcs :=
    hcs _ _ (fun x _ => hPA' x)
  have hI0 : FinSet.card (FinSet.inter s.faulty s.corr) ≤ FinSet.card (FinSet.empty : pset) := by
    apply hcs
    intro x hx
    rw [hmint] at hx
    obtain ⟨h1, h2⟩ := hx
    have h3 := ((hcomp x).1 h1).2
    simp [h3] at h2
  have hCU := hcu s.faulty s.corr
  have hIn := hcn (FinSet.inter s.faulty s.corr)
  refine ⟨?_, hcomp, hcard, ?_⟩
  · intro p
    cases h : FinSet.mem p s.corr
    · right; exact (hcomp p).2 ⟨hPA' p, h⟩
    · left; rfl
  · omega

end BcastByz
