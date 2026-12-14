-- The records and finite bags implement the shared protocol's first-order vocabulary.
@[veil_decl] structure ExecutableMessage (server : Type) where
  mtype : MsgKind
  msubtype : SubKind := .NoSub
  mterm : Int
  mlastLogTerm : Int := 0
  mlastLogIndex : Int := 0
  mvoteGranted : Bool := false
  mprevLogIndex : Int := 0
  mprevLogTerm : Int := 0
  mentries : List Entry := []
  mcommitIndex : Int := 0
  msuccess : Bool := false
  mmatchIndex : Int := 0
  msource : server
  mdest : server

@[veil_decl] structure ExecutableCommit (server : Type) where
  cserver : server
  cterm : Int
  centries : List Entry

@[veil_decl] structure ExecutableElection (server : Type) where
  eserver : server
  eterm : Int
  eentries : List Entry


abbrev configuredSorts (servers : Type) [Ord servers] [Std.TransOrd servers] [Std.LawfulEqOrd servers] :
    Instantiation :=
  { server := servers
    serverSet := OrdList servers
    logSeq := List Entry
    message := ExecutableMessage servers
    commitRec := ExecutableCommit servers
    electionRec := ExecutableElection servers
    messageBag := TMapMultiset (ExecutableMessage servers)
    commitSet := OrdList (ExecutableCommit servers)
    electionSet := OrdList (ExecutableElection servers) }

instance configuredServerSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet
instance configuredCommitSets (n : Nat) :
    TLA.FinSet (ExecutableCommit (Fin n)) (OrdList (ExecutableCommit (Fin n))) :=
  TLA.FinSet.ofLawfulTSet
instance configuredElectionSets (n : Nat) :
    TLA.FinSet (ExecutableElection (Fin n)) (OrdList (ExecutableElection (Fin n))) :=
  TLA.FinSet.ofLawfulTSet


instance configuredServerLaws (n : Nat) :
    @TLA.LawfulFinSet (Fin n) (OrdList (Fin n)) (configuredServerSets n) :=
  TLA.FinSet.ofLawfulTSet_lawful

instance configuredCommitLaws (n : Nat) :
    @TLA.LawfulFinSet (ExecutableCommit (Fin n)) (OrdList (ExecutableCommit (Fin n))) (configuredCommitSets n) :=
  TLA.FinSet.ofLawfulTSet_lawful

instance configuredElectionLaws (n : Nat) :
    @TLA.LawfulFinSet (ExecutableElection (Fin n)) (OrdList (ExecutableElection (Fin n))) (configuredElectionSets n) :=
  TLA.FinSet.ofLawfulTSet_lawful

namespace Executable

abbrev Bag (n : Nat) := TMapMultiset (ExecutableMessage (Fin n))

def setIndex (s : OrdList (Fin n)) (x : Fin n) : Int := ((TSet.toList s).idxOf x : Int)
def setAt [NeZero n] (s : OrdList (Fin n)) (i : Int) : Fin n :=
  if 0 ≤ i then (TSet.toList s).getD i.toNat 0 else 0

def deliverFrom (b p : Bag n) (s : Fin n) : Bag n :=
  TLA.addMessages b ((TMultiset.toList p).filter fun m => decide (m.msource = s))

def discardFrom (p : Bag n) (s : Fin n) : Bag n :=
  TLA.addMessages TMultiset.empty ((TMultiset.toList p).filter fun m => decide (m.msource ≠ s))

theorem count_deliver (b p : Bag n) (s : Fin n) (m : ExecutableMessage (Fin n)) :
    (TMultiset.count m (deliverFrom b p s) : Int) =
      (TMultiset.count m b : Int) + if m.msource = s then (TMultiset.count m p : Int) else 0 := by
  unfold deliverFrom
  rw [TLA.count_addMessages, TLA.count_filtered, TLA.LawfulTMultiset.toList_count]
  by_cases h : m.msource = s <;> simp [h]

theorem count_discard (p : Bag n) (s : Fin n) (m : ExecutableMessage (Fin n)) :
    (TMultiset.count m (discardFrom p s) : Int) =
      if m.msource = s then 0 else (TMultiset.count m p : Int) := by
  unfold discardFrom
  rw [TLA.count_addMessages, TLA.count_filtered, TLA.LawfulTMultiset.toList_count]
  have empty : TMultiset.count m (TMultiset.empty : Bag n) = 0 := rfl
  rw [empty]
  by_cases h : m.msource = s <;> simp [h]

end Executable

abbrev ConfiguredTheory (n : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (List Entry) role_IndT
    (ExecutableMessage (Fin n)) (ExecutableCommit (Fin n)) (ExecutableElection (Fin n))
    (Executable.Bag n) (OrdList (ExecutableCommit (Fin n))) (OrdList (ExecutableElection (Fin n)))

abbrev configuredTheory {n : Nat} [NeZero n] : ConfiguredTheory n :=
  { makeMessage := ExecutableMessage.mk, mtype := ExecutableMessage.mtype
    msubtype := ExecutableMessage.msubtype, mterm := ExecutableMessage.mterm
    mlastLogTerm := ExecutableMessage.mlastLogTerm, mlastLogIndex := ExecutableMessage.mlastLogIndex
    mvoteGranted := ExecutableMessage.mvoteGranted, mprevLogIndex := ExecutableMessage.mprevLogIndex
    mprevLogTerm := ExecutableMessage.mprevLogTerm, mentries := ExecutableMessage.mentries
    mcommitIndex := ExecutableMessage.mcommitIndex, msuccess := ExecutableMessage.msuccess
    mmatchIndex := ExecutableMessage.mmatchIndex, msource := ExecutableMessage.msource
    mdest := ExecutableMessage.mdest
    makeCommit := ExecutableCommit.mk, cserver := ExecutableCommit.cserver
    cterm := ExecutableCommit.cterm, centries := ExecutableCommit.centries
    makeElection := ExecutableElection.mk, eserver := ExecutableElection.eserver
    eterm := ExecutableElection.eterm, eentries := ExecutableElection.eentries
    setIndex := Executable.setIndex, setAt := Executable.setAt
    termAt := fun l i => (TLA.listNth l i).term
    lastTermOf := fun l => if l.isEmpty then 0 else (TLA.listNth l l.length).term
    emptyBag := TMultiset.empty
    insertMessage := TMultiset.insert, removeMessage := TMultiset.remove
    multiplicity := fun b m => TMultiset.count m b
    deliverFrom := Executable.deliverFrom, discardFrom := Executable.discardFrom
    initServer := OrdList.ofList (List.finRange n)
    nilServer := 0 }

namespace Executable
open TLA
variable {n : Nat} [NeZero n]

theorem mem_iff (s : (OrdList (Fin n))) (x : (Fin n)) : FinSet.mem x s = true ↔ x ∈ TSet.toList s :=
  TSet.toList_contains_iff x s
theorem card_eq (s : (OrdList (Fin n))) : FinSet.card s = ((TSet.toList s).length : Int) := by
  show ((TSet.count s : Nat) : Int) = _
  rw [LawfulTSet.count_eq_length]

theorem set_index_range (s : (OrdList (Fin n))) (x : (Fin n)) (h : FinSet.mem x s = true) :
    0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s := by
  have := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  rw [card_eq]; unfold setIndex; omega

theorem set_index_inverse (s : (OrdList (Fin n))) (x : (Fin n)) (h : FinSet.mem x s = true) :
    setAt s (setIndex s x) = x := by
  have hlt := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  simp only [setAt, if_pos (by omega : 0 ≤ ((TSet.toList s).idxOf x : Int)), setIndex, Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  exact List.getElem_idxOf hlt

theorem set_index_onto (s : (OrdList (Fin n))) (k : Int) (h0 : 0 ≤ k) (hk : k < FinSet.card s) :
    FinSet.mem (setAt s k) s = true ∧ setIndex s (setAt s k) = k := by
  rw [card_eq] at hk
  have hlt : k.toNat < (TSet.toList s).length := by omega
  have hat : setAt s k = (TSet.toList s)[k.toNat] := by
    simp only [setAt, if_pos h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hat, mem_iff]
  refine ⟨List.getElem_mem hlt, ?_⟩
  simp only [setIndex]
  rw [List.Nodup.idxOf_getElem (LawfulTSet.toList_nodup s)]
  omega


theorem subseq_length (s : List Entry) (lo hi : Int) :
    TSeq.len (TSeq.subSeq s lo hi) = maxInt 0 (hi - lo + 1) := by
  by_cases h : 0 ≤ hi - lo + 1
  · rw [LawfulTSeq.len_subSeq s lo hi h]; unfold maxInt; split <;> omega
  · rw [LawfulTSeq.len_subSeq_empty s lo hi (by omega)]; unfold maxInt; split <;> omega

end Executable

abbrev ConfiguredAssumptions (n : Nat) [NeZero n] : Prop :=
  Assumptions (ρ := ConfiguredTheory n)
    (Fin n) (OrdList (Fin n)) (List Entry) role_IndT
    (ExecutableMessage (Fin n)) (ExecutableCommit (Fin n)) (ExecutableElection (Fin n))
    (Executable.Bag n) (OrdList (ExecutableCommit (Fin n))) (OrdList (ExecutableElection (Fin n)))
    (configuredTheory (n := n))

theorem configuredAssumptions (n : Nat) [NeZero n] : ConfiguredAssumptions n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rfl
  · exact fun _ _ => Int.natCast_nonneg _
  · intro b m
    change (TMultiset.contains m b = true) ↔ 0 < (TMultiset.count m b : Int)
    simpa using (TLA.LawfulTMultiset.contains_count m b)
  · intro b m q
    by_cases h : q = m
    · subst q
      simp [configuredTheory, TLA.LawfulTMultiset.count_insert_self]
    · simp [configuredTheory, h, TLA.LawfulTMultiset.count_insert_other _ _ _ h]
  · intro b m q hp
    by_cases h : q = m
    · subst q
      change 0 < (TMultiset.count m b : Int) at hp
      change (TMultiset.count m (TMultiset.remove m b) : Int) =
        (TMultiset.count m b : Int) - (if m = m then 1 else 0)
      have enough : 1 ≤ TMultiset.count m b := by exact_mod_cast hp
      rw [TLA.LawfulTMultiset.count_remove_self, Int.ofNat_sub enough]
      simp
    · simp [configuredTheory, h, TLA.LawfulTMultiset.count_remove_other _ _ _ h]
  · exact Executable.count_deliver
  · exact Executable.count_discard

  · exact TLA.LawfulFinSet.mem_empty
  · intro h c d
    exact TLA.LawfulFinSet.mem_insert d c h
  · exact TLA.LawfulFinSet.mem_empty
  · intro h c d
    exact TLA.LawfulFinSet.mem_insert d c h

  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact TLA.LawfulFinSet.ext
  · exact TLA.LawfulFinSet.mem_empty
  · exact TLA.LawfulFinSet.mem_insert
  · exact TLA.LawfulFinSet.mem_remove
  · exact TLA.LawfulFinSet.mem_inter
  · exact TLA.LawfulFinSet.card_nonneg
  · exact TLA.LawfulFinSet.card_empty
  · exact TLA.LawfulFinSet.card_insert
  · exact TLA.LawfulFinSet.card_remove
  · exact Executable.set_index_range
  · exact Executable.set_index_inverse
  · exact Executable.set_index_onto
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact TLA.LawfulTSeq.len_concat
  · exact TLA.LawfulTSeq.nth_concat_left
  · exact TLA.LawfulTSeq.nth_concat_right
  · exact Executable.subseq_length
  · exact fun s lo hi k hlo hhi _ _ => TLA.LawfulTSeq.nth_subSeq s lo hi k hlo hhi
  · exact TLA.LawfulTSeq.nth_subSeq
  · exact fun _ _ => rfl
  · intro l
    cases l <;> rfl

instance {n : Nat} [NeZero n] :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions n) :=
  ⟨configuredAssumptions n⟩

-- Resolve index quantifiers over exactly the bounded integer interval.
namespace Executable

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

end Executable

instance (priority := high) boundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo ≤ k → k ≤ hi → p k) :=
  decidable_of_iff (∀ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_imp])

instance (priority := high) boundedIntExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ k : Int, lo ≤ k ∧ k ≤ hi ∧ p k) :=
  decidable_of_iff (∃ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_assoc])

instance (priority := high) boundedIntCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi ∧ p k) where
  find _ := (Executable.indices lo hi).filter fun k => decide (p k)
  find_iff k := by simp [Executable.mem_indices, and_assoc]


instance (priority := high) intIntervalCandidates (lo hi : Int) :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi) where
  find _ := Executable.indices lo hi
  find_iff := Executable.mem_indices lo hi

instance (priority := high) strictBoundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo < k → k ≤ hi → p k) :=
  decidable_of_iff ((Executable.indices (lo + 1) hi).all fun k => decide (p k)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, Executable.mem_indices, and_imp]
    constructor
    · intro h k hk
      exact h k (by omega)
    · intro h k hk
      exact h k (by omega))

instance (priority := high) strictBoundedIntCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo < k ∧ k ≤ hi ∧ p k) where
  find _ := (Executable.indices (lo + 1) hi).filter fun k => decide (p k)
  find_iff k := by
    simp only [List.mem_filter, Executable.mem_indices, decide_eq_true_eq, and_assoc]
    constructor
    · intro h; exact ⟨by omega, h.2⟩
    · intro h; exact ⟨by omega, h.2⟩

instance (priority := high) storedSetForall {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    (s : OrdList α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ x, @TLA.FinSet.mem α (OrdList α) TLA.FinSet.ofLawfulTSet x s = true → p x) :=
  decidable_of_iff (∀ x ∈ s.val, p x) (by
    constructor
    · intro h x hx
      exact h x ((TSet.toList_contains_iff x s).mp hx)
    · intro h x hx
      exact h x ((TSet.toList_contains_iff x s).mpr hx))
