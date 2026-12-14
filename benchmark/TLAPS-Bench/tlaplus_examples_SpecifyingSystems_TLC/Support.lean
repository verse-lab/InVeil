deriving instance DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr for BitMsg
instance {α : Type} [Inhabited α] : Inhabited (BitMsg α) := ⟨⟨0, default⟩⟩

abbrev MsgQueue (α : Type) := List (BitMsg α)
abbrev AckQueue := List Int

abbrev configuredSorts (α : Type) : Instantiation where
  data := α
  msgSeq := MsgQueue α
  ackSeq := AckQueue

abbrev ConfiguredTheory := Theory (Fin 2) (MsgQueue (Fin 2)) AckQueue
def configuredTheory : ConfiguredTheory := {}

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (MsgQueue (Fin 2)) AckQueue configuredTheory := by
  exact ⟨TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt,
    TLA.LawfulTSeq.nth_append_last, TLA.LawfulTSeq.len_concat,
    TLA.LawfulTSeq.nth_concat_left, TLA.LawfulTSeq.nth_concat_right,
    TLA.LawfulTSeq.head_eq, TLA.LawfulTSeq.len_tail,
    TLA.LawfulTSeq.nth_tail, TLA.LawfulTSeq.len_subSeq,
    TLA.LawfulTSeq.len_subSeq_empty, TLA.LawfulTSeq.nth_subSeq,
    TLA.LawfulTSeq.ext, TLA.LawfulTSeq.len_nonneg,
    TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.len_append,
    TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last,
    TLA.LawfulTSeq.len_concat, TLA.LawfulTSeq.nth_concat_left,
    TLA.LawfulTSeq.nth_concat_right, TLA.LawfulTSeq.head_eq,
    TLA.LawfulTSeq.len_tail, TLA.LawfulTSeq.nth_tail,
    TLA.LawfulTSeq.len_subSeq, TLA.LawfulTSeq.len_subSeq_empty,
    TLA.LawfulTSeq.nth_subSeq, TLA.LawfulTSeq.ext⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (MsgQueue (Fin 2)) AckQueue configuredTheory) :=
  ⟨configuredAssumptions⟩

private def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

private theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

instance (lo hi : Int) : MultiExtractor.Candidates (fun i : Int => lo ≤ i ∧ i ≤ hi) where
  find _ := indices lo hi
  find_iff := mem_indices lo hi

instance (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → p i) :=
  decidable_of_iff (∀ i ∈ indices lo hi, p i) (by simp [mem_indices, and_imp])
