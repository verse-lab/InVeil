abbrev FileSymbol := Fin 2
abbrev FileArray := Array FileSymbol
abbrev ConfiguredTheory := Theory FileSymbol FileArray

instance : TLA.ArrayOutside FileSymbol := ⟨fun _ _ => 1⟩

def configuredTheory : ConfiguredTheory where
  isSymbol s := s == 0
  arbSym := 1
  maxOffset := 3
  buffSz := 2
  numSymbols := 2
  symbolIdx s := s.val

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) FileSymbol FileArray configuredTheory := by
  exact ⟨TLA.LawfulTArray.len_nonneg, TLA.LawfulTArray.len_set, TLA.LawfulTArray.get_set,
    (by simpa only [Int.max_def] using TLA.LawfulTArray.len_replicate (σ := FileArray)),
    TLA.LawfulTArray.get_replicate (σ := FileArray),
    (by simpa only [Int.max_def] using TLA.LawfulTArray.len_slice (σ := FileArray)),
    TLA.LawfulTArray.get_slice, TLA.LawfulTArray.len_concat,
    TLA.LawfulTArray.get_concat_left, TLA.LawfulTArray.get_concat_right, TLA.LawfulTArray.ext,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) FileSymbol FileArray configuredTheory) :=
  ⟨configuredAssumptions⟩

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

instance (lo hi : Int) : MultiExtractor.Candidates (fun i : Int => lo ≤ i ∧ i ≤ hi) where
  find _ := indices lo hi
  find_iff := mem_indices lo hi

instance boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i < hi → p i) :=
  decidable_of_iff ((indices lo (hi - 1)).all (fun i => decide (p i)) = true) (by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_indices, and_imp]
    constructor <;> intro h i hlo hhi <;> exact h i hlo (by omega))

instance boundedExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ i : Int, lo ≤ i ∧ i < hi ∧ p i) :=
  decidable_of_iff ((indices lo (hi - 1)).any (fun i => decide (p i)) = true) (by
    simp only [List.any_eq_true, decide_eq_true_eq, mem_indices]
    constructor
    · rintro ⟨i, ⟨hl, hu⟩, hp⟩; exact ⟨i, hl, by omega, hp⟩
    · rintro ⟨i, hl, hu, hp⟩; exact ⟨i, ⟨hl, by omega⟩, hp⟩)

instance sizedArrayForall (n : Int) (p : FileArray → Prop) [DecidablePred p] :
    Decidable (∀ a : FileArray, TLA.TArray.len a = n → p a) :=
  decidable_of_iff (∀ a ∈ TLA.arraysOfLength (α := FileSymbol) n, p a) (by
    simp only [TLA.mem_arraysOfLength]
    rfl)
