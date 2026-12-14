abbrev configuredSorts (α : Type) : Instantiation where
  message := α
  queue := List α

def configuredTheory (α : Type) : Theory α (List α) := {}

theorem executableAssumptions (n : Nat) :
    Assumptions (ρ := Theory (Fin (n + 1)) (List (Fin (n + 1))))
      (Fin (n + 1)) (List (Fin (n + 1))) (configuredTheory (Fin (n + 1))) := by
  exact ⟨TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.len_append,
    TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last, TLA.LawfulTSeq.head_eq,
    TLA.LawfulTSeq.len_tail, TLA.LawfulTSeq.nth_tail, TLA.LawfulTSeq.ext⟩

instance (n : Nat) : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin (n + 1)) (List (Fin (n + 1))))
      (Fin (n + 1)) (List (Fin (n + 1))) (configuredTheory (Fin (n + 1)))) :=
  ⟨executableAssumptions n⟩
