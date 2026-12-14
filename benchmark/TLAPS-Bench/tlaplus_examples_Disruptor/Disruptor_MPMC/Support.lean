abbrev configuredSorts (writerType readerType slotType : Type) : Instantiation :=
  { writer := writerType, reader := readerType, slot := slotType, history := List DisruptorMPMCObservation }

abbrev ConfiguredTheory := Theory (Fin 2) (Fin 2) (Fin 2) (List DisruptorMPMCObservation) pcT_IndT

def configuredTheory : ConfiguredTheory where
  size := 2
  slotIndex s := s.val
  wrap i := ⟨(i % 2).toNat, by omega⟩
  failedMinimumAtLeast bound := bound ≤ (-1 : Int)

theorem executableAssumptions :
    Assumptions (ρ := ConfiguredTheory)
      (Fin 2) (Fin 2) (Fin 2) (List DisruptorMPMCObservation) pcT_IndT configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide,
    TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.ext,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt,
    TLA.LawfulTSeq.nth_append_last⟩
  intro i
  change ((i % 2).toNat : Int) = i % 2
  omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory)
      (Fin 2) (Fin 2) (Fin 2) (List DisruptorMPMCObservation) pcT_IndT configuredTheory) :=
  ⟨executableAssumptions⟩

namespace Executable

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

end Executable

instance (priority := high) boundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo ≤ k → k ≤ hi → p k) :=
  decidable_of_iff (∀ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_imp])
