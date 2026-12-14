private def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

private theorem mem_indices (lo hi i : Int) : i ∈ indices lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(i - lo).toNat, by omega, by omega⟩

instance (priority := high) intervalCandidates (lo hi : Int) :
    MultiExtractor.Candidates (fun i : Int => lo ≤ i ∧ i ≤ hi) where
  find _ := indices lo hi
  find_iff := mem_indices lo hi

def configuredTheory : Theory teeT_IndT stageT_IndT :=
  { DNA := 1, PRIMER := 4 }

theorem executableAssumptions :
    Assumptions (ρ := Theory teeT_IndT stageT_IndT) teeT_IndT stageT_IndT configuredTheory := by
  decide
