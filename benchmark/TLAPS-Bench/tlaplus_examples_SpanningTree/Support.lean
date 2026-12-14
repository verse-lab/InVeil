-- A three-node line, rooted at node 0.
def configuredTheory : Theory (Fin 3) where
  root := 0
  edge n m := n.val + 1 = m.val ∨ m.val + 1 = n.val
  maxCardinality := 3
  nodeShift n := n
  nodeMissed := 0
  nodeIdx n := n.val

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 3)) (Fin 3) configuredTheory := by
  decide

instance (lo hi : Int) : MultiExtractor.Candidates (fun d : Int => lo ≤ d ∧ d ≤ hi) where
  find _ := (List.range (hi - lo + 1).toNat).map (fun (i : Nat) => lo + (i : Int))
  find_iff d := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi', rfl⟩
      omega
    · intro hd
      exact ⟨(d - lo).toNat, by omega, by omega⟩

instance (lo hi : Int) : Decidable (∃ d : Int, lo ≤ d ∧ d ≤ hi) :=
  decidable_of_iff (lo ≤ hi) (by
    constructor
    · intro h
      exact ⟨lo, by omega, h⟩
    · rintro ⟨d, hlo, hhi⟩
      omega)
