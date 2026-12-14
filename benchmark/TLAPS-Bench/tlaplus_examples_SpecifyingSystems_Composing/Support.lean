-- Enumerate exactly the integers permitted by HCini.
instance : MultiExtractor.Candidates (fun hr : Int => 1 ≤ hr ∧ hr ≤ 12) where
  find _ := (List.range 12).map fun (i : Nat) => (i : Int) + 1
  find_iff hr := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro h
      exact ⟨(hr - 1).toNat, by omega, by omega⟩

theorem executableAssumptions : Assumptions (ρ := Theory) {} := by
  trivial
