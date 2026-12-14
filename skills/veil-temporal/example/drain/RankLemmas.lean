-- Submit these declarations together with add_lemma, layer baseline, kind model.
-- A step computation that several obligations share: `consume` lowers a positive `fuel`.
theorem consumeDrops (n : Nat) (h : n > 0) : n - 2 < n := by omega
