/-! Executable support for `Tendermint1Round.lean`. The model has only enumerated sorts and
    integer constants, so nothing here changes how it executes: the file holds the kernel-checked
    witnesses that each TLC instance satisfies the model's `ASSUME`. -/

abbrev ConfiguredTheory := Theory loc_IndT value_IndT

/-- The instance in `instance.toml` and `reference/tlc/MC_N4T1F1.cfg`. -/
theorem assumptions_N4T1F1 :
    Assumptions (ρ := ConfiguredTheory) loc_IndT value_IndT { N := 4, T := 1, F := 1 } := by
  decide

/-- `reference/tlc/MC_N4T1F0.cfg`: no Byzantine process. -/
theorem assumptions_N4T1F0 :
    Assumptions (ρ := ConfiguredTheory) loc_IndT value_IndT { N := 4, T := 1, F := 0 } := by
  decide

/-- `reference/tlc/MC_N7T2F2.cfg`: two faults tolerated and present. -/
theorem assumptions_N7T2F2 :
    Assumptions (ρ := ConfiguredTheory) loc_IndT value_IndT { N := 7, T := 2, F := 2 } := by
  decide
