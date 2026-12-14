-- The dynamic ByzantineFloor instance in instance.toml.
set_option veil.violationIsError false in
#model_check interpreted {
  validator := Fin 4, block := Fin 30, quorum := Fin 4,
  blockSet := SteelheadValidation.BlockSet, periodSeq := SteelheadValidation.Periods,
  logSeq := SteelheadValidation.ForkLog, reading := SteelheadValidation.ForkReading
} { SteelheadValidation.forkTheory with } (maxDepth := 4)
