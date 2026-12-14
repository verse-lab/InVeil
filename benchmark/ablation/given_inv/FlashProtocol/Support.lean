-- Node IDs 0 and 1 correspond to TLC's NODE. Data ID 1 is the single
-- content value, and data ID 0 is Undefined. The undefined node payload
-- is canonicalized to node ID 0 whenever the corresponding Def bit is false.
abbrev configuredTheory :
    Theory (Fin 2) (Fin 2) nodeCmd_IndT cacheMode_IndT uniCmdU_IndT
      invCmdT_IndT rpCmdT_IndT wbCmdT_IndT shwbCmdT_IndT nakcCmdT_IndT reqCmd_IndT := {
  isData := fun d => d == 1
  Undef := 0
  undefNode := 0
  numNodes := 2
  nodeIdx := fun n => Int.ofNat n.val
}

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 2) (Fin 2) nodeCmd_IndT cacheMode_IndT uniCmdU_IndT
      invCmdT_IndT rpCmdT_IndT wbCmdT_IndT shwbCmdT_IndT nakcCmdT_IndT reqCmd_IndT)
      (Fin 2) (Fin 2) nodeCmd_IndT cacheMode_IndT uniCmdU_IndT
      invCmdT_IndT rpCmdT_IndT wbCmdT_IndT shwbCmdT_IndT nakcCmdT_IndT reqCmd_IndT configuredTheory := by
  refine ⟨⟨1, rfl⟩, ?_, ?_, ?_⟩ <;> decide
