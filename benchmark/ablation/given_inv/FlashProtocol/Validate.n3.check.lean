-- Three nodes, depth 7: the depth of the four-action seed prefixes plus their three-step continuations.
abbrev configuredTheory3 :
    Theory (Fin 3) (Fin 2) nodeCmd_IndT cacheMode_IndT uniCmdU_IndT
      invCmdT_IndT rpCmdT_IndT wbCmdT_IndT shwbCmdT_IndT nakcCmdT_IndT reqCmd_IndT := {
  isData := fun d => d == 1
  Undef := 0
  undefNode := 0
  numNodes := 3
  nodeIdx := fun n => Int.ofNat n.val
}

#model_check { node := Fin 3, data := Fin 2 } { configuredTheory3 with } (maxDepth := 7)
