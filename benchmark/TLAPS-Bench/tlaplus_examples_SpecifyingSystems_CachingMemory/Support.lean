def configuredTheory :
    Theory (Fin 2) (Fin 1) (Fin 2) (Fin 1) ctlT_IndT bufKindT_IndT where
  sendRd _ _ _ _ := true
  sendWr _ _ _ _ _ := true
  replyRd _ _ _ _ := true
  replyWr _ _ _ _ _ := true
  replyVal _ _ _ _ := true
  replyNoVal _ _ _ := true
  replyJunk _ _ _ := true
  initMemInt _ := true
  unusedAdr := 0
  unusedVal := 0

theorem configuredAssumptions :
    Assumptions
      (ρ := Theory (Fin 2) (Fin 1) (Fin 2) (Fin 1) ctlT_IndT bufKindT_IndT)
      (Fin 2) (Fin 1) (Fin 2) (Fin 1) ctlT_IndT bufKindT_IndT configuredTheory := by
  trivial
