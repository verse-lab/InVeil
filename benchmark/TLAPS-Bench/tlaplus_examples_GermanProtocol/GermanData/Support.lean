def configuredTheory : Theory (Fin 2) (Fin 3) cacheMode_IndT requestMsg_IndT responseMsg_IndT ackMsg_IndT where
  ptrNone := 0
  inNode _ := true
  NoData := 0
  dataValue d := d ≠ 0

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2) (Fin 3) cacheMode_IndT requestMsg_IndT responseMsg_IndT ackMsg_IndT) (Fin 2) (Fin 3) cacheMode_IndT requestMsg_IndT responseMsg_IndT ackMsg_IndT configuredTheory := by
  decide
