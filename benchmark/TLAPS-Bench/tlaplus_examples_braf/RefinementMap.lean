-- The two substitutions in the upstream RAF instance.
refinement_map Safety {
  sorts symbol := symbol
        arr := arr
  theory_map th => {
    isSymbol := th.isSymbol
    arbSym := th.arbSym
    maxOffset := th.maxOffset
  }
  state_map c => {
    fileContent := BufferedRandomAccessFileConcrete.BufferedFileGoals.logicalContent th c
    filePointer := c.curr
  }
}
