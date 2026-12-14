-- The history variable records turn. The stutter rank distinguishes the intermediate labels.
refinement_map PetersonSpec {
  state_map c =>
    let projectPC := fun p =>
      let q := if p = LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 then LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc1 else LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc2
      if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL0 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0
      else if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL1 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1
      else if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL2 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4
      else if c.contextProc = q ∧ c.rank = LocksAuxiliaryVarsLockHSConcrete.rankT_EnumClass.Two then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2
      else if c.contextProc = q ∧ c.rank = LocksAuxiliaryVarsLockHSConcrete.rankT_EnumClass.One then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3
      else LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs
    {
      pc := projectPC
      c := fun p => decide (projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 ∨ projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 ∨
        projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs ∨ projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4)
      turn := if c.hTurn = LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1
        else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2
    }
}
