-- PetersonDefs.L replaces the lock and program counters.
refinement_map Refinement {
  state_map c => {
    pc := fun p =>
      let q := if p = LocksAuxiliaryVarsLockConcrete.lockProc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc2
      if c.pc q = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcA0 then LocksAuxiliaryVarsLockConcrete.lockPC_EnumClass.PcL0
      else if c.pc q = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcCs
        then LocksAuxiliaryVarsLockConcrete.lockPC_EnumClass.PcCs
      else if c.pc q = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcA4 then LocksAuxiliaryVarsLockConcrete.lockPC_EnumClass.PcL2
      else LocksAuxiliaryVarsLockConcrete.lockPC_EnumClass.PcL1
    lock := if c.pc LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc1 = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcCs ∨
               c.pc LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc1 = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcA4 ∨ c.pc LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc2 = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcCs ∨
               c.pc LocksAuxiliaryVarsPetersonConcrete.proc_EnumClass.Proc2 = LocksAuxiliaryVarsPetersonConcrete.pcT_EnumClass.PcA4 then 0 else 1
  }
}
