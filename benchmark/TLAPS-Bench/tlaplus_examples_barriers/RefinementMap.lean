-- pc_translation from BarriersDefs.tla.
refinement_map BarrierSpec {
  sorts proc := proc
  theory_map th => { nProcs := th.nProcs, procIndex := th.procIndex }
  state_map c => {
    pc := fun p =>
      if c.pc p = BarriersBarriersConcrete.pcT_EnumClass.PcA0 ∨ ((c.pc p = BarriersBarriersConcrete.pcT_EnumClass.PcA11 ∨ c.pc p = BarriersBarriersConcrete.pcT_EnumClass.PcA12) ∧ c.gate_2 > 0)
      then BarriersAbstractConcrete.phaseT_EnumClass.B0
      else BarriersAbstractConcrete.phaseT_EnumClass.B1
  }
}
