-- The two carriers each represent the same source set `{0, 1}`.
refinement_map Implementation {
  sorts payload := payload
  theory_map th => {
    xInit := th.xInit
    xAct := fun phase before after =>
      th.xAct
        (if phase = HandshakeAlternate.phase_EnumClass.PhaseZero then
          TwoPhaseHandshake.bit_EnumClass.PhaseZero
        else TwoPhaseHandshake.bit_EnumClass.PhaseOne)
        before after
  }
  state_map c => {
    v := if c.p = c.c then HandshakeAlternate.phase_EnumClass.PhaseZero
         else HandshakeAlternate.phase_EnumClass.PhaseOne
    x := c.x
  }
}
