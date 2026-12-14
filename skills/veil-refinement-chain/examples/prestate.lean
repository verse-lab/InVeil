import ClockC
import ClockA
import VeilChain.Step

/-! `modify_action` whose action entry computes the new action's argument from the pre-state `s`
and the theory `th`, as the state and theory maps do, with a name the models reach through
`open Int (emod)`. The step is elaborated with the models' `open`s (`open Int (emod) in`). -/

open Int (emod) in
#chain_step NextValue : ClockC => ClockA
  kind modify_action
  state_map s => { cur := s.cur }
  theory_map th => { inc := th.inc }
  action_map
    Tick => Tick (decide (emod (s.cur + th.inc) 7 = 0))

/-- info: 'NextValue.simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NextValue.simulation
