import NetC
import NetA
import NetBad
import VeilChain.Step

/-! `modify_action` on receive, with the coupling clause `net_sent`: the changed guard is an SMT
leaf from the coupling; everything else closes on the nose. The coupling is inductive on its own
(`#chain_invariant`), and the simulation with it gives the step's covering. Then a deliberate violation: a new
guard `¬ got m` that `C` does not give, reported at that leaf. -/

#chain_step Weaken : NetC => NetA
  kind modify_action
  state_map s => { inNet := s.inNet, sent := s.sent, got := s.got }
  coupled_by [net_sent]
  action_map
    Send m => Send m
    Recv => Recv

/-- info: 'Weaken.simulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Weaken.simulation

-- The coupling set on its own: `net_sent` is inductive with no other clause.
#chain_invariant NetCoupling : NetC [net_sent]

/-- The step's covering: the simulation under the coupling, which holds by `NetCoupling`. -/
theorem weaken_covers (msg : Type) [Inhabited msg] :
    VeilChain.Covers (NetC.relationalTransitionSystem msg) (NetA.relationalTransitionSystem msg)
      (fun th s th' s' => th' = Weaken.tm msg th ∧ s' = Weaken.α msg s ∧ Weaken.J msg th s) :=
  VeilChain.sim_covers (Weaken.simulation msg) ((NetCoupling msg).mono fun _ _ h => h)

/-- info: 'weaken_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weaken_covers

#chain_step Bad : NetC => NetBad
  kind modify_action
  state_map s => { inNet := s.inNet, sent := s.sent, got := s.got }
  coupled_by [net_sent]
  action_map
    Send m => Send m
    Recv => Recv

/-- info: 'Bad.simulation' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bad.simulation
