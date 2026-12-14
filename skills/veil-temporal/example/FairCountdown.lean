import Veil

/-!
A small liveness example for InVeil's temporal-proof skill. The counter can
stutter, but weak fairness of `tick` makes it reach zero.

The proof has the skill's two layers. In proof mode, `leads_to_lattice` reduces
the progress from any value of the counter to one stage per value, and WF1 proves
each positive stage from weak fairness of `tick`. WF1 leaves one-step obligations,
which `unveil_temporal_wp` turns into ordinary Lean goals. The progress holds on every
suffix of the run, so it does not use `hInit`; the initial value comes in at the end.
-/

veil module FairCountdown

individual counter : Nat

after_init {
  counter := 3
}

action tick {
  require counter > 0
  counter := counter - 1
}

action idle {
  counter := counter
}

temporal (only := verify) [finishes] 𝒲ℱ tick → ◇ ⌜ counter = 0 ⌝

#gen_spec

set_option veil.smt.trust false in
prove_temporal_by [finishes]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    -- From every value of the counter, the run reaches zero
    thave hProgress : ∀ m : Nat, ⌜ counter = m ⌝ ↝ ⌜ counter = 0 ⌝ by
      tclear hInit hInv
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro m
      by_cases hm : m = 0
      -- The counter is zero already
      · subst m
        tclear * -
        tmonotone   -- `tmonotone` can recognize `↝`
        tintro hZero
        tapply Lentil.now_weaken_to_eventually
        tleft
        tassumption
      -- A step keeps the counter at `m` or lowers it, `tick` lowers it, and `tick` is enabled
      · trevert hNext hFair
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal_wp
        all_goals grind
    -- The run starts at 3: apply the progress at the first position
    thave hStart : ⌜ counter = 3 ⌝ by
      tclear * - hInit
      unveil_temporal
      grind
    tspecialize hProgress 3
    treplace hProgress := Lentil.always_weaken hProgress
    tapply hProgress hStart

run_meta do
  for axiomName in ← Lean.collectAxioms ``finishes._proof do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "unexpected axiom in finishes._proof: {axiomName}"

end FairCountdown
