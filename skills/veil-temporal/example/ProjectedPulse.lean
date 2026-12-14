import Veil

/-!
A fairness property of a projection, proved without a rank. The projected
counter `level` moves by one or stutters, and weak fairness of `pulse` makes it
move infinitely often. Two one-step facts relate `pulse` to the projected step;
weak fairness of `pulse` and `tmap` carry them to the projected fairness.
-/

veil module ProjectedPulse
individual level : Nat
individual samples : Nat
#gen_state
after_init { level := 0; samples := 0 }
action pulse { level := level + 1 }
action sample { samples := samples + 1 }

-- Observe the abstract counter in either endpoint of a concrete step.
set_option hygiene false in
local macro "viewOf" st:term:max : term =>
  `((χ_rep State.Label.level).get (getFrom $st : State χ).level)

temporal (only := verify) [displaySpec] 𝒲ℱ pulse →
  ⌜ level = 0 ⌝ ∧
  □ ⟨ fun s t => viewOf t = viewOf s + 1 ∨ viewOf t = viewOf s ⟩ ∧
  ((◇ □ Enabled (fun s t => viewOf t = viewOf s + 1)) →
    □ ◇ ⟨ fun s t => viewOf t = viewOf s + 1 ⟩)

#gen_spec

set_option veil.smt.trust false in
prove_temporal_by [displaySpec]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tsplit_ands
    · tclear * - hInit
      unveil_temporal
      grind
    · tclear * - hNext
      tmonotone
      unveil_temporal
      grind
    -- `pulse` is always enabled, so it is taken infinitely often, and each
    -- `pulse` step is a step of the projection
    · trintro -
      thave hEnabled : □ Enabled pulse by
        tclear * -
        tmonotone
        unveil_temporal
      thave hProjects : □ (⟨ pulse ⟩ → ⟨ fun s t => viewOf t = viewOf s + 1 ⟩) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      trewrite [Lentil.wf_as_implies] at hFair
      thave hPulses : □ ◇ ⟨ pulse ⟩ by
        tapply hFair
        tapply Lentil.now_weaken_to_eventually
        tassumption
      tmap hPulses using hProjects
      tassumption

run_meta do
  for axiomName in ← Lean.collectAxioms ``displaySpec._proof do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "unexpected axiom in displaySpec._proof: {axiomName}"

end ProjectedPulse
