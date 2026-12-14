import Veil

/-!
Fairness of a group of actions. Two handlers can clear `pending`, and `flag`
decides which one is enabled. `switchBranch` can flip `flag` at any time.

Weak fairness of each handler alone does not make `pending` clear: a run that
keeps switching enables each handler only at every other step. Weak fairness of
the group `leftClear ∨ rightClear` does. WF1 proves it with the group as its
fair action, and `unveil_temporal_wp` turns each obligation about the group into
obligations about its members.
-/

veil module GroupProgress

individual pending : Bool
individual flag : Bool

after_init {
  pending := true
  flag := true
}

action leftClear {
  require pending ∧ flag
  pending := false
}

action rightClear {
  require pending ∧ ¬flag
  pending := false
}

action switchBranch { flag := !flag }

temporal (only := verify) [progress]
  𝒲ℱ (leftClear ∨ rightClear) → ⌜ pending ⌝ ↝ ⌜ ¬ pending ⌝

#gen_spec

set_option veil.smt.trust false in
prove_temporal_by [progress]
  tclear hInit hInv
  tintro hFair
  -- WF1 with the group as the fair action. Its obligations:
  -- (1) a step from `pending` stays at `pending` or clears it;
  -- (2) a step of the group from `pending` clears it, one goal per handler;
  -- (3) at `pending`, the group is enabled, through one of its handlers.
  trevert hNext hFair
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal_wp
  all_goals grind

run_meta do
  for axiomName in ← Lean.collectAxioms ``progress._proof do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "unexpected axiom in progress._proof: {axiomName}"

end GroupProgress
