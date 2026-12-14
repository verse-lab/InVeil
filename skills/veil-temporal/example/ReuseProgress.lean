import Veil

/-!
Reusing one progress proof for another property. A node that is not acknowledged
eventually is, and an acknowledged node has been sent (`acked N → sent N`, an
invariant). A temporal lemma transfers the first progress property to the second.
-/

/-- From `u ⇒ p` and `¬ u ↝ u` follows `¬ p ↝ p`. The lemma is generic, so its
proof stays in proof mode: `¬ p ⇒ ¬ u` by contraposition, then the consequence rule. -/
theorem transferProgress {σ : Type} (u p : Lentil.pred σ) :
    ((u ⇒ p) ∧ (¬ u ↝ u)) |-tl- (¬ p ↝ p) := by
  tstart hImplies hProgress
  thave hContra : (¬ p) ⇒ (¬ u) by
    trewrite [Lentil.always_implies, Lentil.contraposition_for_tl_implies]
    tassumption
  tapply Lentil.leads_to_conseq hContra hImplies hProgress

veil module ReuseProgress

type node
relation acked : node → Bool
relation sent : node → Bool

after_init {
  acked N := false
  sent N := false
}

action finish (n : node) {
  acked n := true
  sent n := true
}

action wait { pure () }

-- The temporal proofs assume the invariants as `hInv`; they are checked separately.
invariant [ackedSent] acked N → sent N

temporal (only := verify) [ackProgress]
  (∀ n : node, 𝒲ℱ (finish n)) → ∀ n : node, ¬ ⌜ acked n ⌝ ↝ ⌜ acked n ⌝
temporal (only := verify) [sendProgress]
  (∀ n : node, 𝒲ℱ (finish n)) → ∀ n : node, ¬ ⌜ sent n ⌝ ↝ ⌜ sent n ⌝

#gen_spec

set_option veil.smt.trust false in
prove_temporal_by [ackProgress]
  tintro hFair n
  tspecialize hFair n
  tclear * - hNext hFair
  trevert hNext hFair
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind

-- In the same Lean file, the theorem of an earlier property, `ackProgress._proof`, is in scope.
set_option veil.smt.trust false in
prove_temporal_by [sendProgress]
  set_option veil.temporal.moduleAtoms true in
    thave hAck := ackProgress._proof th hass ⟨hInit, hNext, hInv⟩
    tdsimp only [ackProgress] at hAck
    tintro hFair n
    tspecialize hAck hFair n
    thave hImplies : ⌜ acked n ⌝ ⇒ ⌜ sent n ⌝ by
      tclear * - hInv
      tmonotone
      unveil_temporal
      grind
    tapply transferProgress _ _ ⟨hImplies, hAck⟩

run_meta do
  for name in [``ackProgress._proof, ``sendProgress._proof] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom in {name}: {axiomName}"

end ReuseProgress
