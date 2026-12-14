import Veil
import VeilChain.Compose

/-!
# From a Veil module's VCs to `VeilChain`

A Veil action `act` has a transition relation `act.ext.tr`. Veil proves, for each action, the
equation `VeilM.toTransitionDerived act = tr` (its `derived_eq` lemma). A certificate's VC for
the action is in WP form:

    act.meetsSpecificationIfSuccessfulAssuming assu pre post

`tr_of_wp` turns it into the same specification on `tr`: from an assumed state satisfying `pre`,
every `tr` step reaches `post`.

A module's assembled `relationalTransitionSystem` has `Next` as its `tr`, and for the label of
action `a` with parameters `ps`, `Next th s (a ps) s'` is by definition
`(a.ext ps).toTransitionDerived th s s'`. So `tr_of_wp _ _ rfl vc` is the per-label step premise of
Veil's `invariant_of_inductive`, with no per-module bridge lemma.

`Transition` relates two states of one theory, so the theory is fixed along a run. Only successful
executions are steps: an action that throws makes no step (Veil's `doesNotThrow` VCs are separate
obligations).
-/

namespace VeilChain
open Veil

/-- A WP-form VC of an action is the same specification of its transition relation. -/
theorem tr_of_wp {m : Veil.Mode} {ρ σ α : Type} [Inhabited α] (act : VeilM m ρ σ α) (tr : Transition ρ σ)
    (heq : act.toTransitionDerived = tr) {assu : ρ → Prop} {pre post : SProp ρ σ}
    (h : act.meetsSpecificationIfSuccessfulAssuming assu pre post) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre post := by
  unfold VeilM.meetsSpecificationIfSuccessfulAssuming at h
  rw [← Transition.meetsSpecificationIfSuccessful_eq, VeilM.toTransitionDerived_sound, heq] at h
  exact h

/-- A transition specification, unfolded: the per-label step premise of `invariant_of_inductive`. -/
theorem triple_of_spec {ρ σ : Type} {tr : Transition ρ σ} {assu : ρ → Prop} {pre post : SProp ρ σ}
    (h : tr.meetsSpecificationIfSuccessfulAssuming assu pre post) :
    ∀ th s s', assu th ∧ pre th s → tr th s s' → post th s' :=
  fun th s s' hpre htr => h th s s' hpre htr

/-- Transport one transition fact along the action's checked defining equation. -/
theorem tr_at_of_eq {ρ σ : Type} {x y : Transition ρ σ} {th : ρ} {s s' : σ}
    (heq : x = y) (h : x th s s') : y th s s' :=
  heq ▸ h

end VeilChain
