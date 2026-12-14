import Veil

/-!
# Composition of a refinement chain

A chain of model versions V0 … Vn is a proof of V0's safety when:
- the last version has an inductive invariant (its certificate);
- each step links two consecutive versions.

This file states the links and proves that they compose. It works on Veil's own
`RelationalTransitionSystem` (the one every Veil module assembles, with the action and its
parameters as the label), and on Veil's `Invariant`, whose convention it follows: the assumptions
are part of `reachable`, so an invariant is a predicate on reachable states, with no separate
assumptions premise.

Two kinds of link:
- **`Simulation`**: a functional state map `α` and theory map `tm`, a coupling invariant `J` on
  the concrete side, and the obligations (assumptions, init, and each labelled step maps to a step
  or a stutter). `abstract_type`, `delete_field` and `modify_action` steps are simulations.
  `sim_covers` proves that a simulation whose `J` is an invariant of the concrete system on its own
  gives a covering.
- **A ghost step** (`ghost_covers`): the version with ghost state covers the one without, by
  erasure, from per-step obligations that hold for every ghost value. It is proved like the rest:
  a chain has no trusted link.

`Covers` composes (`Covers.trans`) and transports an invariant back (`Covers.transport`). The final
theorem of a chain is a sequence of `Covers.trans`, ended by `Covers.transport`.
-/

namespace VeilChain
open Veil

variable {ρ σ l ρA σA lA ρB σB lB : Type}

/-- Every reachable state of `C` is related by `R` to a reachable state of `A`. -/
def Covers (C : RelationalTransitionSystem ρ σ l) (A : RelationalTransitionSystem ρA σA lA)
    (R : ρ → σ → ρA → σA → Prop) : Prop :=
  ∀ th s, C.reachable th s → ∃ th' s', A.reachable th' s' ∧ R th s th' s'

/-- Coverings compose; the relations compose. -/
theorem Covers.trans {C : RelationalTransitionSystem ρ σ l} {B : RelationalTransitionSystem ρB σB lB}
    {A : RelationalTransitionSystem ρA σA lA}
    {R₁ : ρ → σ → ρB → σB → Prop} {R₂ : ρB → σB → ρA → σA → Prop}
    (h₁ : Covers C B R₁) (h₂ : Covers B A R₂) :
    Covers C A (fun th s th'' s'' => ∃ th' s', R₁ th s th' s' ∧ R₂ th' s' th'' s'') := by
  intro th s hr
  obtain ⟨th', s', hr', hR₁⟩ := h₁ th s hr
  obtain ⟨th'', s'', hr'', hR₂⟩ := h₂ th' s' hr'
  exact ⟨th'', s'', hr'', th', s', hR₁, hR₂⟩

/-- An invariant of `A` gives one of `C` through a covering. The property obligation is the last
premise: `C`'s assumptions and `A`'s invariant at a related state imply `P`. -/
theorem Covers.transport {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {R : ρ → σ → ρA → σA → Prop} {IA : ρA → σA → Prop} {P : ρ → σ → Prop}
    (hcov : Covers C A R) (hinv : A.Invariant IA)
    (hprop : ∀ th s th' s', C.assumptions th → R th s th' s' → IA th' s' → P th s) :
    C.Invariant P := by
  intro th s hr
  obtain ⟨th', s', hr', hR⟩ := hcov th s hr
  exact hprop th s th' s' (C.reachable_assumptions th s hr) hR (hinv th' s' hr')

/-- A covering may be strengthened by an invariant of `C` (a proved coupling set). -/
theorem Covers.with_invariant {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {R : ρ → σ → ρA → σA → Prop} {J : ρ → σ → Prop} (hcov : Covers C A R) (hJ : C.Invariant J) :
    Covers C A (fun th s th' s' => R th s th' s' ∧ J th s) := by
  intro th s hr
  obtain ⟨th', s', hr', hR⟩ := hcov th s hr
  exact ⟨th', s', hr', hR, hJ th s hr⟩

/-- Every system covers itself by the identity (the first link of a chain). -/
theorem Covers.refl (C : RelationalTransitionSystem ρ σ l) :
    Covers C C (fun th s th' s' => th' = th ∧ s' = s) :=
  fun th s hr => ⟨th, s, hr, rfl, rfl⟩

/-- A forward simulation from `C` to `A` under the coupling invariant `J`: theory map `tm`, state
map `α`. Each obligation is one field. `step` is per label (an action and its parameters), and
allows a stutter: the abstract state unchanged. -/
structure Simulation (C : RelationalTransitionSystem ρ σ l) (A : RelationalTransitionSystem ρA σA lA)
    (tm : ρ → ρA) (α : ρ → σ → σA) (J : ρ → σ → Prop) : Prop where
  assumptions : ∀ th, C.assumptions th → A.assumptions (tm th)
  init : ∀ th s, C.assumptions th → C.init th s → A.init (tm th) (α th s)
  step : ∀ th s lbl s', C.assumptions th → J th s → C.tr th s lbl s' →
    A.next (tm th) (α th s) (α th s') ∨ α th s = α th s'

/-- A simulation whose coupling `J` is an invariant of `C` (proved on its own, by its own
certificate) gives a covering by the maps, with `J` at the concrete state. -/
theorem sim_covers {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {tm : ρ → ρA} {α : ρ → σ → σA} {J : ρ → σ → Prop}
    (hsim : Simulation C A tm α J) (hJ : C.Invariant J) :
    Covers C A (fun th s th' s' => th' = tm th ∧ s' = α th s ∧ J th s) := by
  intro th s hr
  refine ⟨tm th, α th s, ?_, rfl, rfl, hJ th s hr⟩
  induction hr with
  | init s ha hi => exact .init _ (hsim.assumptions th ha) (hsim.init th s ha hi)
  | step s₀ s₁ hr₀ hn ih =>
    obtain ⟨lbl, htr⟩ := hn
    rcases hsim.step th s₀ lbl s₁ (C.reachable_assumptions th s₀ hr₀) (hJ th s₀ hr₀) htr with h | h
    · exact .step _ _ ih h
    · exact h ▸ ih

/-- An `add_ghost` step, proved: `A` is `C` with ghost state, `erase` forgets it (and `thErase` the
ghost symbols of the theory). If every theory of `C` extends to one of `A` (the ghost assumptions'
instance), every initial state of `C` is the erasure of an initial state of `A`, and every step of
`C` from an erased state is the erasure of a step of `A` (the ghost updates are total, and no guard
or original update reads ghost state), then every reachable state of `C` is the erasure of a
reachable state of `A`. The step premise is stated for every `A` state, so it needs no invariant. -/
theorem ghost_covers {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    (thErase : ρA → ρ) (erase : σA → σ)
    (htheory : ∀ th, C.assumptions th → ∃ th', thErase th' = th ∧ A.assumptions th')
    (hinit : ∀ th' s, A.assumptions th' → C.init (thErase th') s → ∃ sA, erase sA = s ∧ A.init th' sA)
    (hstep : ∀ th' sA lbl s', A.assumptions th' → C.tr (thErase th') (erase sA) lbl s' →
      ∃ sA', erase sA' = s' ∧ A.next th' sA sA') :
    Covers C A (fun th s th' sA => thErase th' = th ∧ erase sA = s) := by
  intro th s hr
  obtain ⟨th', hth, ha'⟩ := htheory th (C.reachable_assumptions th s hr)
  subst hth
  suffices ∃ sA, A.reachable th' sA ∧ erase sA = s by
    obtain ⟨sA, hrA, he⟩ := this
    exact ⟨th', sA, hrA, rfl, he⟩
  induction hr with
  | init s _ hi =>
    obtain ⟨sA, he, hiA⟩ := hinit th' s ha' hi
    exact ⟨sA, .init _ ha' hiA, he⟩
  | step s s₁ _ hn ih =>
    obtain ⟨sA, hrA, he⟩ := ih
    obtain ⟨lbl, htr⟩ := hn
    rw [← he] at htr
    obtain ⟨sA', he', hnA⟩ := hstep th' sA lbl s₁ ha' htr
    exact ⟨sA', .step _ _ hrA hnA, he'⟩

/-- An invariant implies a weaker one (`P` to `Q` under the assumptions). -/
theorem invariant_weaken {C : RelationalTransitionSystem ρ σ l} {P Q : ρ → σ → Prop}
    (h : C.Invariant P) (hpq : ∀ th s, C.assumptions th → P th s → Q th s) : C.Invariant Q :=
  fun th s hr => hpq th s (C.reachable_assumptions th s hr) (h th s hr)

/-- An empty coupling property holds in any system. -/
theorem true_invariant (C : RelationalTransitionSystem ρ σ l) : C.Invariant (fun _ _ => True) :=
  fun _ _ _ => True.intro

/-- Two invariants hold together. -/
theorem invariant_and {C : RelationalTransitionSystem ρ σ l} {P Q : ρ → σ → Prop}
    (hP : C.Invariant P) (hQ : C.Invariant Q) : C.Invariant (fun th s => P th s ∧ Q th s) :=
  fun th s hr => ⟨hP th s hr, hQ th s hr⟩

/-- A coupling batch on top of proved ones: `Q`, true initially and preserved by every step from a
state where it and the invariant `I` (the earlier batches) hold, is an invariant together with `I`. -/
theorem invariant_of_relative {C : RelationalTransitionSystem ρ σ l} {I Q : ρ → σ → Prop}
    (hI : C.Invariant I)
    (hinit : ∀ th s, C.assumptions th → C.init th s → Q th s)
    (hstep : ∀ th s lbl s', C.assumptions th → Q th s → I th s → C.tr th s lbl s' → Q th s') :
    C.Invariant (fun th s => Q th s ∧ I th s) := by
  intro th s h
  refine ⟨?_, hI th s h⟩
  induction h with
  | init s has hs => exact hinit th s has hs
  | step s s' hr hn ih =>
    obtain ⟨lbl, htr⟩ := hn
    exact hstep th s lbl s' (C.reachable_assumptions th s hr) ih (hI th s hr) htr

/-- A simulation step carries an invariant back: `A`'s invariant at the mapped state, with the
coupling, is an invariant of `C`. The final theorem of a chain is a sequence of these (one per
step, from the certificate on the last version back to the first), so that no composed relation
is unpacked. -/
theorem sim_pullback {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {tm : ρ → ρA} {α : ρ → σ → σA} {J : ρ → σ → Prop} {IA : ρA → σA → Prop}
    (hsim : Simulation C A tm α J) (hJ : C.Invariant J) (hI : A.Invariant IA) :
    C.Invariant (fun th s => IA (tm th) (α th s) ∧ J th s) :=
  (sim_covers hsim hJ).transport hI fun _ _ _ _ _ h hIA => by
    obtain ⟨rfl, rfl, hJs⟩ := h
    exact ⟨hIA, hJs⟩

/-- A ghost step carries an invariant back: some ghost extension of the state satisfies it. -/
theorem ghost_pullback {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {thErase : ρA → ρ} {erase : σA → σ} {IA : ρA → σA → Prop}
    (hcov : Covers C A (fun th s th' sA => thErase th' = th ∧ erase sA = s)) (hI : A.Invariant IA) :
    C.Invariant (fun th s => ∃ th' sA, thErase th' = th ∧ erase sA = s ∧ IA th' sA) :=
  hcov.transport hI fun _ _ th' sA _ h hIA => ⟨th', sA, h.1, h.2, hIA⟩

/-! ## Trusted clauses

A target may have `trusted invariant`s `T`: its VCs assume them (Veil's `Invariants` conjoins them)
and prove only the checked clauses, so what a direct proof gives is "if `T` holds on every reachable
state, the checked clauses do". A chain gives the same: every version keeps `T` verbatim (and the
fields it reads), each step proves that its maps carry `T` (`T th s → T' (tm th) (α th s)`), and the
links compose on the systems restricted to `T`: `restrict C T` takes only the runs whose states all
satisfy `T`. The head's certificate holds on its restricted system (its VCs assume `T` in the
pre-state; the restriction gives it at both ends), the pullbacks carry it back as they do without
`T`, and at version 0 the hypothesis that `T` holds on every reachable state makes every reachable
state a reachable state of the restricted system (`invariant_of_restrict`). -/

/-- `C` restricted to the states satisfying `T`: initial states and both ends of each step satisfy `T`. -/
def restrict (C : RelationalTransitionSystem ρ σ l) (T : ρ → σ → Prop) : RelationalTransitionSystem ρ σ l where
  assumptions := C.assumptions
  init th s := C.init th s ∧ T th s
  tr th s lbl s' := C.tr th s lbl s' ∧ T th s ∧ T th s'

theorem reachable_of_restrict {C : RelationalTransitionSystem ρ σ l} {T : ρ → σ → Prop} {th : ρ} {s : σ}
    (h : (restrict C T).reachable th s) : C.reachable th s := by
  induction h with
  | init s ha hi => exact .init s ha hi.1
  | step s s' _ hn ih =>
    obtain ⟨lbl, htr, -, -⟩ := hn
    exact .step s s' ih ⟨lbl, htr⟩

/-- An invariant of `C` is one of `C` restricted (a coupling set, proved on its own). -/
theorem invariant_restrict {C : RelationalTransitionSystem ρ σ l} {T J : ρ → σ → Prop} (hJ : C.Invariant J) :
    (restrict C T).Invariant J :=
  fun th s hr => hJ th s (reachable_of_restrict hr)

/-- With `T` on every reachable state of `C`, every reachable state of `C` is one of `C` restricted to
`T`: the run that reaches it has `T` at each of its states. -/
theorem reachable_restrict_of_invariant {C : RelationalTransitionSystem ρ σ l} {T : ρ → σ → Prop}
    (hT : ∀ th s, C.reachable th s → T th s) {th : ρ} {s : σ} (hr : C.reachable th s) :
    (restrict C T).reachable th s := by
  induction hr with
  | init s ha hi => exact .init s ha ⟨hi, hT th s (.init s ha hi)⟩
  | step s₀ s₁ hr₀ hn ih =>
    obtain ⟨lbl, htr⟩ := hn
    exact .step s₀ s₁ ih ⟨lbl, htr, hT th s₀ hr₀, hT th s₁ (.step s₀ s₁ hr₀ ⟨lbl, htr⟩)⟩

/-- So, with `T` on every reachable state of `C`, an invariant of the restricted system is one of `C`. -/
theorem invariant_of_restrict {C : RelationalTransitionSystem ρ σ l} {T P : ρ → σ → Prop}
    (hT : ∀ th s, C.reachable th s → T th s) (h : (restrict C T).Invariant P) : C.Invariant P :=
  fun th s hr => h th s (reachable_restrict_of_invariant hT hr)

/-- The assumptions and `T` at every reachable state of the restricted system. -/
theorem restrict_reachable {C : RelationalTransitionSystem ρ σ l} {T : ρ → σ → Prop} {th : ρ} {s : σ}
    (h : (restrict C T).reachable th s) : T th s := by
  cases h with
  | init _ _ hi => exact hi.2
  | step _ _ _ hn => obtain ⟨_, _, _, h⟩ := hn; exact h

/-- Weaken an invariant on a restricted system using the restriction at the reached state. -/
theorem invariant_weaken_restrict {C : RelationalTransitionSystem ρ σ l} {T P Q : ρ → σ → Prop}
    (h : (restrict C T).Invariant P) (hpq : ∀ th s, C.assumptions th → T th s → P th s → Q th s) :
    (restrict C T).Invariant Q :=
  fun th s hr => hpq th s ((restrict C T).reachable_assumptions th s hr) (restrict_reachable hr) (h th s hr)

/-- A simulation whose maps carry `T` to `T'` is one between the restricted systems. -/
theorem Simulation.restrict {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {tm : ρ → ρA} {α : ρ → σ → σA} {J : ρ → σ → Prop} {T : ρ → σ → Prop} {T' : ρA → σA → Prop}
    (hsim : Simulation C A tm α J) (hmap : ∀ th s, C.assumptions th → T th s → T' (tm th) (α th s)) :
    Simulation (VeilChain.restrict C T) (VeilChain.restrict A T') tm α J where
  assumptions := hsim.assumptions
  init th s ha hi := ⟨hsim.init th s ha hi.1, hmap th s ha hi.2⟩
  step th s lbl s' ha hJ htr := by
    obtain ⟨htr, hT, hT'⟩ := htr
    rcases hsim.step th s lbl s' ha hJ htr with ⟨lbl', h⟩ | h
    · exact Or.inl ⟨lbl', h, hmap th s ha hT, hmap th s' ha hT'⟩
    · exact Or.inr h

/-- A ghost step's covering of the restricted systems, from its obligations (`ghost_covers`'s premises)
and that `T` of an erased state gives `T'` of the ghost state. -/
theorem ghost_covers_restrict {C : RelationalTransitionSystem ρ σ l} {A : RelationalTransitionSystem ρA σA lA}
    {T : ρ → σ → Prop} {T' : ρA → σA → Prop} (thErase : ρA → ρ) (erase : σA → σ)
    (htheory : ∀ th, C.assumptions th → ∃ th', thErase th' = th ∧ A.assumptions th')
    (hinit : ∀ th' s, A.assumptions th' → C.init (thErase th') s → ∃ sA, erase sA = s ∧ A.init th' sA)
    (hstep : ∀ th' sA lbl s', A.assumptions th' → C.tr (thErase th') (erase sA) lbl s' →
      ∃ sA', erase sA' = s' ∧ A.next th' sA sA')
    (hmap : ∀ th' sA, A.assumptions th' → T (thErase th') (erase sA) → T' th' sA) :
    Covers (restrict C T) (restrict A T') (fun th s th' sA => thErase th' = th ∧ erase sA = s) :=
  ghost_covers (C := restrict C T) (A := restrict A T') thErase erase htheory
    (fun th' s ha hi => by
      obtain ⟨sA, he, hiA⟩ := hinit th' s ha hi.1
      exact ⟨sA, he, hiA, hmap th' sA ha (he ▸ hi.2)⟩)
    (fun th' sA lbl s' ha htr => by
      obtain ⟨htr, hT, hT'⟩ := htr
      obtain ⟨sA', he, lbl', hA⟩ := hstep th' sA lbl s' ha htr
      exact ⟨sA', he, lbl', hA, hmap th' sA ha hT, hmap th' sA' ha (he ▸ hT')⟩)

end VeilChain
