# Temporal rules

Which Lentil rule proves a goal, how to apply it, and what it leaves. All of
these rules are in the pinned Lentil library, so do not prove one again as a
lemma of your own. `tapply` takes a rule followed by hypotheses for its
premises, in order. Premises left out at the end become goals.

## Quick reference

| Goal | Rule |
|---|---|
| A fact about the initial state | none: `unveil_temporal` with `hInit` |
| A fact about one state or one step | none: [`unveil_temporal`, or `unveil_temporal_wp` for a step](SKILL.md#prove-the-state-and-one-step-facts) |
| `P ↝ Q`, with a fair action or group | [WF1 or SF1](#one-fair-action) |
| `P ↝ R`, through a stage `Q` | [`leads_to_trans`](#leads-to-rules) |
| `∀ m, F m ↝ G`, along a decreasing rank | [`leads_to_lattice`](#well-founded-descent) |
| `P ↝ G`, from the stages `∀ m, F m ↝ G` | [`leads_to_conseq_lhs`, then `leads_to_exists_lhs'`](#from-the-stages-to-one-goal) |
| A leads-to from `⇒`, from other leads-to facts, or with `∃`, `∨` or `⌞ φ ⌟` on its left | [Leads-to rules](#leads-to-rules) |
| `◇ ⌜ done ⌝`, or a leads-to at the first position | [`always_weaken`](#the-first-position) |
| `□ P`, by induction over the run | [`always_induction`](#induction) |
| A fairness premise written out | [`wf_as_implies`, `sf_as_implies`](#fairness-written-out) |
| A hypothesis `∀ x, □ p x`, or `◇ ∃ x, p x` | [`always_forall`, `eventually_exists`](#quantifiers) |
| No rule fits | [Derive a temporal lemma](SKILL.md#derive-a-temporal-lemma-when-no-rule-fits) |

## One fair action

`Lentil.wf1_original'` proves `□ ⟨next⟩ → 𝒲ℱ a → (P ↝ Q)` from three
obligations:

1. `P ∧ ⟨next⟩ ⇒ ◯ (P ∨ Q)`: a step from `P` stays in `P` or reaches `Q`.
2. `P ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ Q`: a step of `a` from `P` reaches `Q`.
3. `P ⇒ Enabled a`: `a` is enabled at `P`.

Each obligation is about one step, so it usually closes with
`unveil_temporal_wp` and `grind`:

```lean
trevert hNext hFair
tapply Lentil.wf1_original'
tsplit_ands
all_goals tmonotone
all_goals unveil_temporal_wp
all_goals grind
```

`unveil_temporal_wp` makes the goals of the first two obligations cheaper for
`grind` ([A step](SKILL.md#prove-the-state-and-one-step-facts)). On the third,
which has no step, it unveils as `unveil_temporal` does. When `grind` fails on
one of these goals, see [GRIND.md](GRIND.md).

When the premise gives fairness for each process, as
`hFair : ∀ p, 𝒲ℱ (a p) ∧ 𝒲ℱ (b p)`, take out the facts that the stages use with
`tobtain ⟨ha, hb⟩ := hFair v`, once per value. Unlike `tspecialize`, `tobtain`
keeps `hFair`.

`Lentil.sf1_original'` has the same shape, except for its third obligation,
`□ P ⇒ ◇ Enabled a`: while `P` lasts, `a` is enabled at some later position.
It suits an action whose guard comes and goes. To prove it, `tadvance` on a
hypothesis `◇ …` moves to a position where the guard holds.

## Well-founded descent

`Lentil.leads_to_lattice` proves `∀ m, F m ↝ G` from one leads-to per stage
`F m`, given a proof that the order on stages is well-founded. Each stage must
reach the target `G` or a strictly smaller stage. FairCountdown has the
complete proof:

```lean
thave hProgress : ∀ m : Nat, ⌜ counter = m ⌝ ↝ ⌜ counter = 0 ⌝ by
  tclear hInit hInv
  tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
  tintro m
  -- ⌜ counter = m ⌝ ↝ (⌜ counter = 0 ⌝ ∨ ∃ d, ⌞ d < m ⌟ ∧ ⌜ counter = d ⌝)
  …
```

- The `show` keeps the order as `d < m` in the stages. With plain
  `Nat.lt_wfRel.wf`, it appears as `WellFoundedRelation.rel d m`, which `grind`
  does not read.
- For stages of another type, such as a pair of control points, order them by
  a rank `r` into `Nat`:
  `show WellFounded (fun d c => r d < r c) from InvImage.wf r Nat.lt_wfRel.wf`.
- Give WF1 or SF1 the whole right side of a stage as its target, here
  `⌜ counter = 0 ⌝ ∨ ∃ d, ⌞ d < m ⌟ ∧ ⌜ counter = d ⌝`. A target such as
  `⌜ counter < m ⌝` needs one more consequence step per stage.
- When the stage is a tuple of fields, `grind` needs help to find `d`: see
  [Witnesses](GRIND.md#witnesses).
- Prove a stage directly when it already implies the target, or when the rank
  never takes its value. FairCountdown proves `m = 0` this way, with
  `Lentil.now_weaken_to_eventually`. Prove every other stage with WF1 or SF1.
- Write a rank of several fields as a `def` over the fields it reads, as in
  `⌜ rank (ctl p) (buf p) = m ⌝`. After `unveil_temporal`, `grind [rank]`
  unfolds it. [Share definitions and lemmas](SKILL.md#share-definitions-and-lemmas)
  says where the `def` goes.

## From the stages to one goal

`leads_to_lattice` gives `hLat : ∀ m, F m ↝ G`. FairCountdown uses it at the
first position only, where `hInit` gives the stage. A goal `P ↝ G` needs it at
every position. Show that every `P` state is in some stage, then eliminate the
stage value:

```lean
-- hLat : ∀ m : Nat, ⌜ rank … = m ⌝ ↝ ⌜ G ⌝
thave hCover : ⌜ P ⌝ ⇒ ∃ m : Nat, ⌜ rank … = m ⌝ by
  tclear * -
  tmonotone
  unveil_temporal
  exact ⟨_, rfl⟩
tapply Lentil.leads_to_conseq_lhs hCover
tapply Lentil.leads_to_exists_lhs' hLat
```

The first `tapply` leaves `(∃ m : Nat, ⌜ rank … = m ⌝) ↝ ⌜ G ⌝`. The second
proves it from `hLat`, one leads-to per value of `m`. The same two steps
eliminate any value that a `∀` fixes in front of a leads-to. For example,
suppose that the fair group to use belongs to the process that a field `owner`
names. Prove `∀ x, ⌜ P ∧ owner = x ⌝ ↝ ⌜ Q ⌝` with the fairness of process
`x`, then eliminate `x` with `⌜ P ⌝ ⇒ ∃ x, ⌜ P ∧ owner = x ⌝`.

## Leads-to rules

| Goal | Hypotheses | Tactic |
|---|---|---|
| `p ↝ q` | `h : p ⇒ q` | `tapply Lentil.leads_to_of_always_implies h` |
| `p ↝ r` | `h₁ : p ↝ q`, `h₂ : q ↝ r` | `tapply Lentil.leads_to_trans h₁ h₂` |
| `p' ↝ q` | `hl : p' ⇒ p`, `h : p ↝ q` | `tapply Lentil.leads_to_conseq_lhs hl h` |
| `p ↝ q'` | `hr : q ⇒ q'`, `h : p ↝ q` | `tapply Lentil.leads_to_conseq_rhs hr h` |
| `p' ↝ q'` | `hl : p' ⇒ p`, `hr : q ⇒ q'`, `h : p ↝ q` | `tapply Lentil.leads_to_conseq hl hr h` |
| `p ↝ q` | `hinv : □ inv`, `h : (p ∧ inv) ↝ q` | `tapply Lentil.leads_to_strengthen_lhs hinv h` |
| `(p ∨ q) ↝ r` | `hp : p ↝ r`, `hq : q ↝ r` | `tapply Lentil.leads_to_or_lhs' hp hq` |
| `(∃ x, f x) ↝ q` | `h : ∀ x, f x ↝ q` | `tapply Lentil.leads_to_exists_lhs' h` |

- Combine two rows for a case split on the precondition. With
  `hsplit : p ⇒ (r ∨ s)`, `tapply Lentil.leads_to_conseq_lhs hsplit` leaves
  `(r ∨ s) ↝ q`, and `tapply Lentil.leads_to_or_lhs' hr hs` closes it.
- A pure fact in the precondition becomes a Lean hypothesis.
  `trewrite [← Lentil.leads_to_pure_and_lhs]` turns `(⌞ φ ⌟ ∧ p) ↝ q` into
  `⌞ φ ⌟ → (p ↝ q)`, and `tintro hφ` then gives `hφ : φ`.

Lentil's reference (typically `.lake/packages/lentil/docs/Lentil-reference.md`)
lists these rules in its section *Leads-to rules*.

## The first position

A leads-to holds at every position of the run. To use `h : P ↝ Q` at the first
one, as at the end of FairCountdown, write
`treplace h := Lentil.always_weaken h`, then `tapply h hStart` with
`hStart : P` from `hInit`. Without `hStart`, `tapply h` leaves `P` as a goal;
prove it from `hInit`. An eventuality from the start of the run, such as
`◇ ⌜ done ⌝`, follows this way.

## Induction

`trewrite [Lentil.always_induction]` turns a goal `□ P` into
`P ∧ □ (P → ◯ P)`. After `tsplit_ands`, prove the initial case from `hInit`,
and the step case as a one-step fact with `hNext`.

## Fairness written out

A declaration may state the fairness of an action or a group in its expanded
form:

```lean
(◇ □ (Enabled a ∨ (⌜ g ⌝ ∧ (Enabled b ∨ Enabled c)))) →
  □ ◇ (⟨ a ⟩ ∨ (⌜ g ⌝ ∧ (⟨ b ⟩ ∨ ⟨ c ⟩)))
```

This is the weak fairness of the group `a ∨ ⌜ g ⌝ ∧ (b ∨ c)`. Fold it before
you apply a rule:

```lean
thave hFair : 𝒲ℱ (a ∨ (⌜ g ⌝ ∧ (b ∨ c))) by
  trewrite [Lentil.wf_as_implies]
  tsimp_action_of_pred
  tassumption
```

- `Lentil.wf_as_implies` turns `𝒲ℱ` into the expanded form, and
  `tsimp_action_of_pred` distributes `Enabled` and `⟨ · ⟩` over the group.
- `tassumption` then compares the result with the premise. Write the members,
  their parameters and their guards as the premise does, in the same order.
- If the premise is quantified, as `∀ p, …`, `tspecialize` it first.
- Fold the expanded strong fairness, `(□ ◇ …) → □ ◇ …`, into `𝒮ℱ` with
  `Lentil.sf_as_implies`.
- Do not prove a variant of WF1 or SF1 for the expanded form.

## Quantifiers

- `Lentil.always_forall` moves `∀` across `□`. For example,
  `trewrite [← Lentil.always_forall] at h` turns `h : ∀ x, □ p x` into
  `□ ∀ x, p x`, which `tmonotone` accepts.
- `Lentil.eventually_exists` moves `∃` across `◇`.
