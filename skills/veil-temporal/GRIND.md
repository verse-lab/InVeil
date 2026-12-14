# `grind` on unveiled goals

What `grind` does by itself on the goals that `unveil_temporal` leaves, where
it stops, and what to do then.

## Quick reference

| What you see | Where to look |
|---|---|
| `grind` failed, cause unknown | [Read the failure](#read-the-failure) |
| `(splits := …)`, or `grind` is slow on the goals of a step | [Many actions](#many-actions) |
| `(gen := …)`, `(instances := …)`, or `` `simp` failed: maximum number of steps `` | [Clauses that keep producing terms](#clauses-that-keep-producing-terms) |
| `(no threshold reached)`, and the needed fact is an implication | [Undecided premises](#undecided-premises) |
| A goal needs one case per enum value | [Enum cases](#enum-cases) |
| `grind` does not fill a target `∃ d, …` | [Witnesses](#witnesses) |
| `unsolved goals` after `unveil_temporal; grind` | [Habits](#habits) |

## Read the failure

InVeil runs `grind` without its report. To see why one goal failed, probe:

```lean
all_goals try grind
on_goal 1 => grind +verbose   -- the first goal that plain `grind` left open
all_goals sorry
```

The reply then names the thresholds that `grind` reached, or says
`(no threshold reached)`: a fact is missing, or a premise was never decided.

**IMPORTANT**: Ask for one report at a time; many at once are cut and lose the thresholds.

Remove the probe afterwards, and do not leave `grind` inside `try` or
`first | simp_all [...] | grind`.

## What `grind` does by itself

- It knows that different enum values differ. Do not prove or pass
  distinctness facts, and do not use `grind only`, which drops Veil's triggers.
  `simp` does not know it.
- It splits `if x = p then … else …` updates when needed, so no `by_cases` on
  the acting process.
- It finds the enabled member of a group, and its parameter. Do not select it
  with `Or.inr` or `tright`.
- `grind [rank]` unfolds a rank `def`.

## Where `grind` stops

### Many actions

`⟨ NextStep ⟩` unveils to one disjunct per action, and `grind` makes at most 9
case splits per branch. Each disjunct also carries the frame of the fields that
its action leaves unchanged. Unveil with `unveil_temporal_wp` instead
([A step](SKILL.md#prove-the-state-and-one-step-facts)): it makes one goal per
action, without the frame. Otherwise split the step first,
`rcases hNext with h | h | …` and `all_goals grind`, or raise the budget,
`grind (splits := n)` with `n` above the number of actions.

### Clauses that keep producing terms

A clause `∀ x y, …` whose instances create new terms, such as `owner x`, is
instantiated again and again until a bound stops `grind`. Give the instances
the step needs and clear the clause. If an instance depends on the acting
process, split the step first and name that parameter alike in every
alternative:

```lean
rcases hNext with ⟨p, h⟩ | ⟨p, m, h⟩ | …
all_goals (have i0 := h_inv Q p; clear h_inv; grind)
```

### Undecided premises

`grind` does not case split on a non-arithmetic premise of an implication, as
in `¬ pc q = a ∧ ¬ pc q = b → P`. Try `grind +splitImp`.

### Enum cases

`grind` does not split a variable of an enum type. Expand quantifiers over the
enum with the generated lemmas, then call `grind`:

```lean
simp -failIfUnchanged only [ctl_EnumClass.forall_ctl, ctl_EnumClass.exists_ctl] at *
```

For one term, use `ctl_EnumClass.complete x : x = v₁ ∨ … ∨ x = vₙ`: with a
variable, `rcases ctl_EnumClass.complete x with h|h|… <;> subst h`; with a
field, `have := ctl_EnumClass.complete (pc p)` before `grind`. Write
`-failIfUnchanged` rather than `try simp only`, which skips a misspelled lemma
name silently.

### Witnesses

- For a stage that is a tuple of fields, write
  `simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *` before `grind`.
- `grind` does not invent a function or predicate witness. Give it with
  `refine ⟨fun q => …, ?_⟩`.

### Orders

`grind` reads `d < m` but not `WellFoundedRelation.rel d m`. Give the order as
`show WellFounded (· < ·) from Nat.lt_wfRel.wf`, or for a rank `r`,
`show WellFounded (fun d c => r d < r c) from InvImage.wf r Nat.lt_wfRel.wf`.

## Habits

- `unveil_temporal` can leave several goals (per group member, per conjunct),
  and `unveil_temporal_wp` one per action. Close them with `all_goals grind`.
- Do not use `veil_solve_temporal` or `smt [...]` here: they can fail under
  `veil.smt.trust false`.
- Avoid broad `simp ... at *` and `split_ifs at *` inside a `thave`.
- With `hj : j = q`, `subst j` replaces `j` by `q`; `subst hj` eliminates `q`.
- Before `simp_all`, clear completeness facts and equations
  `x = if … then … else x`: with them, it hits the maximum recursion depth.
