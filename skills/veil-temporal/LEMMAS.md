# Temporal lemmas in lemma modules

Prove a stage of a temporal argument as a lemma in a lemma module, and apply
it in a goal's body or in another lemma.

## Quick reference

| You want to | Use |
|---|---|
| Prove a stage on its own | `veil_temporal_lemma` in a `clause` module ([Write the lemma](#write-the-lemma)) |
| Apply it | `thave_veil_temporal_lemma h := readyProgress ⟨hNext, hFair⟩` ([Apply the lemma](#apply-the-lemma)) |
| Prove a statement in another module | `prove_veil_temporal_lemma` ([Separate statement and proof](#separate-statement-and-proof)) |
| Write once a premise that several lemmas share | `veil_temporal_def` ([Name a shared premise](#name-a-shared-premise)) |
| Share a lemma that reads no field or action | a plain `theorem` in a `model` module, applied with `tapply` |

Give a stage its own lemma when:

- it is long: the lemma is checked on its own;
- it needs heavy case analysis: each lemma module has its own budget;
- several goals use it: the harness checks each goal without the others' proofs.

Keep a short argument as a local `thave`.

## Write the lemma

Submit it in a `clause` module with `add_lemma`. A `model` module comes before
`#gen_spec`. For example, in a model with a `ready` flag and a `finish` action:

```lean
veil_temporal_lemma readyProgress :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ finish) |-tl- (¬ ⌜ready⌝ ↝ ⌜ready⌝) := by
  tstart hNext hFair
  -- Apply WF1 and prove its obligations on this model.
  ...
```

- Formulas read fields and actions as a temporal property does, without
  `veil.temporal.moduleAtoms`. `⟨NextStep⟩` is the step, as in `hNext`.
- The model's parameters and the theory `th` are bound for you.
- Lean parameters come before the colon. One can have a default, as in
  `(n : Nat := 1)`.
- A lemma has no `hInit`, `hNext`, `hInv` or `hass`. Put what the stage needs
  on the left: `□ ⟨NextStep⟩`, its fairness, and the state facts it reads as
  `□ ⌜ … ⌝`. `tstart` names them in order.
- For `|-tl- Q`, write `rw [Lentil.valid_eq_true_implies]` before `tstart`.

## Apply the lemma

`thave_veil_temporal_lemma h := readyProgress ⟨hNext, hFair⟩` adds the
conclusion as `h`. It supplies the model's parameters and the theory.

- Lean arguments come first. The temporal premises come last, in the order of
  the left side: a hypothesis name, or a tuple `⟨h₁, h₂⟩` for a conjunction.
- With `advance (n : Nat := 1)`, `advance h` keeps the default. `advance 0 h`
  and `advance (n := 0) h` set it.
- In a `prove_temporal_by (abstract)` body, the lemma's `Decidable` parameters
  are classical, as in the abstract statement.

In a goal's body, `hNext` is `□ ⟨NextStep⟩`, and `tintro` names the fairness
premise. Derive a state fact from `hInv` with `thave` first, as in
[Prove the state and one-step facts](SKILL.md#prove-the-state-and-one-step-facts).
`thave_veil_temporal_lemma h := p` reuses a goal `p` whose proof is in the same
Lean file. In the harness, share such an argument as a lemma instead.

## Separate statement and proof

Without `:=`, `veil_temporal_lemma readyProgress : …` declares only
`readyProgress.ProofObligation`. Another module proves it with
`prove_veil_temporal_lemma readyProgress := by …`, in the model's scope, which
the harness restores. The checker orders modules by the names they mention.

Use this for several long stages: state them in one module, and give each
proof a module of its own. A failing proof then leaves out only its module and
those that use it.

## Name a shared premise

When several lemmas repeat a long premise, such as the fairness of every
action of a process, name it once with `veil_temporal_def`:

```lean
veil_temporal_def fair (p : proc) := 𝒲ℱ (start p ∨ work p · ∨ finish p)

veil_temporal_lemma workDone (p : proc) :
    (□ ⟨NextStep⟩ ∧ fair p) |-tl- (⌜ busy p ⌝ ↝ ⌜ ¬ busy p ⌝)
```

How formulas and tactics read the name is in the command's docstring, in
`.lake/packages/veil/Veil/Frontend/DSL/Module/Syntax.lean`.

**Write the name only in the module that declares it.** The checker compiles
each module in a section or a file of its own, and the name does not reach the
others.

- Put the definition, and the statement of every lemma that mentions it, in one
  `clause` module. Prove those lemmas there, or in modules of their own with
  `prove_veil_temporal_lemma`.
- In another module or in a goal's body, apply these lemmas with
  `thave_veil_temporal_lemma`. A hypothesis with the formula written out
  matches the premise `fair p`.
- There, `unveil_temporal` does not unfold the name. Unfold it with
  `tunfold fair at h`.
- Do not write `fair p` in a formula there. Lean reads it as an ordinary term
  and reports a type mismatch.

## Building the modules

- The checker compiles and audits each module on its own, so a module holds
  complete proofs, without `sorry`. A stage that you have not proved yet can
  stay a statement without `:=` until a later module proves it.
- Few models defer verification (`veil.deferVCGeneration`). On such a model,
  the checker reports that it does not build these modules. Prove those stages
  in the goal's body instead.
