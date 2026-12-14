# Writing hand proofs

How to write the Lean proof of a goal (or a lemma) the solver left open, for the `veil-invariant-direct` stage: the author's skill ([SKILL.md](SKILL.md), "Goal-driven checking and manual proofs") says when a goal needs one and how to export and try it.

## The proof

The body is ordinary Lean. The exported goal starts with `unveil_named`,
which turns the goal Veil generated into readable hypotheses (one per clause
in the pre-state, named `h_<clause>`; the action's arguments and guard) and a
conclusion (the clause in the post-state). Name the clauses your argument
uses: `unveil_named [c₁, c₂]` keeps only theirs, so the proof depends on no
other clause. It then survives the other clauses being added, edited or
removed, and an incremental check reuses it, without checking it again, until
its goal or one of those clauses changes. Then split cases and apply the
clauses:

```lean
theorem <the exported name> <the exported binders> : <the exported statement> := by
  unveil_named [<the clauses your argument uses>]
  by_cases h : <the condition your argument splits on>
  · exact h_<the clause that covers this case> <its arguments>
  · simp_all
```

Do not take a clause out of the invariant by position: positions move when
a clause is added or removed. When the clauses change, `export_goal` the goal
again, from any check that has it (its statement is made for the current
clauses): the body of the proof you attached for it is
carried over to the new statement, and a `try_proof` that closes replaces the
old one.

For model assumptions, use `unveil_named [c₁] (assumptions := [a₁, a₂])`
and refer to `h_a₁` and `h_a₂` by name. This gives the proof only the selected
model assumptions. If you omit the option, they stay grouped in `has`.

`unveil_named` unfolds ghost functions so the same field has one representation
in the premises and goal. To replay a proof written for folded ghost functions,
append `(fold_ghosts := true)` after the other `unveil_named` arguments.

## Checking a proof

For standalone scratch files, run `lake lean <file>` from the InVeil checkout.
Hand-written `veil_smt` and `veil_bmc` calls use ordinary quantifier
instantiation by default (`veil.smt.finiteModelFind false`). Start there when
the goal or its assumptions quantify over `Int`. Finite model finding can help
when quantifiers range over finite or uninterpreted sorts. The checker tries
`false` first and then `true`. If your own call returns `RESOURCEOUT` or
`unknown`, try `set_option veil.smt.finiteModelFind true in` immediately
before the theorem to check it with the other setting.

The audit accepts the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. With `veil.smt.trust true`, plain `veil_smt` can leave an
admission that fails this audit. Use `inveil_smt` to request a reconstructed
Lean proof, regardless of the model's trust setting.

### Tactics and library lemmas

Close small branches yourself, with one combinator. After `intro`, `cases`,
`rcases` or `split` leave a branch whose argument is a few facts in scope,
close it with a single line such as

```lean
first | omega | grind only [h₁, h₂, lemma₁] | grind | inveil_smgmt
```

The alternatives run cheap to expensive: `omega` fails fastest on arithmetic
it cannot do; `grind only [...]` with the few hypotheses, definitions and
lemmas the branch uses stays fast even when many clause hypotheses are in
scope; plain `grind` does case splits, congruence closure, linear arithmetic
and quantifier instantiation over everything in scope; `inveil_smgmt` calls
cvc5 for quantifier or Boolean reasoning over facts in scope (chaining
implications, instantiating quantified hypotheses at terms in scope,
combining Boolean conditions). Drop the alternatives that do not fit, e.g.
leave out `grind only` when you have not picked its facts. This saves the
`exact`/`omega` steps you would otherwise write out; use `exact` or `rfl`
when a matching fact or reflexivity closes the branch directly. The
`rcases … · grind` branches of `hNonincrease` in
[`../veil-temporal/example/FairCountdown.lean`](../veil-temporal/example/FairCountdown.lean)
show the shape.

With `beam_probe`, try that one finisher at each open branch and carry it into
the draft. To compare approaches (another case split, another `grind only`
fact list, a lemma), pass them all to one `beam_probe` as `tactics=[...]`, not
one probe each. Carry the finished body into `try_proof` so it is checked and
attached.

Batch light calls. Probes and `try_proof` attempts of different goals can be
sent together: send the independent ones in the same turn, or give `try_proof`
several `attempts`. The checker may queue them, which costs wall time, not
turns. Only heavy jobs (a check of any kind, a model run or search) run one at a
time.

A whole VC is a different case: `grind` on the goal as `unveil` leaves it
often fails, and a failure there says little about its branches. It can also
be very slow when a hypothesis is a big conjunction (a whole invariant, or a
state predicate with many clauses): it splits and instantiates every conjunct.
Split the goal first, and give `grind` only what the argument uses: name the
clauses and model assumptions in `unveil_named`, take other conjuncts you need
apart first (`obtain ⟨h₁, h₂, -⟩ := h`), and `clear` the hypotheses the
argument does not use. A `grind` that does not close a goal reports the goal
it was left with; `grind +verbose` also says which threshold, if any, stopped it,
and the attempt's details file has the facts it asserted. The failure is not
a reason to give up on the goal.

If a branch still needs a new witness, an auxiliary lemma, or an induction
argument, supply it first. Use `simp only [...]` to expose definitions the
solver needs. `inveil_smt` is another finisher for such branches; if SMT fails
or makes the proof noticeably slower to check, use the explicit Lean steps.

Before proving a general fact about lists, options, sets or arithmetic
yourself, look for it in Lean's library, Batteries and Mathlib (for example
with `exact?`, then replace the call by the term it suggests). Every check of
the layer, its lemma modules and hand proofs import a fixed set of Mathlib
modules (`Util.TermReduce`, `Logic.Function.Basic`, `Order.Lattice`, `Order.MinMax`,
`Data.Set.Basic`, `Data.Option.Basic`, `Data.Prod.Basic`, `Data.Nat.Basic`,
`Algebra.Order.Group.Int`, `Data.List.Basic`, `Data.List.Nodup`,
`Data.Finset.Basic`); you cannot add others.

### When a tactic gets stuck

- `unveil_named` gives the fields plain types (`ℤ`, not
  `CanonicalField [] ℤ`), so comparisons you write over them are on `ℤ`.
  If a term still shows `CanonicalField`, `omega` ignores it: write
  `(1 : ℤ) ≤ a`, or `@LE.le ℤ _ a b` when there is no literal.
- Check that the required bounds are in scope. If `omega` allows a
  negative value for a size `n`, find and instantiate the assumption or
  clause that gives `0 ≤ n`.
- Simplification can turn an already known `if` condition into `True` or
  `False`, so `split_ifs with h` may not give the comparison you expect.
  Rewrite with `ite_eq_left h` or `ite_eq_right h` using the known fact.
  If the condition is undecided, use `by_cases h : p` and rewrite each
  branch.
- If `rintro` on an equation fails with a dependent-elimination error,
  start with `intro h`. Keep the equation as a hypothesis and rewrite
  with it where needed.
- If a lemma about an `if` does not apply, or applying it fails with an
  internal error, the goal's `if`s may carry other decidability instances
  than the lemma's (one goal can mix several). Start the proof with
  `__veil_neutralize_decidable_inst at *`: every `if` then uses
  `Classical.propDecidable`, which a lemma stated under `open Classical`
  matches. Do not use it before `decide`, which cannot evaluate that
  instance.

### Sequence and set lemmas on concrete instances

For the `List` instance, `TLA.list_len` rewrites `TSeq.len l` to
`(l.length : Int)`. Use `TLA.list_nth` and `TLA.listNth_of_pos` for
one-based indexing, and `TLA.listSeq_subSeq_of_le` for an in-bounds slice.
With a lawful instance, use laws such as `TLA.LawfulTSeq.len_append`
and `TLA.LawfulTSeq.nth_subSeq`. On abstract sorts, take the corresponding
laws from the model's assumptions. For the `Finset` instance, the simp
lemmas are `TLA.finset_mem`, `TLA.finset_empty`, `TLA.finset_insert`,
`TLA.finset_remove`, `TLA.finset_inter` and `TLA.finset_card`.

### Lemmas your proofs share

When several hand proofs need the same fact, prove it once as a lemma instead
of copying it into each proof: `add_lemma(layer, kind, name, text)`. `text`
holds theorems and any helpers they share. Group related lemmas in one call because each module is one more import
for every attempt. Choose the layer by what the lemma names:

- `kind: "model"`: facts about the model's own types, functions and helper
  definitions, its private ones included (arithmetic on a counter, a property
  of an operator, splitting an `if` the model writes). They are built on the
  model without its clauses, so a clause edit never rebuilds them. They cannot
  name a clause or `Invariants`.
- `kind: "clause"`: single-state facts that name clauses (what some clauses
  together imply about one state). They are rebuilt whenever the clauses
  change, and a proof that uses one is checked again whenever any clause
  changes: keep this layer to what needs a clause's name.

State every binder explicitly, as the facts your proofs need after
`unveil_named` (the fields' values, the types and their instances). A lemma is
stated over the model's own definitions (or abstract operations with their laws
as hypotheses): it never names a clause's simplified core (`<clause>.core_simplified`,
`…_eq`), which does not exist when the library is built, and never calls
`unveil_named`, which only takes a VC goal apart. The VC proof calls
`unveil_named` and applies the lemma to the `h_<clause>` hypotheses it gives. For an
`enum` sort `ctl` with a value `v`, take `{ctl : Type} [ctl_EnumClass ctl]` as
binders and name the value plainly, `(v : ctl)`. `grind` tells two values of
`ctl` apart by itself; `simp` does not. To go through every value, use the
generated `simp only [ctl_EnumClass.forall_ctl, ctl_EnumClass.exists_ctl]`, or
`rcases ctl_EnumClass.complete x with h | h | …` for one variable. A lemma
states facts about the model. Either kind may use `def`, `abbrev`, `structure` or
`inductive` in its own namespace. For a module named `Ranks`, write

```lean
namespace InVeilLemma.Ranks
def next (n : Nat) : Nat := n + 1
end InVeilLemma.Ranks
```

Refer to the helper as `InVeilLemma.Ranks.next`. The checker refuses attributes,
instances, `private` declarations and Veil spec commands, and the module is audited
as a hand proof is. If you use SMT in a lemma, use proof reconstruction
with `inveil_smt`. A clause module may use other lemma modules, and a
model module may use other model modules (modules that would use each other
are refused); the order they are built in is worked out. A model module is
built without the clauses: a clause file that does not compile does not stop
it. It is added only once it
compiles (`added`); otherwise `errors` gives Lean's errors at their line in
`text`, and nothing changes. Every `try_proof` attempt of the layer can then
use it by name (`lemmas` lists what it imported, and any module that no longer
builds), and the full check elaborates the library before the attached
proofs. `replace_lemma(layer, name, text)` changes a module (every module that
uses it is rebuilt with it); `replace_lemma(layer, name)` removes one. A proof
records the lemmas it names: changing one makes only those proofs be checked
again. Do not state a shared fact as an invariant clause to reuse it: a clause
adds a goal to every action and to the solver's premises.
