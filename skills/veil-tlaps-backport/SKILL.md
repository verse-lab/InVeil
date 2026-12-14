---
name: veil-tlaps-backport
description: Translate a verified Veil inductive invariant back into TLA+ and prove the original TLAPS-Bench theorem with TLAPS, graded by the upstream checker — confirming the result independently of the Veil translation.
---

# TLAPS Back-Translation

A TLAPS-Bench package is a hand translation of a TLA+ module into Veil. The
pipeline has found an inductive invariant for the Veil model and the Veil
checker has verified it. That proves the *Veil* theorem. Whether it proves the
*TLA+* theorem depends on the translation being faithful, which nothing has
machine-checked.

Your job closes that gap from the other side: state the invariant in TLA+,
prove the original theorem from it with TLAPS, and let the upstream benchmark's
own checker grade the proof. If it passes, the TLA+ theorem is proved — even if
the forward translation had a bug.

This only means something if the TLA+ invariant **is the Veil invariant**. You
are not solving the TLAPS-Bench task by any means available; you are checking
one specific invariant. Keep that distinction in every decision below.

## What you may and may not change

- **Translate each Veil clause into one TLA+ definition.** Include the
  `safety` and `invariant` clauses declared in the model and every
  `invariant` in the verified clause file. Preserve each clause's formula.
- **Undo the encodings, do not reinterpret.** The package's translation notes
  (named in your prompt) say how each TLA+ variable was encoded: a sentinel as
  a value plus a flag, a sequence as a length plus a function or a `List`, a
  set as a relation or a `TLA.FinSet`, `Cardinality` as a count or a bijection, a
  PlusCal `pc` as an enum. Translate each Veil atom through that mapping back
  to the TLA+ expression it stands for. If the notes and the model disagree,
  the model is what was verified; record the disagreement in your log.
- **Type facts are the one addition.** Veil sorts carry facts for free that
  TLAPS needs stated: `x \in Nat` for a `Nat` field, `f \in [S -> T]` for a
  function, membership in an enum's string set. Add these as separate
  definitions, list each one under `types` in `tlaps/translation.json`, and say which
  Veil sort made it free. A conjunct you cannot justify that way is a
  strengthening, and is not allowed.
- **Never change the invariant to make the proof go through.** A failing obligation means either
  that your proof needs more structure, or that the Veil invariant, read back
  through the translation, is not inductive for the TLA+ spec — which points at
  a translation fault. Work hard on the first. If it is the second, stop and
  report which obligation fails and what the counterexample state would look
  like.

## The proof

The upstream module task has an `AGENT HELPERS` region and one `AGENT PROOF`
region per theorem. The checker locks everything else, including theorem
statements, and rejects `PROOF OMITTED`, new axioms, and other shortcuts.

1. In `AGENT HELPERS`, define each translated clause and type fact, then
   `IndInv == C1 /\ C2 /\ ...` — names only, no inline formulas.
2. In each target's `AGENT PROOF`, use the standard skeleton:

   ```tla
   <1>1. Init => IndInv
   <1>2. IndInv /\ [Next]_vars => IndInv'
   <1>3. IndInv => P
   <1>4. QED BY <1>1, <1>2, <1>3, PTL DEF Spec
   ```

   Use the module's own name for the variable tuple and the property.
3. Prove `<1>2` action by action: `<2>` steps per `Next` disjunct, each with an
   explicit `BY ... DEF` list of the action, `IndInv` and its components. One
   big `BY DEF` over everything is the usual reason a correct invariant fails
   to check. Split further, per conjunct of `IndInv'`, where a step is slow.
   Quantified actions (`\E p \in Proc : A(p)`) want `<3> SUFFICES ASSUME NEW
   p \in Proc, A(p) PROVE IndInv'`.
4. Helper lemmas belong in `AGENT HELPERS`, with complete proofs.

Keep the non-target proof units as supplied. Save the edited module at
`tlaps/<Module>.tla` inside the package. Beside it, write
`tlaps/translation.json` with the Veil-to-TLA+ names and the reason for each
type fact. For a Veil clause named `safe` and a TLA+ invariant
`IndInv == Safe /\ CounterType`, the mapping is:

```json
{
  "invariant": "IndInv",
  "clauses": {"safe": "Safe"},
  "types": {"CounterType": "The Veil field counter has type Nat."}
}
```

Include every verified clause and every additional type conjunct in the
actual mapping.

## Checking

```bash
inveil check-tlaps <package>/inference.json --output <package>/tlaps-result.json --raw
```

`--raw` prints tlapm's report: each failing obligation with its location.
The result is `confirmed` only when every target unit is proved, no cheating
is detected, and `translation.json` accounts for every conjunct of `IndInv`.
`proved_unconfirmed` means the theorem was proved but not demonstrably from
the Veil invariant — fix the mapping, do not accept it.

## The log

`tlaps-log.md` holds, for each Veil clause, the TLA+ definition and how each
encoding was undone; each type fact and its Veil sort; and the final verdict
with any failing obligations. A reviewer reads this to decide whether the
TLA+ invariant is the Veil one — make that easy.

## If the model is wrong

If you believe the concrete model violates its own property (a `safety` clause
does not hold of it), raise a model concern with the `raise_model_concern`
checker tool: your reasons and, if you can, a trace on a finite instance. The
call waits. A trace that certifies on the concrete model disproves the target,
and you end your turn; otherwise an independent judge reviews the concern and
either asks you for a certified trace, with pointers, or declines it with
reasons. Use [`run_model`](../veil-sketch/references/model-runner.md) to search the concrete
model. Pass its trace, `encoding`, and the `sorts` and `theory` from its
reported instance to `certify_trace`. Record any discrepancy between
the Veil model and its TLA+ source in `tlaps-log.md`.
