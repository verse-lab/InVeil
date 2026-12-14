import VeilRefinement.TLA.ArrayEnumeration
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FiniteSets
import VeilRefinement.TLA.Bags
import VeilRefinement.TLA.Order

/-!
# TLA+'s standard modules as first-order classes

For a Veil model of a TLA+ spec: each module's values as an abstract sort with
first-order operations and laws, which SMT reasons about, and instances on
Lean's types, which `prove_on_instantiation` states the VCs on, so hand proofs
use Lean's libraries. `TLA.TSeq` and `TLA.FinSet` are the operations only: a
model states the laws it uses as its own assumptions, and `TLA.LawfulTSeq` and
`TLA.LawfulFinSet` prove them for the instances.

| TLA+ module | Class | Instances |
| --- | --- | --- |
| Zero-based arrays | `TLA.TArray`, laws `TLA.LawfulTArray` (`TLA/Arrays.lean`) | `Array α` with a supplied out-of-domain read |
| `Sequences` | `TLA.TSeq`, laws `TLA.LawfulTSeq` (`TLA/Sequences.lean`) | `List α` |
| Functions with a changing `DOMAIN` (`f @@ (k :> v)`) | `TLA.FinMap`, laws `TLA.LawfulFinMap` (`TLA/FinMap.lean`, imported on its own: it needs Mathlib) | Mathlib's `Finmap` |
| `FiniteSets` | `TLA.FinSet`, laws `TLA.LawfulFinSet` (`TLA/FinSet.lean`, imported on its own: it needs Mathlib) | Mathlib's `Finset α`; a lawful `TSet` by `TLA.FinSet.ofLawfulTSet` (`TLA/FinSetOfTSet.lean`). Picks from a set of a non-finite sort also need `TLA.FinSetMembers` (`TLA/FinSetMembers.lean`) |
| `Bags` | Veil's `TMultiset` with `TLA.LawfulTMultiset` (`TLA/Bags.lean`) | Veil's `TMapMultiset` |
| `Integers`, `Naturals` (`<=`, `+ 1`) | Veil's `TotalOrder`, `TLA.SuccOrder` (`TLA/Order.lean`) | `Int`, `Nat` |

Each law holds for every instance listed, proved here without `sorry`.

A model never instantiates Veil's `TSet`: `TLA/FiniteSets.lean`'s `TLA.LawfulTSet`
is for executable counterparts whose sets are a `TSet`, which reach a model's
`TLA.FinSet` sort through `TLA.FinSet.ofLawfulTSet`.
-/
