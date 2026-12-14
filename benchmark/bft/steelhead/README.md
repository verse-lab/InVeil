# Steelhead

Prove agreement and integrity for Steelhead's Mysticeti/Mahi-Mahi pair.
Honest validators can receive different causal views and advance independently.
The properties compare their period histories, committed leaders and delivered
block ledgers, and require the ledger to contain distinct, produced blocks.

## Source and scope

The task comes from *Steelhead: Interleaving Partially Synchronous and
Asynchronous Commit Rules on a Shared DAG* by Zeno de Angeli, Philipp
Jovanovic, Lefteris Kokoris-Kogias, Markus Legner, and Alberto Sonnino.
Sections 3–5 describe the rules and Appendix C describes the upstream Lean
formalization. [Paper, arXiv:2609.30163v2](https://arxiv.org/abs/2609.30163v2)

The reference pins `gdanezis/lean-dag` at `4228bc5` and uses its Steelhead
decision, period, and ledger definitions, plus the ByzantineFloor,
rotating-stall, and replay fixtures. The Veil model covers the
`3f+1` Mysticeti/Mahi-Mahi pair. Liveness and the `5f+1` BlueBottle pair
are outside the task. [Pinned Lean source](https://github.com/gdanezis/lean-dag/tree/4228bc5/LeanDag/Steelhead) · [Pinned fixtures](https://github.com/gdanezis/lean-dag/tree/4228bc5/LeanDagTest/Steelhead)

[Steelhead.lean](Steelhead.lean) models the protocol over authenticated DAG
delivery and an ideal common coin with shares carried by blocks.
[Support.lean](Support.lean) computes the decision tables and the three passes
of the period replay. See [PORTING_NOTES.md](PORTING_NOTES.md) for the safety
argument and validation results.

## Status

This is a benchmark candidate. The reference compares replay scores at
asynchronous wavelengths four and five. The action replay uses the supplied
wavelength-five fixtures. The bounded search, the
three agreement obligations, and the general correspondence to the upstream
Lean relation are described in the [porting notes](PORTING_NOTES.md). The
candidate remains outside the admitted comparison set.

Run the configured instance from the InVeil repository root.

```bash
./inveil run-model benchmark/bft/steelhead/Steelhead.lean \
  --support benchmark/bft/steelhead/Support.lean \
  --cfg benchmark/bft/steelhead/instance.toml --mode bfs --max-depth 4
```

Run the paired Lean and Veil comparison and the complete production replay.

```bash
benchmark/bft/steelhead/reference/check.sh
```
