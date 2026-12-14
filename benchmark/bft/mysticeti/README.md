# Mysticeti core commit rule (lean-dag), with Byzantine validators

Prove that any two validators' views decide every slot alike: no two views commit different blocks
for a slot, and no view commits a slot that another view skips.

`n ≥ 3f + 1` validators, of which a fixed set of at most `f` is Byzantine, build a DAG of blocks.
A block records its round, its creator, a payload, and the set of blocks it references, all from
the previous round, from distinct creators: at least `n − f` of them and one of the creator's own
blocks, unless the block is a genesis block (round 0, no references). A block is its content. A
correct validator creates at most one block per round; a Byzantine validator may create several
(equivocation). Each validator holds a view: a set of blocks closed under references, to which it
adds a block once it holds all the block's references.

A schedule assigns each slot a round and a leader; a leader block of slot `k` is a block by the
slot's leader at the slot's round. A block two rounds above certifies a leader block when its
references include blocks of `n − f` distinct creators that reference the leader block. From a view,
a slot is committed to a leader block directly when the view holds certificates for it from `n − f`
distinct creators, and skipped directly when the view holds blocks of `n − f` distinct creators one
round above the slot that reference no leader block of the slot. Otherwise the slot is decided from
the nearest later slot, more than two rounds above it, that is committed while every eligible slot
in between is skipped: the slot is committed to a leader block when a certificate for it lies in the
causal history of that anchor, and skipped when no leader block has one.

## Source

[`Mysticeti.lean`](Mysticeti.lean) ports the core commit rule of the Lean 4 formalization
[gdanezis/lean-dag](https://github.com/gdanezis/lean-dag) at
`48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa` (MIT), which accompanies G. Danezis,
E. Kokoris-Kogias and A. Sonnino, *Dugong: Composing Uncertified DAG Consensus*
(arXiv:2611.27473). lean-dag states the rule as definitions over a block universe and its views
(`Common/Block.lean`, `Common/BlockRecord.lean`, `Common/BlockDag.lean`, `Common/Slots.lean`,
`Common/Anchored.lean`, `Mysticeti/Model/Rule.lean`); the goal is its `Properties.Agree` for the
rule. lean-dag's model is not a transition system: this one builds its configurations one block at
a time. [PORTING_NOTES.md](PORTING_NOTES.md) gives the mapping, the encoding of the decision relation,
the correspondence argument and the validation: a differential test against lean-dag's own
definitions, exact configuration counts, and a mutation check.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/mysticeti/inference.json
./inveil check-invariants benchmark/bft/mysticeti/inference.json concrete
./inveil run-model benchmark/bft/mysticeti/Mysticeti.lean \
  --support benchmark/bft/mysticeti/Support.lean \
  --cfg benchmark/bft/mysticeti/instance.toml --mode bfs
```
