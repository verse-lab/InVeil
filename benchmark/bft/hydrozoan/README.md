# Hydrozoan decision rule, with Byzantine and crashed replicas

Prove that any two views decide every slot alike: no two views commit different blocks for a
slot, and no view commits a slot that another view skips. Prove also that no two different leader
blocks of a slot both have a certificate in the DAG.

The replicas tolerate a hybrid fault model: at most `f` Byzantine replicas, at most `c` crashed
ones (which never equivocate), and a slack `k`, with at least `3f + 2c + k + 1` replicas. The
rule uses five thresholds derived from these numbers: with `p = ⌊(c + k)/2⌋`, a block needs
`n − f − c` parents, a fast commit `n − p` votes, a certificate `⌊(n + f)/2⌋ + 1` votes, a slow
commit `2f + c + 1` certificates, and the weak rung `f + p + 1` votes.

The replicas build a DAG of blocks. A block records its round, its author and its parents: blocks
of the round below from distinct authors, at least `n − f − c` of them unless the block is a
genesis block (round 0, no parents). A non-Byzantine replica creates at most one block per round;
a Byzantine one may create several (equivocation). A view is a set of blocks closed under parents;
it takes a block of the DAG once it holds all the block's parents.

A schedule gives each slot a round and a leader. A leader block of a slot is a block of the slot's
leader at the slot's round. A block one round above votes for the leader block when the leader
block is among its parents; a block two rounds above is a certificate for it when its parents
contain votes from enough authors. From a view, a slot is

- committed directly when the view holds votes for a leader block from `n − p` authors (fast), or
  certificates for it from `2f + c + 1` authors (slow);
- skipped directly when the view holds, from `n − p` authors, blocks one round above the slot
  whose parents contain no leader block of the slot;
- otherwise decided from an anchor: a later slot, more than two rounds above it, that is
  committed while every such slot in between is skipped. The slot is committed to a leader block
  with a certificate in the anchor's causal history; failing that, to the least leader block whose
  votes in the anchor's history come from `f + p + 1` authors (the weak rung); and it is skipped
  when no leader block passes either test.

## Source

[`Hydrozoan.lean`](Hydrozoan.lean) ports the decision rule of the Lean 4 formalisation of Hydrozoan
in [asonnino/mysticeti](https://github.com/asonnino/mysticeti), directory `lean/`, at
`ff467f442d23d63f7b7fb0873cdbbdadf1d47b3f` (Apache-2.0). The source states the rule as definitions
over a block universe and its views (`Hydrozoan/Model/`); the goal is its `DecidedUnique`
(`Hydrozoan/SlotAgreement/Statement.lean`). The source is not a transition system: this model
builds its configurations one block at a time. [reference/SOURCE.md](reference/SOURCE.md) lists
the files read; [PORTING_NOTES.md](PORTING_NOTES.md) gives the mapping, the encoding of the
decision relation, the choice of goals and the validation: a differential test against the source's
own `Decided`, exact configuration counts, and a mutation check.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/hydrozoan/inference.json
./inveil check-invariants benchmark/bft/hydrozoan/inference.json concrete
./inveil run-model benchmark/bft/hydrozoan/Hydrozoan.lean \
  --support benchmark/bft/hydrozoan/Support.lean \
  --cfg benchmark/bft/hydrozoan/instance.toml --mode bfs
```
