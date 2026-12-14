# Dugong's parameterized Decider (lean-dag), with validators outside the honest set

Prove that any two views decide every slot alike: no two views commit different blocks for a
slot, and no view commits a slot that another view skips.

`n` validators build a DAG of blocks. A block records its round, its creator, a payload, and the
set of blocks it references, all from the previous round: above round 0, blocks of at least `q`
distinct creators (the parent quorum). A block is its content. At most `f` validators lie outside
the honest set: an honest validator creates at most one block per round, the others may create
several (equivocation). Two observers each hold a view: a set of blocks closed under references, to
which a block is added once the view holds all its references.

The Decider has six parameters: the wave length `W`, whether a vote is its own certificate
(`voteIsCert`), and the thresholds `commit`, `skip`, `cert` and `link`. They are fixed constants,
assumed to satisfy one of four sets of inequalities between `n`, `f`, `q` and the thresholds.
A schedule assigns each slot a round and a leader, possibly several slots per round; a leader
block of a slot is a block of the slot's leader at the slot's round. A vote-selection rule picks,
for a block and a slot, at most one block of the slot in the block's history, and picks one when
the history holds one below the block; a block votes for the block it picks for that block's slot.

A slot proposed at round `r` is voted on at `r + voteOffset` (`W - 1` when a vote is its
certificate, else `max 1 (W - 2)`) and decided at `r + W - 1`. A block of the decision round
certifies a leader block when it votes for it (if `voteIsCert`), or when it references votes for
it from `cert` distinct creators. From a view, a slot is committed to a leader block directly when
the view holds certificates for it from `commit` distinct creators, and skipped directly when the
view holds vote-round blocks of `skip` distinct creators that pick no block of the slot.
Otherwise the slot is decided from the nearest later slot whose round is more than `W - 1` above
it and that is committed, while every such slot in between is skipped: the slot is committed to a
leader block whose certificates in the causal history of that anchor come from `link` distinct
creators and that no other such leader block precedes in the order of block identifiers, and
skipped when no leader block has them.

## Source

[`DugongDecider.lean`](DugongDecider.lean) ports the Decider of *Dugong: Composing Uncertified DAG
Consensus* (G. Danezis, E. Kokoris-Kogias, A. Sonnino, arXiv:2611.27473) as formalized in the Lean 4
development [gdanezis/lean-dag](https://github.com/gdanezis/lean-dag) at
`48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa` (MIT): the parameters `Params`, the vote-selection rule
`VoteSel` and the anchored rule `schemeAnchored` (`LeanDag/Scheme/Model/`), read as the decision
relation `Decided` of `LeanDag/Common/Anchored.lean`. The goal is lean-dag's `Properties.Agree` for
that rule, under the hypotheses of `Scheme.Sufficiency.CoveredAgree`. lean-dag's model is not a
transition system: this one builds its configurations one block at a time.
[PORTING_NOTES.md](PORTING_NOTES.md) gives the mapping, the encoding of the decision relation, the
correspondence argument and the validation: a differential test against lean-dag's own definitions,
exact configuration counts, and mutation checks.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/dugong_decider/inference.json
./inveil check-invariants benchmark/bft/dugong_decider/inference.json concrete
./inveil run-model benchmark/bft/dugong_decider/DugongDecider.lean \
  --support benchmark/bft/dugong_decider/Support.lean \
  --cfg benchmark/bft/dugong_decider/instance.toml --mode bfs
```
