# dbft → Veil

## Status

`Dbft.lean` ports every disjunct of `dbft.tla`'s `Next`:

- the honest node actions `RMSendPrepareRequest`, `RMSendPrepareResponse`, `RMSendCommit`,
  `RMAcceptBlock`, `RMSendChangeView` and `RMReceiveChangeView`;
- the fault actions `RMBeBad` and `RMDie`;
- the faulty node actions `RMFaultySendCV`, `RMFaultyDoCV`, `RMFaultySendPReq`, `RMFaultySendPResp`
  and `RMFaultySendCommit`;
- `Terminating`, the stuttering step after `M` nodes accepted (an action that changes nothing).

The properties are the source's invariants `InvTwoBlocksAccepted` and `InvFaultNodesCount` (see
"Properties"). The package holds no invariant, lemma or hint.

## Source

`reference/dbft.tla` and `reference/dbft___AllGoodModel.launch`, verbatim from nspcc-dev/dbft,
`formal-models/dbft/`, at `3baff19bed01379919535c7f1193c2e1c0e11217` (MIT; see
[reference/SOURCE.md](reference/SOURCE.md)). Upstream's `formal-models/README.md` describes the
model ("Basic dBFT 2.0 model") and its intended parameters: `MaxView` small ("< N is highly
recommended"), and the launch model `AllGoodModel` with `RM = {0, 1, 2, 3}`, `RMFault = RMDead =
{}`, `MaxView = 1`.

The directory holds no proof. The port added `reference/smt/DbftSmt.tla` and `reference/tlc/`
(`MC_dbft.tla`, `MC_*.cfg`, `levels.sh`). None of these is upstream.

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `RM` (node indexes), `N == Cardinality(RM)` | the sort `node`, also the set `RM : nodeSet` (`[RM_all]`); `idx : node → Int` the index; `nN` with `[N_def]` |
| `F == (N - 1) \div 3` | `fF` with `[F_def] 3 * fF ≤ nN - 1 ∧ nN - 1 < 3 * fF + 3`: the floor quotient, stated linearly |
| `M == N - F` | `mM` with `[M_def]` |
| `RMFault`, `RMDead` | constant `nodeSet`s (subsets of `RM` as the sort is `RM`) |
| `MaxView` | `MaxView : Int`; the views `0..MaxView` are the range of `viewOf` on the sort `vw` |
| `\cup` (in the ASSUME only) | `setUnion`, with `[set_union]` and `[set_card_union]` (`TLA.FinSet` has no union; as in `pbft`) |

The source's single ASSUME, conjunct by conjunct:

| ASSUME conjunct | Veil |
| --- | --- |
| `RM \subseteq Nat` | `[RM_Nat] ∀ r, 0 ≤ idx r` |
| `N >= 4` | `[N_ge_4]` |
| `0 \in RM` | `[zero_in_RM] ∃ r, idx r = 0` |
| `RMFault \subseteq RM`, `RMDead \subseteq RM` | sort facts |
| `Cardinality(RMFault) <= F`, `Cardinality(RMDead) <= F` | `[RMFault_card]`, `[RMDead_card]` |
| `Cardinality(RMFault \cup RMDead) <= F` | `[RMFault_RMDead_card]` on `setUnion RMFault RMDead` |
| `MaxView \in Nat` | `[MaxView_Nat]` |
| `MaxView <= 2` | not ported: a model-checking bound (see "The view bound") |

**Encoding laws** (true facts of the intended semantics, proved for every size in `Support.lean`
where they are set laws):

- `[RM_all]`: the sort `node` is `RM`.
- `[viewOf_range]`, `[viewOf_onto]`, `[viewOf_injective]`: `vw` indexes `0..MaxView` one to one.
- `[set_extensional]`, `[set_inter]`, `[set_union]`, `[set_card_nonneg]`, `[set_card_subset]`,
  `[set_card_union]`: the laws of TLA+'s finite sets. `Support.lean` proves each for every
  `OrdList (Fin n)` (`Executable.set_*`), from `TLA.LawfulTSet`, not by `decide`.

**Added assumption: `RM = 0..N-1`** (`[idx_range] ∀ r, idx r < nN` with `[RM_Nat]` and
`[idx_injective]`; `DbftSmt.tla`'s `Added`). As in `pbft`.

- *Reason.* `GetPrimary(view) == CHOOSE r \in RM : view % N = r` has a witness for every view only
  when `RM = 0..N-1`; the source's comment says "RM is the set of consensus node indexes starting
  from 0", and the launch model uses `{0, 1, 2, 3}`. With the assumption the witness is unique and
  exists, so `PrepareRequestSentOrReceived(r)` is "the PrepareRequest of the node whose index is
  `view % N`", an existential.
- *TLC without it.* `RM = {0, 2, 3, 5}` (`MaxView = 1`; every source ASSUME holds): TLC stops with
  "CHOOSE x \in S: P, but no element of S satisfied P" after 176 distinct states, when a node at
  view 1 evaluates `GetPrimary(1)`. So the source has no meaning in TLC for such an `RM`.
  `RM = {0, 1, 3, 4}` (`MaxView = 1`): `GetPrimary` is only evaluated at views 0 and 1, both
  indexes are in `RM`, and TLC closes with no violation at 103,419 states, the same count as
  `RM = {0, 1, 2, 3}` (nodes 2 and 3 are never primary at views 0..1, so the two are the same up
  to renaming). `RM = {0, 1, 2, 5}` with `MaxView = 2` found no violation in 3.86 M states before
  its 15-minute limit. The property did not fail without the assumption wherever TLC could
  evaluate the spec.

**The view bound.** The source's `Spec` has unbounded views; `MaxView` occurs only in the ASSUME and
in `MaxViewConstraint`, the launch model's state constraint. The port takes the constraint into the
model, as the earlier ports bound rounds:

- every view (a node's and a message's) is a `vw` index, so views are `0..MaxView`;
- `RMReceiveChangeView` and `RMFaultyDoCV`, which compute `view + 1`, require
  `viewOf (rmView r) + 1 ≤ MaxView`. TLC generates those successors and drops them by the
  constraint; neither checker counts them as distinct states.

**The source's `MaxView <= 2` is not ported.** The source introduces `MaxView` only to bound TLC
(its comment: "This constraint was introduced to reduce the number of possible model states to be
checked"; upstream's README says the same and recommends `MaxView` at most the number of nodes).
With `[MaxView_Nat]` alone, `MaxView` is an arbitrary natural number, so a proof of this package
holds for every view bound. That is a proof for the unbounded `Spec`: a violation is a finite
behaviour, whose views are bounded by some `MaxView`, and the behaviour is then a behaviour of
this package with that `MaxView`. Dropping an assumption only strengthens a proof, so this
departs from the source in the safe direction. The validation profile and the TLC harness keep
small `MaxView`s (0 and 1), which `[MaxView_Nat]` allows, so they are unchanged. An earlier
version of the port kept `[MaxView_le_2]`; nothing else depended on it.
After dropping it, the SMT comparison (Veil 27/30, TLAPS 14/30), `check-invariants` (42 of 45 proven,
the same 3 unknown) and `validate-protocol` (exit 0, 712,819 states, exhaustive, no dead action) were
re-run, with the same results as before.

## State

| TLA+ | Veil |
| --- | --- |
| `rmState[r].type` | `rmType r : rmKind`, `enum rmKind = { initialized, prepareSent, commitSent, cv, blockAccepted, bad, dead }` |
| `rmState[r].view` | `rmView r : vw` (the view `viewOf (rmView r)`) |
| `msgs`, a set of `[type, rm, view]` | `relation msgs : msgKind → node → vw → Bool`, keyed by the complete message; `enum msgKind = { PrepareRequest, PrepareResponse, Commit, ChangeView }` |

`Init` sets every node to `initialized` at view 0 (`let v0 :| viewOf v0 = 0`) and `msgs` empty.

## Operators and cardinalities

| TLA+ | Veil |
| --- | --- |
| `IsPrimary(r) == rmState[r].view % N = r` | `ghost relation IsPrimary r := viewOf (rmView r) % nN = idx r` |
| `GetPrimary(view)`, `PrepareRequestSentOrReceived(r)` | `ghost relation PrepareRequestSentOrReceived r := ∃ p, idx p = viewOf (rmView r) % nN ∧ msgs PrepareRequest p (rmView r)` (the `CHOOSE` has a unique witness) |
| `GetNewView(v) == v + 1` | written `+ 1` |
| `CountCommitted(r)`, `MoreThanFNodesCommitted(r)` | `ghost relation MoreThanFNodesCommitted _r := ∃ Q, card Q > fF ∧ ∀ n ∈ Q, ∃ v, msgs Commit n v` (neither depends on `r`) |

`Cardinality(S) >= k` of a set `S` of nodes defined by the state is "some `nodeSet` whose members
are all in `S` has at least `k` members"; `Cardinality(S) < k` is its negation, and
`Cardinality(S) <= F` in `InvFaultNodesCount` is "every `nodeSet` inside `S` has at most `F`
members". Each is exact when every subset is a `nodeSet` and cardinality is monotone
(`[set_card_subset]`), which holds for `OrdList (Fin n)` (Veil enumerates every subset). This is
the pattern of `encodings.md` and the Tendermint ports.

Two counts are of messages rather than nodes:

- `RMAcceptBlock`: `Cardinality({msg \in msgs : msg.type = "Commit" /\ msg.view = v})`. The
  messages have a fixed type and view, so they correspond one to one with their senders.
- `RMSendCommit`: `Cardinality({msg \in msgs : (type PrepareResponse or PrepareRequest) /\ view = v})`.
  This set is the disjoint union of the view's PrepareResponse and PrepareRequest messages, each in
  one-to-one correspondence with its senders, so its cardinality is the sum of the two sender
  counts. The port writes `∃ A B : nodeSet, card A + card B ≥ mM ∧ (A ⊆ PrepareResponse senders) ∧
  (B ⊆ PrepareRequest senders)`. It assumes nothing about which of the two a node sends.

## Actions

One Veil action per disjunct, with the parameter `r` of `\E r \in RM`, guards in the source's order
and the source's comment above each. Every action writes at most one field of `rmState[r]` and adds
at most one message, so there is no simultaneous-update hazard; the message is written before
`rmType r` changes, and its view is read from `rmView r`, which the action does not change.

`Terminating` is ported as an action with the source's guard (`Cardinality({rm : blockAccepted}) >=
M`) and no update. It adds no distinct state and preserves every property trivially; it exists so
that the port has every disjunct of `Next` and so that TLC's deadlock check has a counterpart.

Guards whose TLA+ form is `x \notin msgs` are `¬ msgs …`. `RMBeBad` and `RMDie` have no guard that
`r` is not yet bad or dead, as in the source: `RMBeBad` on a bad node is a self-loop, and a dead
node in `RMFault` can become bad (and a bad node in `RMDead` dead).

## Properties

| TLA+ | Veil |
| --- | --- |
| `InvTwoBlocksAccepted` | `safety [InvTwoBlocksAccepted] ∀ r1 r2, r1 ≠ r2 → rmType r1 ≠ blockAccepted ∨ rmType r2 ≠ blockAccepted ∨ rmView r1 = rmView r2` |
| `InvFaultNodesCount` | `safety [InvFaultNodesCount] ∀ Q : nodeSet, (∀ n ∈ Q, rmType n = bad ∨ rmType n = dead) → card Q ≤ fF` |
| `TypeOK` | not ported: the Veil state's sorts (`view \in Nat` is the sort `vw`) |
| `TerminationRequirement`, `Liveness` | not ported (liveness) |

**`InvFaultNodesCount` is a top-level property.** It is in the source's
`THEOREM Spec => [](TypeOK /\ InvTwoBlocksAccepted /\ InvFaultNodesCount)` and in the launch
model's invariants. It is not a consequence of the ASSUMEs and the `RMDie`/`RMBeBad` guards alone.
The guards bound each count separately (`Cardinality(bad) < F` before `RMBeBad`, likewise for
dead), which allows up to `2F` bad or dead nodes, so the bound `F` on the union is not implied by
the guards and the ASSUMEs alone. `check-invariants` leaves `RMBeBad` and `RMDie` unproved for it
without an invariant.

It is therefore ported as a second `safety` goal, as the source states it.

**Liveness.** dBFT 2.0 has a known liveness problem: the upstream README describes liveness locks
found by TLC in this model (neo-project/neo-modules#792), and the dBFT 2.1 models
(`dbft2.1_threeStagedCV`, `dbft2.1_centralizedCV`) fix it. `TerminationRequirement` is not part of
this safety package.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --smt-timeout 3`,
`tlapm` 1.6.0-pre, this server.

- **TLAPS context.** `StateSorts` from `reference/smt/DbftSmt.tla`: `rmState` and `msgs` with views
  in `0..MaxView`.
- **Facts.** The source's ASSUME, named `SourceAssumes` (it is unnamed upstream), the added
  `RM = 0..(N-1)` (`Added`), and finiteness (`ConstantSorts`).
- **Actions.** `\E r \in RM : A(r)`, and `Terminating`. `RMReceiveChangeView` and `RMFaultyDoCV`
  are the wrappers `…B(r) == …(r) /\ rmState'[r].view <= MaxView`, the port's bound.

| SMT time limit | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| 3 s | 27 / 30 (90.0 %) | 14 / 30 (46.7 %) | 43.3 pp (Veil ahead) |

All 30 goals (init and 14 actions × 2 properties) were mapped and translated. Veil reported no
translation error and no dropped hypothesis.

- `InvTwoBlocksAccepted`: both prove 14 of 15, and both leave `RMAcceptBlock` unproved (it needs an
  invariant).
- `InvFaultNodesCount`: Veil proves 13 of 15, leaving `RMBeBad` and `RMDie` (they need an
  invariant). TLAPS proves none, including init, which only needs `Cardinality({}) = 0`.
  The whole gap is here: TLAPS's SMT backend has no laws for `Cardinality` of a set comprehension
  (they live in `FiniteSetTheorems`, which a proof would cite), while the port states the
  finite-set laws as assumptions. It is a difference in the theories given to the solvers, not a
  translation failure.

## TLC harness

`reference/tlc/MC_dbft.tla` EXTENDS the verbatim `dbft.tla` and overrides nothing. Each cfg uses
`INIT Init`, `NEXT Next`, `CONSTRAINT MaxViewConstraint` (the source's own), the invariants `TypeOK`,
`InvTwoBlocksAccepted` and `InvFaultNodesCount`, and `CHECK_DEADLOCK FALSE`. Differences from the
launch model: `Init`/`Next` instead of `Spec` (no fairness, no `Liveness` property) and no deadlock
check (Veil has none without a `termination` clause; `Terminating` makes the accepting states
non-deadlocked anyway).

| cfg | RM | RMFault | RMDead | MaxView |
| --- | --- | --- | --- | --- |
| `MC_n4v1` | `{0, 1, 2, 3}` | `{}` | `{}` | 1 (the launch model's constants) |
| `MC_n4f1v1` | `{0, 1, 2, 3}` | `{0}` | `{}` | 1 |
| `MC_n4d1v1` | `{0, 1, 2, 3}` | `{}` | `{1}` | 1 |
| `MC_n4fd1v0` | `{0, 1, 2, 3}` | `{1}` | `{1}` | 0 |
| `MC_n4fd1v1` | `{0, 1, 2, 3}` | `{1}` | `{1}` | 1 (the validation profile) |

`N >= 4` rules out smaller instances; `F = 1` for `N = 4..6`, and `Cardinality(RMFault \cup RMDead)
<= F` allows one node that is both faulty and dead.

## TLC and Veil

TLC 2.19, `-workers 1`. Per-depth TLC counts come from `reference/tlc/levels.sh`, which bounds
`TLCGet("level")`. Veil counts are `validate-protocol`'s `levels`, on the package (`MC_n4fd1v1`) or
on a scratch copy whose `instance.toml` and `Validate.check.lean` name another theory of Support
(`n4v1Theory`, `n4fd1v0Theory`). Counts are cumulative distinct states; depth 0 is the initial
state.

| Instance | Depths | TLC | Veil | Verdict |
| --- | --- | --- | --- | --- |
| `MC_n4fd1v0` | 0–16, closed | 1, 7, 27, 79, 191, 394, 687, 1036, 1508, 2320, 3520, 4734, 5546, 5920, 6041, 6066, 6069 | same; 6,069 closed | both hold |
| `MC_n4v1` | 0–26, closed | 1, 5, 15, 37, 85, 186, 382, 766, 1511, 2777, 4545, 6661, 9135, 12209, 16038, 20744, 26764, 35274, 47775, 64079, 80764, 93367, 100165, 102700, 103322, 103413, 103419 | same; 103,419 closed | both hold |
| `MC_n4fd1v1` | 0–29, closed | 1, 7, 28, 90, 254, 640, 1450, 3037, 6080, 11683, 21152, 35831, 57089, 85766, 121228, 161742, 206530, 257599, 319497, 395230, 480815, 564316, 632213, 677092, 700463, 709661, 712263, 712759, 712816, 712819 | same; 712,819 closed | both hold |
| `MC_n4f1v1` | closed (TLC only) | 441,968 states, depth 29 | not run | holds |
| `MC_n4d1v1` | closed (TLC only) | 167,658 states, depth 27 | not run | holds |

**Action coverage.** Veil's per-action generated counts equal TLC's `-coverage` counts for every
action on `MC_n4fd1v0` and `MC_n4fd1v1`, except `RMReceiveChangeView` and `RMFaultyDoCV`, where TLC
also counts the successors `MaxViewConstraint` drops (Veil's guard excludes them). On `MC_n4fd1v1`
every action fires, including all five faulty actions and `RMDie`:

| Action | generated (Veil) | generated (TLC) |
| --- | --- | --- |
| `RMSendPrepareRequest` | 4,100 | 4,100 |
| `RMSendPrepareResponse` | 261,772 | 261,772 |
| `RMSendCommit` | 358,864 | 358,864 |
| `RMAcceptBlock` | 1,335,568 | 1,335,568 |
| `RMSendChangeView` | 358,635 | 358,635 |
| `RMReceiveChangeView` | 162,426 | 319,157 (with pruned) |
| `RMBeBad` | 408,119 | 408,119 |
| `RMFaultySendCV` | 117,686 | 117,686 |
| `RMFaultyDoCV` | 4,544 | 304,700 (with pruned) |
| `RMFaultySendPReq` | 22,348 | 22,348 |
| `RMFaultySendPResp` | 1,934 | 1,934 |
| `RMFaultySendCommit` | 93,896 | 93,896 |
| `RMDie` | 408,119 | 408,119 |
| `Terminating` | 58,484 | 58,484 |

On `MC_n4fd1v0` (`MaxView = 0`), `RMReceiveChangeView`, `RMFaultyDoCV` (no second view) and
`RMFaultySendPReq` (node 1 is not the primary of view 0) are dead, and `InvTwoBlocksAccepted` holds
trivially (one view), which is why it is not the profile.

**Validation profile.** `Validate.check.lean` is `MC_n4fd1v1`: `validate-protocol` closes it
exhaustively with identical levels, no dead action and no error, and **exits 0**. It takes 18 to 22
minutes on this server (4 cores, shared). `MC_n4fd1v0` closes in about one minute, if a quicker
smoke profile is wanted, at the price of the three dead actions above.

## Mutation check

Two mutants of `dbft.tla`, each with one guard deleted, in a scratch copy
(`~/bft-scratch/dbft/mut1`, `mut2`, with their diffs):

| Mutant | `MC_n4v1` (TLC) | `MC_n4fd1v0` (TLC) | Veil |
| --- | --- | --- | --- |
| mut2: `RMAcceptBlock` without `Cardinality({Commit msgs of the view}) >= M` | `InvTwoBlocksAccepted` violated at depth 9 | 17,236 states (spec: 6,069) | the same mutant of `Dbft.lean` on `n4v1Theory`: `InvTwoBlocksAccepted` violated, 8-step trace (ChangeView ×3, `RMReceiveChangeView(1)`, PrepareRequest by 1 and 0, accept by 0 and 1) |
| mut1: `RMReceiveChangeView` without `rmState[r].type /= "commitSent"` (the commit lock) | 247,166 states (spec: 103,419), no violation | 6,069 states (no second view) | not run |

The commit quorum is distinguished by a safety violation on both checkers. The commit lock is
distinguished by the state count on `MC_n4v1`, but deleting it gives no violation at
`MaxView = 1`; why was not investigated (a `MaxView = 2` run of the mutant was not done).

## check-invariants

`inveil check-invariants benchmark/bft/dbft/inference.json concrete` with no invariant: 45
obligations (including the `doesNotThrow` goals), 42 proven, 3 unknown: `RMAcceptBlock` ×
`InvTwoBlocksAccepted`, `RMBeBad` × `InvFaultNodesCount`, `RMDie` × `InvFaultNodesCount`. 103 s.

## Reuse by the variants

Not ported. Upstream's other models at the same revision share this module's skeleton
(`rmState` as `[type, view]` records, `msgs` as a shared set of records, `IsPrimary`/`GetPrimary`,
`MaxViewConstraint`, `RMBeBad`/`RMDie`/`RMFaulty*`, `InvFaultNodesCount`), so the encoding
(`node`/`nodeSet`/`vw`, `idx`, the cardinality pattern, `RM = 0..N-1`, the view bound), Support,
the SMT wrapper and the TLC harness carry over almost unchanged:

- `dbft_antiMEV/dbft.tla` (430 lines): adds a message type `CommitAck`, a state `commitAckSent`,
  `RMSendCommitAck`, `RMFaultySendCommitAck` and two `Terminating*` disjuncts. Nearly all of this
  port is reused; new: two enum values and three or four actions.
- `dbft2.1_threeStagedCV/dbftCV3.tla` (427 lines): `ChangeView1..3` messages and states `cv1..3`,
  `RMFetchBlock`, three change-view sends and the faulty counterparts. Same state shape; the
  enums grow and the change-view actions are new; the cardinality conditions follow the same
  pattern.
- `dbft2.1_centralizedCV/dbftCentralizedCV.tla` (506 lines): messages gain `targetView` and
  `sourceView` fields (`msgs` becomes a five-argument relation over `vw`), `DoCV1/2` leader
  messages, and its safety property is `InvTwoBlocksAcceptedAdvanced`. The skeleton is reused;
  about half the actions are new.
- `dbftMultipool/dbftMultipool.tla` (466 lines): each node also has a local pool
  (`rmState[r].pool : SUBSET Messages`), i.e. a per-node copy of `msgs` (a four-argument
  relation), and receive actions `RMOn*`; it adds `InvDeadlock`. Upstream calls its state space
  abnormally large. The encoding is reused, the actions largely rewritten.

## Reproduction

From the InVeil checkout:

```bash
. ~/.elan/env
lake env lean benchmark/bft/dbft/Dbft.lean
PATH=$HOME/tla-tools/tlapm/bin:$PATH PYTHONPATH="$PWD/src:$PWD" .venv/bin/python \
  scripts/benchmark/tlaps_smt_compare.py benchmark/bft/dbft/Dbft.lean benchmark/bft/dbft/smt.toml \
  --jobs 2 --smt-timeout 3 --out /tmp/dbft-smt
./inveil validate-protocol benchmark/bft/dbft/inference.json --output /tmp/dbft-validation.json
./inveil check-invariants benchmark/bft/dbft/inference.json concrete
# TLC, one cfg (the harness's directory needs dbft.tla next to it):
work=$(mktemp -d); cp benchmark/bft/dbft/reference/dbft.tla benchmark/bft/dbft/reference/tlc/* "$work"
(cd "$work" && java -XX:+UseParallelGC -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -coverage 60 \
  -config MC_n4fd1v1.cfg MC_dbft.tla)
# Per-depth TLC counts:
TLA2TOOLS=$TLA2TOOLS benchmark/bft/dbft/reference/tlc/levels.sh n4fd1v1 30
```
