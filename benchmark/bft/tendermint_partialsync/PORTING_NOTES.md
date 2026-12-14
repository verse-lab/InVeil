# TendermintPartialSync → Veil

## Status

`TendermintPartialSync.lean` ports `TendermintPartialSync.tla`'s `Init` and `Next`:

- the thirteen disjuncts of `HonestStep`: `Propose`, `OnTimeoutPropose`, `OnProposalNoPOL`,
  `OnProposalWithPOL`, `ScheduleTimeoutPrevote`, `OnPrevoteQuorumValueFirstTime`,
  `OnPrevoteQuorumValueLateUpdate`, `OnPrevoteQuorumNil`, `OnTimeoutPrevote`,
  `ScheduleTimeoutPrecommit`, `OnPrecommitQuorumValue`, `OnTimeoutPrecommit` and
  `\E r \in Rounds : SkipRound(p, r)`;
- `Deliver` (the rest of `HonestNext`), `FaultyStep` and `Tick`.

The properties are the source's safety properties `Agreement` and `Validity`. The liveness
property `Termination` and the `Fairness` conjunct of `Spec` are not ported; see "Liveness" below.
The package holds no invariant, lemma or hint.

## Source

`reference/TendermintPartialSync.tla`, verbatim from circlefin/formal-tendermint, `tendermint/tla/`,
at `0d8a39ee3683c6d0472a4030f6fc337648f0dce1` (Apache-2.0; see
[reference/SOURCE.md](reference/SOURCE.md)). Its author is Hernán Vanzetto. The module
`EXTENDS TLAPS` but contains no proof. Upstream's `TendermintPartialSyncMC.tla`/`.cfg` are copied
too; they check the liveness spec without `FaultyStep` and are not the state-count reference.

Not read for the port: the refinement modules, the proof and termination modules, and the prose
about the proofs (SOURCE.md lists them, and the parts of the module the port does not use).

The port added `reference/smt/TendermintPartialSyncSmt.tla` and `reference/tlc/`
(`MC_TendermintPartialSync.tla`, `MC_*.cfg`, `levels.sh`). None of these is upstream.

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `Validators`, `ASSUME ValidatorsFinite` | the sort `node`, also the `nodeSet` `Validators` (`[Validators_all]`) |
| sets of validators, `Cardinality` | the sort `nodeSet` (`TLA.FinSet node nodeSet`), `FinSet.card` |
| `Values`, `nil == CHOOSE v : v \notin Values`, `ValuesOrNil` | the sort `value` is `ValuesOrNil`: `nilValue` is `nil`, every other element is in `Values` |
| `Valid(_)`, `ASSUME ValidIsBoolean` | `immutable relation Valid` (Boolean by its type) |
| `ASSUME ValidNonEmpty` | `[ValidNonEmpty] ∃ v, v ≠ nilValue ∧ Valid v` |
| `Faulty`, `ASSUME FaultyType`, `Honest == Validators \ Faulty` | `immutable individual Faulty : nodeSet`; `Honest` is `¬ FinSet.mem p Faulty` |
| `Proposer`, `ASSUME ProposerType` | `immutable function Proposer : Int → node`, read only at rounds in `0..MaxRound` |
| `f`, `ASSUME FaultBoundType` | `f : Int`, `[FaultBoundType] 0 ≤ f` |
| `ASSUME ValidatorsCardinality`, `FaultyCardinality` | `[ValidatorsCardinality] FinSet.card Validators = 3 * f + 1`, `[FaultyCardinality] FinSet.card Faulty ≤ f` |
| `ByzQuorum == { Q \in SUBSET Validators : Cardinality(Q) >= 2 * f + 1 }` | a `nodeSet` `Q` with `FinSet.card Q ≥ 2 * f + 1` (every `nodeSet` is a subset of `Validators`) |
| `WeakQuorum` | a `nodeSet` with `FinSet.card W ≥ f + 1` |
| `ASSUME ByzQuorumIntersection`, `WeakQuorumHasHonest`, `QuorumAvailable` | the same, over `nodeSet`s with those cardinalities |
| `Delta`, `GST`, `T0Propose`, `T0Prevote`, `T0Precommit`, `TDelta` and their `ASSUME`s | `Int` constants with `[DeltaType] Delta > 0`, `[GSTType] 0 ≤ GST`, `[T0…Type] T0… > 0`, `[TDeltaType] TDelta > 0` |
| `TimeoutPropose(r) == T0Propose + r * TDelta`, … | written out at each use |
| `OFF == -1` | `-1` |
| `Rounds == Nat`, `Rounds \cup {-1}` | `Int`, bounded by `MaxRound`; the message round fields are indices of the sort `rnd` (below) |
| `Step`, `TimerType` | `enum stepKind`, `enum timerKind = { tmPropose, tmPrevote, tmPrecommit }` |

**Finite-set laws.** `[set_extensional]`, `[set_card_nonneg]`, `[set_card_zero]` and
`[set_card_subset]` state the laws of TLA+'s finite sets for `nodeSet`, as in `ben_or83`. They
are the laws the encoding needs: a set is its members, and cardinality is monotone. The model
quantifies over `nodeSet` where the source quantifies over `ByzQuorum`, `WeakQuorum` or
`SUBSET Validators`.

**The round bound.** As in `tendermint_byzantine`:

- `Rounds \cup {-1} = -1..MaxRound` is the range of the injective `roundOf : rnd → Int`
  (`[MaxRound_nonneg]`, `[roundOf_range]`, `[roundOf_onto]`, `[roundOf_injective]`).
- A message's round fields, and the round argument of `enteredAt`, are `rnd` indices.
- `OnTimeoutPrecommit` computes `round[p] + 1` and requires it to be at most `MaxRound`. The TLC
  harness drops such a successor with the state constraint `RoundBound`. `SkipRound(p, r)` moves to
  some `r \in Rounds`.

The bounded model is the source's `Next` restricted to states whose rounds are at most `MaxRound`.
A violation of `Agreement` or `Validity` occurs in a finite behaviour, whose rounds are bounded.
Hence the source satisfies a safety property exactly when the bounded model satisfies it for every
`MaxRound ≥ 0`, and `MaxRound` is a free constant of the model.

**The clock.** `now` is an `Int` (the source's `now \in Nat`; it starts at 0 and only `Tick`
changes it, by `+ 1`). Timer deadlines, send times, `enteredAt` and `decidedRound` are `Int`s with
`OFF = -1`. The Veil model does not bound the clock: no bound is needed for the properties, and a
bound would restrict the model. The TLC harness bounds it with the state constraint
`ClockBound == now <= MaxTime`, so that the search is finite whatever the instance, with
`MaxTime = 20` in every cfg. The bound never binds in the reported runs:

- Each `Tick` is one BFS step, so a state at depth `d` has `now ≤ d`. Every per-depth comparison
  below stops before depth 20.
- On the closed `MC_n1r1`, TLC checked `ClockBound` as an invariant, without the constraint, and
  found the same 23 states and no violation.

## State

| TLA+ | Veil |
| --- | --- |
| `round[p]`, `step[p]`, `decision[p]` | `round p`, `step p`, `decision p` |
| `locked[p]`, `valid[p]` (`LockState` records) | `lockedValue p`, `lockedRound p`; `validValue p`, `validRound p` |
| `sentTime[Proposal(q, r, v, vr)]` | `propTime q i v j` with `roundOf i = r`, `roundOf j = vr` |
| `sentTime[Prevote(q, r, v)]`, `sentTime[Precommit(q, r, v)]` | `pvTime q i v`, `pcTime q i v` |
| `Proposal(q, r, v, vr) \in rcvd[p]` | `rcvdProp p q i v j` |
| `Prevote(q, r, v) \in rcvd[p]`, `Precommit(q, r, v) \in rcvd[p]` | `rcvdPv p q i v`, `rcvdPc p q i v` |
| `timer[p][k]` | `timer p k` |
| `now` | `now` |
| `enteredAt[p][r]` | `enteredAt p i` with `roundOf i = r` |
| `decidedRound[p]` | `decidedRound p` |
| `sent == { m \in Message : sentTime[m] # OFF }` | not a field: the keys whose time is not `-1` |

- **Functions on `Honest`.** The Veil functions are total. At a faulty validator they keep their
  initial values: honest actions and `Deliver` require `p` honest, and `FaultyStep` writes only
  `sentTime` and an honest validator's `rcvd`. Both properties quantify over honest validators.
- **`sentTime` off `Message`.** The Veil functions also have keys outside `Message`: a proposal of
  `nil`, or a message at round `-1`. These keys are `OFF` initially and no action writes them, as
  no action sends such a message. `enteredAt` at the index of round `-1` likewise stays `OFF`.
  TLC's and Veil's states therefore correspond one to one.
- **`rcvd` and `Broadcast`.** `Broadcast(p, m)` sets the time of `m` to `now` and adds `m` to
  `rcvd[p]`; the port writes the two fields.

## Actions

Each honest action and `Deliver` has the parameter `p` and requires it honest. `SkipRound` has the
parameters `p` and the index `i` of `r` (`0 ≤ roundOf i`), for the disjunct
`\E r \in Rounds : SkipRound(p, r)`.

- **Message reads** are over `rcvd[p]`, as the source's `R*` helpers are. Picking a proposal of
  `RProposalsFromProposerAt(p, r)` picks its fields, as in `tendermint_byzantine`.
- **Quorums.** `RExistsPrevoteQuorum`, `RExistsPrecommitQuorum`, `RExistsAnyPrevoteQuorum`,
  `RExistsAnyPrecommitQuorum` and the weak-quorum guard of `SkipRound` (`RExistsWeakQuorumAt`)
  are ghost relations: some `nodeSet` of the quorum's cardinality, every member of which is a
  sender of the messages the source's set holds.
- **Timers.** `timer' = [timer EXCEPT ![p]["k"] = x]` is `timer p tmK := x`.
  `ResetTimersFor(p, r)` is `timer p K := if K = tmPropose then now + TimeoutPropose(r) else OFF`.
- **`OnTimeoutPrecommit`** saves `round[p] + 1` before writing `round`, since TLA+'s updates are
  simultaneous.
- **`FaultyStep`.** `\E m \in Message, c \in Honest : m.sender = p /\ sentTime[m] = OFF /\ …`.
  The port picks the type `t`, the round index `r`, the value `v`, the valid-round index `vr` and
  the honest receiver `c`, with the constraints of `Message` as in `tendermint_byzantine`. It then
  requires the message's time to be `OFF`, and writes its time and `c`'s received set.
- **`Deliver`.** `Available(p) # {}` is the existence of a message whose time is not `OFF`, not
  yet in `rcvd[p]`, with `now ≥` its time. `rcvd[p] \cup Available(p)` adds every message whose
  time is not `OFF` and at most `now`. The extra condition `m \notin rcvd[p]` of `Available` does
  not change the union.
- **`Tick`.**
  - `PendingDeliveries # {}` is the ghost relation `SomePending`.
  - `\A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])` is `DeadlinesAhead`, with
    `DeliveryDeadline` written out.
  - `CanCompute(p)` and `TimerLive(p, k)` are ghost relations with the source's disjuncts in the
    source's order. `CanCompute` restates the guards, as the source does; it is not derived from
    the actions.

## Properties

- **`Agreement`:** `∀ p q, p, q honest → decision p ≠ nil → decision q ≠ nil →
  decision p = decision q`.
- **`Validity`:** `∀ p, p honest → decision p ≠ nil → Valid (decision p)`.

## Liveness

`Termination == TerminationConditions => (\A p \in Honest : <>(decision[p] # nil))`, under
`Spec == Init /\ [][Next]_vars /\ Fairness`. This package does not include it. A liveness package
would be set up as follows.

- **Same model.** It would use the same model, with `Fairness` stated in the temporal goal, as
  `PetersonLiveness` does. For each honest `p` and each honest action `A`, the goal would take
  `◇ □ Enabled (A p) → □ ◇ ⟨A p⟩` as a hypothesis, and likewise for `Deliver p`, for
  `SkipRound p i` for every round index, and for `Tick`. `FaultyStep` is not fair.
- **Stuttering.** A `stutter` action would give `[Next]_vars`.
- **The condition.** `EveryHonestProposesAgain` asks for proposer rounds beyond every bound. It
  cannot hold with a bounded `Rounds`, so a finite check needs a projection, as upstream's
  `MCEveryHonestProposesAgain` does: every honest validator is a proposer within the bound, after
  every round up to some `rMin`. In the unbounded model, the condition is a hypothesis on
  `Proposer`.
- **The clock.** The temporal check needs a finite state graph. `TickUseful` and maximal progress
  keep `now` bounded only together with the round bound. A liveness instance must also leave room
  for the rounds after `GST`, whose timeouts must exceed `2 * Delta`.
- **Instances.** Upstream's MC is `N = 4`, `Faulty = {}`, one value, `GST = 0`. TLC did not finish
  it in 4 hours. The `N = 4` instances here do not close in TLC either (below). So a temporal
  profile at `N = 4` is beyond this machine, and `N = 1` decides in round 0 with no timer firing.
- **The goal** would be `Termination` with the projected condition. Only the honest disjuncts of
  `Next` are needed for the upstream MC's case `Faulty = {}`.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --threads 1
--smt-timeout 3 --timeout 10800`, `tlapm` 1.6.0-pre (`922c3a2`).

- **TLAPS context.** `StateSorts` from `reference/smt/TendermintPartialSyncSmt.tla`:
  - the sorts of the state, with honest rounds, times and deadlines in `Int`;
  - `sentTime` `OFF` off the messages whose round fields are in `-1..MaxRound` (`BoundedMessage`);
  - `rcvd[p] \subseteq BoundedMessage`.
- **Facts.** Every ASSUME of the source, the added `MaxRound \in Int /\ MaxRound >= 0` (`Added`),
  and the sort facts that the Veil model has from its types (`ConstantSorts`: `Proposer` maps
  rounds to validators, `nil \notin Values`).
- **Actions.**
  - Each honest action and `Deliver` is `\E p \in Honest : A(p)`.
  - `SkipRound` is `\E p \in Honest, r \in Rounds : SkipRoundB(p, r)`.
  - `OnTimeoutPrecommit` and `FaultyStep` are the bounded `OnTimeoutPrecommitB` and `FaultyStepB`.
  - `Tick` is `Tick`.

  All 16 actions are mapped.

| SMT time limit | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| 3 s | 33 / 34 (97.1 %) | 33 / 34 (97.1 %) | 0 pp |

All 34 goals (init and 16 actions × 2 properties) were mapped and translated. Veil reported no
translation error and no dropped hypothesis. The two sides fail on the same goal,
`OnPrecommitQuorumValue` × `Agreement`: Veil reports `unknown` (`INCOMPLETE`), and TLAPS times out
at 3 s. `Agreement` alone is not inductive, so this is expected without a strengthening invariant.

## TLC harness

`reference/tlc/MC_TendermintPartialSync.tla` checks the source's own `Init` and `Next`:

- `Rounds <- MCRounds` (`0..MaxRound`) bounds every `r \in Rounds` and the round fields of
  `Message`, so `sentTime`'s domain is finite;
- `Nat <- MCNat` (`0..NatMax`) makes the ASSUMEs on `f`, the timing constants and `Proposer`
  checkable;
- the state constraints `RoundBound` and `ClockBound` (above);
- `Proposer` is `P0` at even rounds and `P1` at odd ones; `Valid(v) == v \in ValidSet`;
- `nil` is a model value; no symmetry and no deadlock check.

Every cfg has `Values = {x, y}`, both valid, and the timing `Delta = 1`, `GST = 1`,
`T0Propose = 2`, `T0Prevote = T0Precommit = 1`, `TDelta = 1`, `NatMax = 2` and `MaxTime = 20`.
With `GST = 1`, a message sent at time 0 may arrive as late as time 2, after a timeout of 1 has
expired, so the timeout actions are reachable at `N = 4` in principle. Within the depths checked
below only `OnTimeoutPropose` fires; `OnTimeoutPrevote` and `OnTimeoutPrecommit` need a deeper
search than this machine completes.

`|Validators| = 3f + 1` admits `N = 1` (`f = 0`) and `N = 4` (`f = 1`) as the small instances.

## TLC and Veil

TLC 2.19, `-workers 1`, `-DTLA-Library=<tlapm stdlib>`. Per-depth TLC counts come from
`levels.sh`. Veil counts come from `validate-protocol`'s `levels`, on the package or on a scratch
copy whose profile names another theory of `Support.lean` with a `maxDepth`, under
`--allow-partial`.

Counts are cumulative distinct states; depth 0 is the initial state.

| Instance | Validators | `MaxRound` | Depths compared | Cumulative distinct states, depth 0 → last | Result |
| --- | --- | --- | --- | --- | --- |
| `n1r1` | `{v1}`, `f = 0` | 1 | 0–8, closed | 1, 3, 5, 9, 15, 21, 23 (fixpoint at 6) | identical; 23 states |
| `n4f0r0` | `{v1..v4}`, `Faulty = {}` | 0 | 0–10 | 1, 3, 11, 37, 113, 327, 893, 2297, 6073, 16613, 44967 | identical at every depth |
| `n4f1r0` | `{v1..v4}`, `Faulty = {v4}` | 0 | 0–5 | 1, 33, 534, 6145, 60974, 545482 | identical at every depth |

Neither `N = 4` instance closes. TLC on `n4f0r0` reached 895,487 distinct states at depth 15
after 10 minutes, and on `n4f1r0` 3,377,076 at depth 7. Veil took 496 s (3.7 GB) for `n4f0r0` to
depth 10 and 5,225 s (7.6 GB) for `n4f1r0` to depth 5. Veil's `levels` also lists the
unexpanded frontier one depth past `maxDepth` (116,973 and 4,217,404); TLC did not finish those
depths, so they are not compared. No property violation was found on either side.

Action coverage (successor counts in Veil's search; 0 means not enabled in any explored state):

| Action | `n1r1` | `n4f0r0` ≤ 10 | `n4f1r0` ≤ 5 |
| --- | --- | --- | --- |
| `Propose` | 2 | 2 | 706,864 |
| `OnTimeoutPropose` | 0 | 8,880 | 376 |
| `OnProposalNoPOL` | 2 | 20,982 | 256,666 |
| `OnProposalWithPOL` | 0 | 0 | 0 |
| `ScheduleTimeoutPrevote` | 2 | 39,096 | 36 |
| `OnPrevoteQuorumValueFirstTime` | 4 | 36,422 | 12 |
| `OnPrevoteQuorumValueLateUpdate` | 0 | 0 | 0 |
| `OnPrevoteQuorumNil` | 0 | 850 | 0 |
| `OnTimeoutPrevote` | 0 | 0 | 0 |
| `ScheduleTimeoutPrecommit` | 4 | 0 | 0 |
| `OnPrecommitQuorumValue` | 8 | 0 | 0 |
| `OnTimeoutPrecommit` | 0 | 0 | 0 |
| `SkipRound` | 0 | 0 | 0 |
| `FaultyStep` | 0 | 0 | 10,380,300 |
| `Deliver` | 0 | 128,864 | 1,514,703 |
| `Tick` | 0 | 3,070 | 13,716 |

Together the three instances fire 11 of the 16 actions. These five never fire on any instance:

- `OnProposalWithPOL` needs a proposal that carries a valid round, and so needs `MaxRound ≥ 1`
  with several validators.
- `OnPrevoteQuorumValueLateUpdate` can fire at round 0. A validator must first reach `precommit`
  without a value quorum, through a nil quorum or a prevote timeout. It must then receive a value
  quorum: with `f = 0` the two quorums cannot coexist, and with `f = 1` the faulty validator's
  prevotes must be delivered later. That is deeper than the `N = 4` searches go.
- `SkipRound` needs `f + 1` validators in a higher round.
- `OnTimeoutPrevote` and `OnTimeoutPrecommit` need more depth than the shallow `N = 4` searches
  reach.

`SkipRound` and `OnTimeoutPrecommit` need `N = 4` with `MaxRound ≥ 1`, and TLC already does not
close on `MaxRound = 0` at `N = 4`. On these five actions the evidence is the SMT comparison,
which covers every action, and a review of the translation against the source.

## validate-protocol

`validate-protocol` on the package profile (`n1r1`) closes exhaustively at 23 states, with the
same per-depth levels as TLC, and `Agreement` and `Validity` hold. It exits 1, because ten
actions are dead on this profile:

- `Deliver`, `FaultyStep`, `OnPrevoteQuorumNil`, `OnPrevoteQuorumValueLateUpdate`,
  `OnProposalWithPOL`, `OnTimeoutPrecommit`, `OnTimeoutPrevote`, `OnTimeoutPropose`, `SkipRound`
  and `Tick`.

With one validator, the proposer's messages reach itself when they are sent, `f = 0` leaves no
faulty sender, and maximal progress stops the clock while the validator can act. A single
validator therefore decides in round 0 before any timer expires.

The profile is the only instance that closes on this machine. The `N = 4` instances above cover
`Deliver`, `FaultyStep`, `Tick`, `OnTimeoutPropose` and `OnPrevoteQuorumNil`, but only to
partial depth. This exit status is a known gap; the hand-off requires a closed search with no
dead action, and no instance here meets that.

## check-invariants

`inveil check-invariants … concrete` on the bare protocol (`Agreement` and `Validity`, no
invariants or hints) generates 51 obligations and proves 50. They cover the initializer and the
16 actions not throwing, initiation, and preservation of each property by each action. The one
it does not prove is `OnPrecommitQuorumValue` × `Agreement`, which the solver reports as
`unknown` after 2.5 s. This is the goal that fails on both sides of the SMT comparison. The run
took 152 s and peaked at 3.7 GB, and exits 1 because of that open obligation.

## Assumption witness

`Support.lean` interprets:

- `node` as `Fin np`, `nodeSet` as `OrdList (Fin np)` with its `TSet` operations
  (`TLA.FinSet.ofLawfulTSet`), `value` as `Fin nv` with `nil` the last value, and `rnd` as `Fin nr`
  with `roundOf i = i - 1` and `MaxRound = nr - 2`;
- `Proposer` as `alternating p0 p1`, and the timing constants as in the cfgs (`smallTiming`).

It proves the generated `Assumptions` for `n1r1Theory`, `n4f0r0Theory` and `n4f1r0Theory`:

- the constant facts by `decide`;
- the set laws from `TLA.LawfulTSet`, as in `ben_or83`;
- `ByzQuorumIntersection` and `WeakQuorumHasHonest` by pigeonhole from those laws
  (`Executable.byzQuorumIntersection`, `Executable.weakQuorumHasHonest`), as the source's comment
  says they hold for `n = 3f + 1`. `decide` cannot evaluate a quantifier over every `OrdList`:
  the kernel does not reduce Veil's enumeration of `OrdList`;
- `QuorumAvailable` with the honest validators as the witness.

All three are registered as `ConfiguredAssumptions`.

## Open issues

- **`validate-protocol` exits 1** on the dead actions of the closed single-validator profile; see
  "validate-protocol".
- **Parity at `N = 4` is shallow** (below); no `N = 4` instance closes on this machine.
- **`MaxRound`** is a bound the source does not have; see "The round bound".
- **`Termination`** is not ported; see "Liveness".

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar` and `TLAPS_LIB` to the
`tlapm` standard library (the directory with `TLAPS.tla`):

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/tendermint_partialsync/TendermintPartialSync.lean benchmark/bft/tendermint_partialsync/smt.toml \
  --jobs 2 --threads 1 --smt-timeout 3 --timeout 10800 --tlapm "$(command -v tlapm)" --out /tmp/tps-smt

inveil validate-protocol benchmark/bft/tendermint_partialsync/inference.json
inveil check-invariants benchmark/bft/tendermint_partialsync/inference.json concrete

# TLC
cd benchmark/bft/tendermint_partialsync/reference/tlc
cp ../TendermintPartialSync.tla . && java -cp "$TLA2TOOLS" -DTLA-Library="$TLAPS_LIB" tlc2.TLC \
  -workers 1 -config MC_n1r1.cfg MC_TendermintPartialSync.tla; rm TendermintPartialSync.tla
./levels.sh n1r1 8
./levels.sh n4f0r0 10
./levels.sh n4f1r0 5
```
