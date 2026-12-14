# TendermintByzantine → Veil

## Status

`TendermintByzantine.lean` ports all of `TendermintByzantine.tla`'s `Spec`:

- the nine honest message actions: `Propose`, `PrevoteNil`, `OnProposalNoPOL`,
  `OnProposalWithPOL`, `OnPrevoteQuorumValueFirstTime`, `OnPrevoteQuorumValueLateUpdate`,
  `OnPrevoteQuorumNil`, `PrecommitNil` and `OnPrecommitQuorumValue`;
- the two honest round changes: `AdvanceRound` and `SkipRound`;
- `FaultyStep`: a faulty validator adds any message of `Message` with itself as the sender.

The properties are the source's `Agreement` and `Validity`. The package holds no invariant, lemma
or hint.

## Source

`reference/TendermintByzantine.tla`, verbatim from circlefin/formal-tendermint, `tendermint/tla/`,
at `0d8a39ee3683c6d0472a4030f6fc337648f0dce1` (Apache-2.0; see
[reference/SOURCE.md](reference/SOURCE.md)). Its author is Hernán Vanzetto. The module
`EXTENDS TLAPS` but contains no proof. Upstream's `TendermintByzantineMC.tla`/`.cfg` are copied
too, but they are not the state-count reference (see "TLC harness" below).

Not read for the port: the refinement modules, the proof modules and the prose about the proofs
(SOURCE.md lists them).

The port added `reference/smt/TendermintByzantineSmt.tla` and `reference/tlc/`
(`MC_TendermintByzantine.tla`, `MC_*.cfg`, `levels.sh`). None of these is upstream.

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `Validators`, `ASSUME ValidatorsNonEmpty` | the sort `node` (nonempty as a sort) |
| `Values`, `nil == CHOOSE v : v \notin Values`, `ValuesOrNil` | the sort `value` is `ValuesOrNil`: `nilValue` is `nil`, every other element is in `Values` |
| `Valid(_)`, `ASSUME ValidIsBoolean` | `immutable relation Valid` (Boolean by its type) |
| `ASSUME ValidNonEmpty == \E v \in Values : Valid(v)` | `[ValidNonEmpty] ∃ v, v ≠ nilValue ∧ Valid v` |
| `Faulty`, `ASSUME FaultyType`, `Honest == Validators \ Faulty` | `immutable relation Faulty`; `Honest` is `¬ Faulty` |
| `ASSUME HonestNonEmpty` | `[HonestNonEmpty]` |
| `Proposer`, `ASSUME ProposerType == Proposer \in [Nat -> Validators]` | `immutable function Proposer : Int → node`, read only at rounds in `0..MaxRound` |
| `ByzQuorum`, `ASSUME ByzQuorumType` | the sort `byzQ`, each element a set of validators through `instantiate bm : Membership node byzQ` (`n ∈ Q`) |
| `ASSUME ByzQuorumIntersection == \A Q1, Q2 \in ByzQuorum : Q1 \cap Q2 \cap Honest # {}` | `[ByzQuorumIntersection] ∀ Q1 Q2 : byzQ, ∃ n, n ∈ Q1 ∧ n ∈ Q2 ∧ ¬ Faulty n` |
| `WeakQuorum`, `ASSUME WeakQuorumType` | the sort `weakQ`, with `wm : Membership node weakQ` |
| `ASSUME WeakQuorumHasHonest` | `[WeakQuorumHasHonest] ∀ W : weakQ, ∃ n, n ∈ W ∧ ¬ Faulty n` |
| `Rounds == Nat`, `Rounds \cup {-1}` | `Int`, bounded by `MaxRound`; the message round fields are indices of the sort `rnd` (below) |
| `Step` | `enum stepKind = { PROPOSE, PREVOTE, PRECOMMIT, DECIDED }` |
| `Range(a, b)` | written out as `a ≤ x ∧ x < b` |

**Quorum sorts are nonempty.** A Veil sort is inhabited, so the port requires at least one
Byzantine quorum and one weak quorum. The source allows `ByzQuorum = {}`, which makes every
quorum action disabled. The intended instantiation (`n = 3f + 1`, quorums the sets of at least
`2f + 1` and `f + 1` validators) has both. This is a restriction of the constants, not of the
behaviour of any instance that has quorums.

**The round bound.** `Rounds == Nat` is unbounded. The port bounds it by the constant `MaxRound`,
as upstream's TLC model does (`Nat <- MCRounds`):

- `Rounds \cup {-1} = -1..MaxRound` is the range of `roundOf : rnd → Int`
  (`[MaxRound_nonneg]`, `[roundOf_range]`, `[roundOf_onto]`, `[roundOf_injective]`: one index per
  round). A message's round and valid-round fields are `rnd` indices. Each quantifier over
  `Rounds` (in `OnPrecommitQuorumValue`, `SkipRound` and `FaultyStep`) ranges over the indices
  whose round is at least 0.
- `AdvanceRound` computes `round[p] + 1`, which a bound on `Rounds` does not limit. The port adds
  `require round p + 1 ≤ MaxRound`. The TLC harness has the same effect through the state
  constraint `RoundBound`, which drops a successor in which an honest validator's round exceeds
  `MaxRound`. `SkipRound` moves to some `r \in Rounds`, so it stays in bounds by itself.

The bounded model is the source's `Next` restricted to states whose rounds are at most `MaxRound`.
A behaviour of the source in which every round stays at most `MaxRound` is a behaviour of the
bounded model, and conversely. A violation of `Agreement` or `Validity` in the source happens in a
finite behaviour, whose rounds are bounded by some `MaxRound`. Hence the source satisfies a
property exactly when the bounded model satisfies it for every `MaxRound ≥ 0`. `MaxRound` is a
free constant of the model (only `0 ≤ MaxRound` is assumed), so a proof of the bounded model is a
proof for every bound.

## State

| TLA+ | Veil |
| --- | --- |
| `round[p]` | `round p : Int` |
| `step[p]` | `step p : stepKind` |
| `locked[p]` (a `LockState` record) | `lockedValue p`, `lockedRound p` |
| `valid[p]` | `validValue p`, `validRound p` |
| `decision[p]` | `decision p` (`nilValue` is `nil`) |
| `Proposal(q, r, v, vr) \in sent` | `proposal q i v j` with `roundOf i = r`, `roundOf j = vr` |
| `Prevote(q, r, v) \in sent` | `prevote q i v` with `roundOf i = r` |
| `Precommit(q, r, v) \in sent` | `precommit q i v` with `roundOf i = r` |

- **Functions on `Honest`.** The source's per-validator variables have domain `Honest`. The Veil
  functions are total. At a faulty validator they keep their initial values, because every honest
  action requires `¬ Faulty p` and `FaultyStep` writes only `sent`. Both properties quantify over
  honest validators only. TLC's and Veil's states therefore correspond one to one.
- **Messages.** `sent` is a set of records. The port keys each message type by its fields, and the
  type field is the relation the message is in. A message is its content, so the three relations
  hold exactly the messages of `sent`.

## Actions

Each honest action has the parameter `p` and `require ¬ Faulty p`, as
`\E p \in Honest : …` does. `FaultyStep` requires `Faulty p`.

- **`round[p]` as a field.** An action that sends a message at `round[p]` picks its index
  `i : rnd` with `roundOf i = round p`. The pick always has a witness, because `round p` stays in
  `0..MaxRound`.
- **`\E prop \in ProposalsFromProposerAt(r)`** picks the fields of the proposal the action reads:
  - `OnProposalNoPOL` picks the value of a proposal whose `validRound` is `-1`.
  - `OnProposalWithPOL` picks its `validRound` `vr` (with `0 ≤ vr < round[p]`, the source's
    `Range(0, round[p])`) and its value.
  - The other actions depend on the proposal only through its value, so they pick the value with
    `∃ vr`, the proposal's valid round.
- **`ExistsPrevoteQuorum(v, r)`, `ExistsPrecommitQuorum(v, r)`** are ghost relations: some
  `Q : byzQ` all of whose members sent the vote. This is `Q \subseteq PrevoteSendersFor(v, r)`.
- **`SkipRound`.** `SendersOfAnyMessageAt(r)` is the disjunction of the three relations at
  round `r`.
- **`Propose`.** `\E v \in IF valid[p].value # nil THEN {valid[p].value} ELSE getValue` is one
  pick whose predicate is that conditional. The message's `validRound` is `valid[p].round`, which
  is `-1` or a round at most `round[p]`, so its index always exists.
- **`OnPrevoteQuorumValueFirstTime`** writes `locked` and `valid` to the same record, as two pairs
  of fields.
- **`FaultyStep`.** `\E m \in Message : m.sender = p /\ sent' = sent \cup {m}`. The port picks the
  type `t : msgType`, the round index `r` (a round of `Rounds`), the value `v` and, for a proposal,
  the valid-round index `vr`:
  - a proposal's value is in `Values` (`v ≠ nilValue`), its `validRound` in `Rounds \cup {-1}`;
  - a prevote's or precommit's `valueID` is in `ValuesOrNil`; these messages have no `validRound`,
    so `vr` is fixed to `-1` for them, and each message has exactly one choice of `(t, r, v, vr)`.

  The added message may already be in `sent`; the step then repeats the state, as in TLA+.

## Properties

- **`Agreement`:** `∀ p q, ¬ Faulty p → ¬ Faulty q → decision p ≠ nil → decision q ≠ nil →
  decision p = decision q`.
- **`Validity`:** `∀ p, ¬ Faulty p → decision p ≠ nil → Valid (decision p)`.

Both are the source's definitions, over `Honest`.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --threads 1
--smt-timeout 3 --timeout 10800`, `tlapm` 1.6.0-pre (`922c3a2`).

- **TLAPS context.** `StateSorts` from `reference/smt/TendermintByzantineSmt.tla`: the sorts of
  the state, with the round fields of `sent` in `-1..MaxRound` (the sort `rnd`) and honest rounds
  in `Int`.
- **Facts.** The source's `ValidNonEmpty`, `HonestNonEmpty`, `ByzQuorumIntersection` and
  `WeakQuorumHasHonest`; the added `MaxRound \in Int /\ MaxRound >= 0` (`Added`); and the sort
  facts that the Veil model has from its types (`ConstantSorts`: `Faulty` and the quorums are sets
  of validators, `Proposer` maps rounds to validators, `nil \notin Values`).
- **Actions.** Each honest action is `\E p \in Honest : A(p)`. `AdvanceRound`, `SkipRound` and
  `FaultyStep` are the bounded `AdvanceRoundB`, `SkipRoundB` and `FaultyStepB`. Each is the
  source's action conjoined with the bound, as in the Veil model. All 12 actions are mapped.

| SMT time limit | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| 3 s | 25 / 26 (96.2 %) | 25 / 26 (96.2 %) | 0 pp |

All 26 goals (init and 12 actions × 2 properties) were mapped and translated. Veil reported no
translation error and no dropped hypothesis. The two sides fail on the same goal:
`OnPrecommitQuorumValue` × `Agreement`. Veil reports `unknown` (`INCOMPLETE`); TLAPS times out
at 3 s. `Agreement` alone is not inductive, so this is expected without a strengthening
invariant.

## TLC harness

Upstream's `TendermintByzantineMC` checks `MCNext`, a restricted next-state relation in which faulty
messages are only at round 0, and reduces by value symmetry. Its state counts are not those of
`Next`. `reference/tlc/MC_TendermintByzantine.tla` checks the source's own `Init` and `Next`:

- `Nat <- MCNat` (`0..MaxRound`) bounds every `r \in Rounds` and the round fields of
  `FaultyStep`'s messages;
- the state constraint `RoundBound` drops a successor in which an honest round exceeds `MaxRound`;
- `ByzQuorum` and `WeakQuorum` are the sets of at least `ByzSize` and `WeakSize` validators;
- `Proposer` is `P0` at even rounds and `P1` at odd ones;
- `Valid(v) == v \in ValidSet`;
- `nil` is a model value; no symmetry and no deadlock check.

**Two valid values.** With one value, `Agreement` holds trivially, because only one value can be
decided. Every instance below has `Values = {x, y}`, both valid, except `MC_n4f1r0v1` (a deeper parity
check) and `MC_n2f1r1` (the closed instance in which `FaultyStep` fires).

**Proposers.** `MC_n4f1r0` has a correct round-0 proposer (`v1`); `MC_n4f1r0b` has the faulty
`v4` as the proposer of round 0, so every proposal of that round is a Byzantine one, possibly
equivocating.

**Quorum sizes.** For `N = 4`, `f = 1` (`Faulty = {v4}`), `ByzSize = 3 = 2f + 1` and
`WeakSize = 2 = f + 1`, upstream's sizes. `MC_n2f0r1` has two honest validators,
`ByzSize = 2` and `WeakSize = 1`. These satisfy the source's ASSUMEs (two sets of both validators
meet, and each nonempty set has an honest member). The source states its quorum axioms directly,
without `N = 3f + 1`, so this is a legitimate instance of the specification.

## TLC and Veil

TLC 2.19, `-workers 1`, `-DTLA-Library=<tlapm stdlib>` (for `TLAPS.tla`). Per-depth TLC counts come
from `levels.sh`, which bounds `TLCGet("level")`. Veil counts come from `validate-protocol`'s
`levels`, on the package or on a scratch copy whose profile names another theory of `Support.lean`
with a `maxDepth`, under `--allow-partial`.

Counts are cumulative distinct states; depth 0 is the initial state.

| Instance | Depths | TLC | Veil | Verdict |
| --- | --- | --- | --- | --- |
| `MC_n2f0r1` (Validators = {v1, v2}, Faulty = {}, Values = {x, y}, MaxRound = 1, Proposer v1, v2) | 0–16, closed | 1, 7, 31, 101, 268, 606, 1195, 2081, 3241, 4563, 5862, 6942, 7676, 8058, 8194, 8220, 8222 | same; 8,222 closed | both hold |
| `MC_n2f1r1` (Validators = {v1, v2}, Faulty = {v2}, ByzSize = WeakSize = 2, Values = {x}, MaxRound = 1, Proposer v1, v2) | 0–22, closed | 1, 18, 157, 887, 3662, 11820, 31169, 69297, 133068, 225035, 340677, 468349, 592460, 698542, 777760, 828796, 856588, 869006, 873377, 874523, 874729, 874751, 874752 | same; 874,752 closed | both hold (trivially: one honest validator, one value) |
| `MC_n4f1r0v1` (Validators = {v1..v4}, Faulty = {v4}, Values = {x}, MaxRound = 0, Proposer v1) | 0–17, closed | 1, 11, 62, 239, 702, 1659, 3277, 5595, 8520, 11910, 15628, 19441, 22889, 25428, 26829, 27357, 27476, 27488 | same; 27,488 closed | both hold |
| `MC_n4f1r0` (as above, Values = {x, y}) | 0–8 | 1, 16, 129, 697, 2817, 9007, 23606, 52131, 99429 | same | no violation on either |
| `MC_n4f1r0b` (as `MC_n4f1r0`, the faulty v4 proposes at round 0) | 0–8 | 1, 14, 101, 501, 1905, 5853, 14998, 32811, 62535 | same | no violation on either |
| `MC_n4f1r1` (as `MC_n4f1r0`, MaxRound = 1, Proposer v1, v2) | 0–6 | 1, 33, 542, 5913, 48234, 313915, 1698241 | same | no violation on either |

TLC closes `MC_n4f1r0` at 851,968 distinct states (depth 22, 10 min 40 s) and `MC_n4f1r0b` at
520,064 (depth 21, 8 min), with no violation. `MC_n4f1r1` does not close: 7.86 M distinct states at
depth 7, and the full search did not finish in 15 minutes.

**Action coverage.**

- **`MC_n2f0r1`** (the validation profile), Veil, distinct successors: `Propose` 692,
  `PrevoteNil` 2,578, `OnProposalNoPOL` 1,646, `OnProposalWithPOL` 198,
  `OnPrevoteQuorumValueFirstTime` 1,288, `OnPrevoteQuorumValueLateUpdate` 1,360,
  `OnPrevoteQuorumNil` 1,056, `PrecommitNil` 5,026, `OnPrecommitQuorumValue` 1,016,
  `AdvanceRound` 1,440, `SkipRound` 1,100. `FaultyStep` never fires: `Faulty = {}`.
- **`MC_n2f1r1`**, closed: every action fires except `SkipRound`. With one honest validator,
  every weak quorum contains it (`WeakQuorumHasHonest`), and it never sends a message at a round
  above its own, so no weak quorum has sent at a higher round. Veil: 11 min, 3.2 GB.
- **`MC_n4f1r0v1`**, closed: every action but `AdvanceRound`, `SkipRound` and
  `OnProposalWithPOL` fires. With `MaxRound = 0` no validator leaves round 0, and a proof of lock
  needs `validRound` in `0..round[p] - 1`.
- **`MC_n4f1r0`**, within depth 8 (Veil): the same; `FaultyStep` and every honest round-0 action
  fire, including `OnPrecommitQuorumValue` (582 distinct successors).
- **`MC_n4f1r0b`**, within depth 8: as `MC_n4f1r0`, and `Propose` does not fire either: the
  proposer of round 0 is the faulty `v4`, so every proposal comes from `FaultyStep`. Honest
  validators decide on a Byzantine proposal (`OnPrecommitQuorumValue` 540).
- **`MC_n4f1r1`**, within depth 6: `AdvanceRound`, `SkipRound` (40,912) and every other action
  fire, except `OnPrecommitQuorumValue` and `OnProposalWithPOL`, which need more steps than
  depth 6. Each fires on another instance above.

Veil's run on `MC_n4f1r1` took 20 minutes and 4.1 GB; depth 7 (7.86 M states in TLC) was not run.

## validate-protocol

The validation profile (`Validate.check.lean`) is `MC_n2f0r1`. `validate-protocol` closes it with
the levels above and no violation, and **exits 1**, because `FaultyStep` is dead there
(`Faulty = {}`).

No closed instance here fires every action:

- `FaultyStep` needs a faulty validator;
- `SkipRound` needs two honest validators (see `MC_n2f1r1` above);
- `AdvanceRound`, `SkipRound` and `OnProposalWithPOL` need `MaxRound ≥ 1`.

The smallest instance with all three, `N = 3` (`Faulty = {v3}`, `ByzSize = 3`, `WeakSize = 2`,
one value, `MaxRound = 1`), did not close in TLC: 4.7 M distinct states, 2 M on the queue, after
15 minutes. With two values `MC_n2f1r1` does not close either (11.8 M states after 20 minutes).

The profile is `MC_n2f0r1`: its properties are not trivial (two honest validators, two values),
and only `FaultyStep` is dead. The closed `MC_n2f1r1` covers `FaultyStep`, and `MC_n4f1r1` covers
all three with a faulty validator, within depth 6.
Every action fires within the parity runs above.

## check-invariants

`inveil check-invariants benchmark/bft/tendermint_byzantine/inference.json concrete`, with no
invariants (only the two properties), 63 s:

- **Result:** 39 obligations (13 initializer and action groups × 3 clauses). 38 are proven and 1
  is `unknown`.
- **Proven:** every `doesNotThrow`, both initiations, `Validity` preservation in every action and
  `Agreement` preservation in every action but one.
- **Unknown:** `Agreement` preservation in `OnPrecommitQuorumValue` (`INCOMPLETE`,
  `PREMISES_INSUFFICIENT`), the goal that neither side of the SMT comparison settles. `Agreement`
  alone is not inductive, so this is expected without a strengthening invariant.

## Assumption witness

`Support.lean` interprets:

- `node` as `Fin np`, `value` as `Fin nv` with `nil` the last value, and `rnd` as `Fin nr` with
  `roundOf i = i - 1` and `MaxRound = nr - 2`;
- `byzQ` and `weakQ` as `SizedQuorum np b`, the sets of at least `b` validators
  (`BitVecAsFinset.Sized`), inhabited by the set of all validators when `b ≤ np` (`SizeFits`);
- `Proposer` as `alternating p0 p1`, `Valid` and `Faulty` as decidable predicates.

It proves the generated `Assumptions` for every theory (`n2f0r1Theory`, `n2f1r1Theory`, `n4f1r0Theory`,
`n4f1r0bTheory`, `n4f1r1Theory`, `n4f1r0v1Theory`): `roundOf_onto` by hand, the others by
`decide`. All are registered as `ConfiguredAssumptions`.

## Open issues

- **The validation profile has no faulty validator**, so `validate-protocol` exits 1 on
  `FaultyStep`; see "validate-protocol".
- **The closed profile cannot exercise the lock rules against a conflicting quorum.** With two
  validators and `ByzQuorum` the set of both, any two quorums are the same set. The Byzantine
  multi-round behaviour is covered only by the shallow `N = 4` parity runs.
- **Quorum sorts are nonempty** (above), a restriction of the constants.
- **`MaxRound`** is a bound the source does not have; see "The round bound".

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar` and `TLAPS_LIB` to the
`tlapm` standard library (the directory with `TLAPS.tla`):

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/tendermint_byzantine/TendermintByzantine.lean benchmark/bft/tendermint_byzantine/smt.toml \
  --jobs 2 --threads 1 --smt-timeout 3 --timeout 10800 --tlapm "$(command -v tlapm)" --out /tmp/tbyz-smt

inveil validate-protocol benchmark/bft/tendermint_byzantine/inference.json
inveil check-invariants benchmark/bft/tendermint_byzantine/inference.json concrete

# TLC
cd benchmark/bft/tendermint_byzantine/reference/tlc
cp ../TendermintByzantine.tla . && java -cp "$TLA2TOOLS" -DTLA-Library="$TLAPS_LIB" tlc2.TLC \
  -workers 1 -config MC_n2f0r1.cfg MC_TendermintByzantine.tla; rm TendermintByzantine.tla
./levels.sh n2f0r1 17
./levels.sh n2f1r1 23
./levels.sh n4f1r0v1 18
./levels.sh n4f1r0 8
./levels.sh n4f1r0b 8
./levels.sh n4f1r1 6
```
