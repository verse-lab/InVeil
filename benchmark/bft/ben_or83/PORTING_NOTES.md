# Ben_or83 → Veil

## Source

[konnov/apalache-examples](https://github.com/konnov/apalache-examples) at
`af360379b7cbcd1e16c1a801ff8ac64eb9aca038`, directory `ben-or83/`:
`Ben_or83.tla`, `typedefs.tla` and `Variants.tla`, copied verbatim to
[`reference/`](reference/SOURCE.md). The upstream checks are Apalache runs of
`MC_n6t1f{0,1,2}`; the TLC instances here are ours (`reference/tlc/`).

| File | Role |
| --- | --- |
| [`BenOr83.lean`](BenOr83.lean) | The protocol, module `BenOr83Concrete`: `Init`, `Step1`–`Step3`, `FaultyStep`, `AgreementInv`. |
| [`Support.lean`](Support.lean) | `concrete.setup`: executable sorts, theories of the instances, choice candidates, the assumption witnesses. |
| [`instance.toml`](instance.toml), [`Validate.check.lean`](Validate.check.lean) | The validation instance, `reference/tlc/MC_n3t0f0.cfg`. |
| [`smt.toml`](smt.toml), [`reference/smt/Ben_or83_smt.tla`](reference/smt/Ben_or83_smt.tla) | TLAPS/Veil SMT comparison mapping. |
| [`reference/tlc/`](reference/tlc/) | TLC instances and the per-depth count script. |

`inference.json` has no `upstream` entry: InVeil's manifest accepts only
`"benchmark": "tlaps-bench"` there (`src/inveil/tlaps.py`), so the source is
recorded here and in `reference/SOURCE.md` instead.

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `N`, `T`, `F` (`Int`) | `immutable individual nN tT fF : Int` (a capitalised single letter is an implicit variable in Veil) |
| `CORRECT`, `FAULTY` (sets of replicas) | `immutable individual CORRECT FAULTY : replicaSet`, sort `replica` |
| `ALL == CORRECT \union FAULTY` | `setUnion CORRECT FAULTY` |
| `ROUNDS` (set of `Int`) | the range of `immutable function roundOf : roundIdx → Int` |
| `VALUES == {0, 1}`, `NO_DECISION == -1` | `immutable individual val0 val1 NO_DECISION : val` |
| `S1`, `S2`, `S3` | `enum STEP = {S1, S2, S3}` |
| `ASSUME N > 5 * T /\ Cardinality(CORRECT) = N - F /\ Cardinality(FAULTY) = F` | `[NT]`, `[card_CORRECT]`, `[card_FAULTY]` |
| `ASSUME 1 \in ROUNDS` | `[one_in_ROUNDS] ∃ i, roundOf i = 1` |
| `ASSUME NO_DECISION \notin VALUES` | `[NO_DECISION_not_value]` |
| — | `[F_le_T] fF ≤ tT` (added, see below) |
| `0 # 1` | `[VALUES_distinct]` |
| — | `[roundOf_injective]`: each round has one index |

**Added assumption `F ≤ T`.** The source's ASSUMEs do not bound the actual
number of faulty replicas `F` by `T`, which the source describes as "an
upper bound on the number of faulty replicas". Without it `AgreementInv` is
false: on `MC_n3t0f1` (N = 3, T = 0, F = 1) TLC and Veil both find a
violation at depth 7 (below). A benchmark whose property is false for
admissible constants has no inductive invariant, so the model assumes
`fF ≤ tT`. The validation and parity instances satisfy it; the
known-violation run uses a copy of the model without it.

`CORRECT ∩ FAULTY = {}` is not assumed upstream and is not added. All
compared instances use disjoint sets. A 7-minute TLC random simulation
(`-simulate`, depth 40, about 123 million states) of N = 6, T = 1, F = 1
with `FAULTY = {r4} ⊆ CORRECT` and ROUNDS = 1..3 found no violation; that is
not a proof that overlapping sets are safe.

**Finite sets.** Sets of replicas are the sort `replicaSet` with
`instantiate rs : TLA.FinSet replica replicaSet`
([`VeilRefinement/TLA/FinSet.lean`](../../../VeilRefinement/TLA/FinSet.lean)):
membership, `\cap` and `Cardinality` as an `Int`. `TLA.FinSet` has no
union, so `setUnion` is a model function. The laws are the model's own assumptions (`set_*`): extensionality and the
members of `\cap` (`TLA.LawfulFinSet`) and of `setUnion`, `Cardinality`
non-negative, and three laws `TLA.LawfulTSet` states for TLA+'s finite sets
([`VeilRefinement/TLA/FiniteSets.lean`](../../../VeilRefinement/TLA/FiniteSets.lean)):
`Cardinality(S) = 0` exactly when `S` has no member,
`|A ∪ B| + |A ∩ B| = |A| + |B|` and `A ⊆ B ⇒ |A| ≤ |B|`. Each is a law of
every finite set, proved for the executable `OrdList` sets in
`Support.lean`; none mentions the protocol's state, `N`, `T` or `F`. The
model uses no `{}`, insertion or removal, so their laws are not stated. The
last three laws go beyond the operations' membership laws: they state what
TLA+'s `Cardinality` means for the sets the model builds, which the solver
cannot derive from membership alone.

## State

| TLA+ | Veil |
| --- | --- |
| `value \in [CORRECT -> Int]` | `function value : replica → val` |
| `decision \in [CORRECT -> Int]` | `function decision : replica → val` |
| `round \in [CORRECT -> Int]` | `function round : replica → Int` |
| `step \in [CORRECT -> STEP]` | `function step : replica → STEP` |
| `msgs1[r]` ∋ `M1(src, r, v)` | `relation msgs1 : roundIdx → replica → val → Bool`, `msgs1 i src v` with `roundOf i = r` |
| `msgs2[r]` ∋ `D2(src, r, v)` | `relation msgs2D : roundIdx → replica → val → Bool` |
| `msgs2[r]` ∋ `Q2(src, r)` | `relation msgs2Q : roundIdx → replica → Bool` |

- **Values.** Values and decisions are only compared and used as keys, so
  they are the abstract sort `val`, with `0`, `1`, `-1` as the three distinct
  constants `val0`, `val1`, `NO_DECISION` (encodings.md, "Equality or order
  only"). Every value the source stores is one of these.
- **Messages by round index.** The source's `msgs1` and `msgs2` are
  functions on `ROUNDS`. Since `roundOf` is a bijection from `roundIdx` onto
  `ROUNDS`, they are relations keyed by the index. A step of replica `id`
  first chooses the index `i` with `roundOf i = round[id]`; outside `ROUNDS`
  there is none and the step is disabled, where TLC would apply `msgs1` outside its domain
  (unreachable: `round[id]` starts at `1 ∈ ROUNDS` and becomes `r + 1` only
  when `r + 1 \in ROUNDS`). Keying by `Int` rounds would make every
  initialization a write over all integers, which the explicit-state checker
  refuses (it cannot compare such fields).
- **Message round field.** Every message added to `msgs1[r]` or `msgs2[r]`
  has round field `r`, and nothing reads the field, so it is the key.
- **Non-correct replicas.** The source's functions have domain `CORRECT`. The
  Veil functions are total; at replicas outside `CORRECT` they keep their
  initial values (`val0`, `NO_DECISION`, `1`, `S1`), since every action
  writes only at `id \in CORRECT`. Distinct states correspond one to one.

## Init and actions

`Init`: `value \in [CORRECT -> VALUES]` is the choice of the set `ones ⊆
CORRECT` of replicas whose value is 1 (a bijection), the other fields are
constant, and every message relation is empty. `InitWithFaults` is not used
by the source's `Next`/`Init` and is not translated.

`Next == CorrectStep \/ FaultyStep`, `CorrectStep == \E id \in CORRECT :
Step1(id) \/ Step2(id) \/ Step3(id)`: one action per step, each with
parameter `id` and guard `id ∈ CORRECT`. `FaultyStep`'s `\E r \in ROUNDS` is
its parameter `i : roundIdx`.

- **`\E received \in SUBSET msgs1[r]` (Step2).** `received` is determined by
  the set `rcv_v` of the senders of its value-`v` messages, for `v ∈ VALUES`,
  and every pair of subsets of the senders in `msgs1[r]` arises from one
  `received` (all messages in `msgs1[r]` have values in `VALUES`). So the
  choice is two `replicaSet` choices `rcv0`, `rcv1`.
  `Senders1(received) = ALL ∩ (rcv0 ∪ rcv1)` and
  `Weights[v] = Cardinality(ALL ∩ rcv_v)`.
- **Step2's branches.** `\E v \in VALUES : 2 * Weights[v] > N + T` sends
  `D2(id, r, v)` for a nondeterministically chosen such `v` (both values can
  qualify); otherwise `Q2(id, r)`.
- **`\E received \in SUBSET msgs2[r]` (Step3).** Likewise, three choices: the
  senders of `D2` messages with value 0 and with value 1, and of `Q2`
  messages. `Senders2(received)` is `ALL ∩` their union, and the guard is
  the source's `= N - T` (Step2's is `>=`).
- **Step3's branches.** `\E v \in VALUES : Weights[v] >= T + 1` sets
  `value[id]` to a chosen such `v` and decides it when
  `2 * Weights[v] > N + T`; otherwise `value[id]` is a chosen `next_v`.
  `r + 1 \in ROUNDS` is `∃ j, roundOf j = round id + 1`.
- **FaultyStep.** `F1 ⊆ [src: FAULTY, r: {r}, v: VALUES]` is the pair of
  sets of its senders per value, each a subset of `FAULTY`; `F2D` and `F2Q`
  likewise (three sets). The messages are added to round `r`'s relations.

Every assignment reads only pre-state values, as the source's simultaneous
updates do. Unassigned fields are `UNCHANGED`.

## Property

`AgreementInv == \A id1, id2 \in CORRECT : decision[id1] = NO_DECISION \/
decision[id2] = NO_DECISION \/ decision[id1] = decision[id2]` is
`safety [AgreementInv]`. `FinalityInv` (an action property) and the
examples `DecisionEx`, `AllDecisionEx` are not translated.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), 3 s per
SMT attempt, `--jobs 3 --threads 1`, `tlapm` 1.6.0-pre (`922c3a2`). The TLAPS
context is `StateSorts` from `reference/smt/Ben_or83_smt.tla`: the Veil field
sorts (functions on `CORRECT`, `msgs1` and `msgs2` functions on `ROUNDS`
whose messages have round field `r`) and nothing about reachable states;
its facts are the named source ASSUMEs, `F <= T` and the constants' sorts.

| | Proved | Goals |
| --- | --- | --- |
| Veil | 4 (80 %) | init, Step1, Step2, FaultyStep; Step3 `unknown` (solver timeout) |
| TLAPS | 4 (80 %) | init, Step1, Step2, FaultyStep; Step3 timeout |

All 5 matched goals translated, with no translation errors and no dropped
hypotheses; the 5 Veil-only `doesNotThrow` goals were proven. The gap is 0
percentage points and the two sides agree goal by goal. `AgreementInv` is not
inductive by itself, so Step3 is expected to stay open on both sides:
`inveil check-invariants benchmark/bft/ben_or83/inference.json concrete`
reports `not_inductive`: 1 of the 5 `AgreementInv` obligations fails, `Step3 / AgreementInv`, and the other
goals proven.

## TLC and Veil

TLC 2.19 (`$TLA2TOOLS`), `-workers 1`, per-depth counts from runs bounded
by `CONSTRAINT TLCGet("level") <= d` (`reference/tlc/levels.sh`), no
`SYMMETRY` or `VIEW`, `CHECK_DEADLOCK FALSE`. Veil: `validate-protocol`
(its `levels`) on the package or on a copy with another theory and
`maxDepth`, and for the larger depths of `MC_n6t1f1`
`inveil run-model --mode bfs --max-depth d`, whose `explored_states`
includes the frontier and so counts the states through depth `d + 1`.
Counts are cumulative distinct states through each depth; depth 0 is the
initial states.

| Instance | Depths | TLC | Veil | Verdict |
| --- | --- | --- | --- | --- |
| `MC_n3t0f0` (N=3, T=0, F=0, ROUNDS=1..2) | 0–15, closed | 8, 32, 56, 64, 88, 112, 120, 144, 192, 248, 296, 320, 328, 352, 376, 384 | same | `AgreementInv` holds on both |
| `MC_n6t1f1` (N=6, T=1, F=1, ROUNDS=1..2) | 0–4 compared (TLC run to 7) | 32, 2176, 43168, 217088, 544608 (then 862080, 1035904, 1669376) | 32, 2176, 43168, 217088, 544608 | no violation on either |
| `MC_n6t1f1_silent` (N=6, T=1, F=1, ROUNDS=1..2), faulty replica silent: `NEXT CorrectStep` / model without `FaultyStep` | 0–25, closed | 32, 192, 512, 832, 992, 1024, 1184, 1504, 1824, 1984, 2016, 2276, 3456, 7016, 14756, 27208, 42148, 55308, 63488, 66748, 67400, 70660, 77180, 83700, 86960, 87612 | same | `AgreementInv` holds on both |
| `MC_n3t0f1` (N=3, T=0, F=1), model without `F_le_T` | 0–6 | 4, 260, 4604, 12540, 16608, 23696, 28628 | same | `AgreementInv` violated at depth 7 on both |
| N=3, T=1, F=1, ROUNDS=1..2, `N > 5T` dropped on both sides (diagnostic) | 0–12, closed | 4, 260, 4604, 12740, 23436, 44772, 81064, 135768, 205440, 281400, 352000, 420632, 467904 | same | no violation on either |

- **`MC_n3t0f0`** is the validation profile. Both searches close with 384
  states; Veil reports `exhaustive: true` and every action fires
  (`FaultyStep` 768, `Step1` 312, `Step2` 192, `Step3` 216 generated states).
  `FAULTY` is empty, so `FaultyStep` only stutters here, and with T = 0 the
  thresholds `N - T` and `T + 1` are `|ALL|` and 1.
- **`MC_n6t1f1`** has upstream's sizes (upstream uses ROUNDS = 1..3). It
  does not close in reach of either checker: TLC with 4 workers had 12.6
  million distinct states and 5.4 million in its queue at depth 13 after 20
  minutes; the interpreted Veil search is slower still. Within depth 4 only
  `Step1` and `FaultyStep` fire.
- **`MC_n6t1f1_silent`** is the closing F = 1 instance: N = 6, T = 1, F = 1
  with the faulty replica `r5` silent. On the TLC side `NEXT` is the
  source's `CorrectStep` (`Next` without `FaultyStep`); on the Veil side it
  is a scratch copy of the package with the `FaultyStep` action removed and
  the profile `#model_check { replica := Fin 6, replicaSet := OrdList (Fin
  6), val := Fin 3, roundIdx := Fin 2 } { n6t1f1Theory with }`. Its behaviors
  are a subset of the source's. Both close with 87,612 states at depth 25
  (TLC: 2.5 minutes; Veil `validate-protocol`: exit 0, exhaustive, about 11
  minutes), with identical levels and identical states generated per action
  (`Step1` 132,420, `Step2` 54,720, `Step3` 129,860 on both). TLC's coverage
  (`-coverage`) shows the branches the profile never takes: Step2's `Q2`
  branch (33,600 successors; its `D2` branch 21,120), Step3's coin branch
  (125,000 successors) and Step3 blocked by `r + 1 \in ROUNDS` (false on
  135,120 of 264,980 evaluations). Step3's (a) branch without a decision
  (`ELSE decision' = decision`) is never taken: with the faulty replica silent,
  Step2 and Step3 must hear from all five correct replicas, so in a round
  every correct replica sees the same step-1 messages and all five send `D2`
  for the same value or all send `Q2`; Step3 then counts 5 D-messages (and
  decides) or none. It is not the validation profile:
  the package's model cannot keep the faulty replica silent (`FaultyStep` may
  always send), and with `FaultyStep` the instance does not close (TLC
  without symmetry passed 177,000 states and was still growing after 25
  minutes with the faulty replica sending everything; the review's 189,528
  uses symmetry over `CORRECT`, which Veil does not have). So the profile
  stays `MC_n3t0f0`, and this run is the F = 1 parity evidence; `FaultyStep`
  itself is compared on `MC_n3t0f1` and `MC_n6t1f1`.
- **`MC_n3t0f1`** exercises `FaultyStep` with a faulty replica and
  `F > T`. The counts agree through depth 6, and both find the violation in
  a 7-step trace with `Step1` twice, `FaultyStep`, `Step2` twice and `Step3`
  twice (Veil: `Step1(r0)`, `FaultyStep(round 1)`, `Step1(r1)`,
  `Step2(r1)`, `Step2(r0)`, `Step3(r1)`, `Step3(r0)`). The faulty `r2` sends
  both values in both message kinds, `r1` decides 1 and `r0` decides 0.
- **The diagnostic** covers T ≥ 1 on a closed search: `ASSUME N > 5 * T` is
  removed from a scratch copy of `Ben_or83.tla` and `[NT]` from a copy of
  the model, so that `N - T = 2 < |ALL| = 3` and Step2's `>=` and Step3's `=`
  can differ, with an active faulty replica. All four actions fire
  (`Step2` 1,122,944 and `Step3` 1,071,104 generated states).

The initial counts are `2^|CORRECT|` (8, 32, 4, 4), as `value \in [CORRECT ->
VALUES]` requires.

## The cardinality encoding, and lessons for the other BFT ports

The older BFT ports in `benchmark/TLAPS-Bench` (bcastByz, bosco, …) use Veil's
`TSet` for sets of processes, and their SMT obligations do not translate:
`TSet`'s class fields give `Application type mismatch`, and its
`DecidableEq` gives `incorrect number of universe levels` (see
`benchmark/TLAPS-Bench/tlaplus_examples_bcastByz/PORTING_NOTES.md`). This port
uses `TLA.FinSet` instead, and every goal translates (*SMT comparison*
above). What made it work:

- **One abstract set sort per element sort.** `type replicaSet` with
  `instantiate rs : TLA.FinSet replica replicaSet`: membership, `\cap` and
  `Cardinality` (an `Int`) are uninterpreted first-order functions to the
  solver. A missing operation (`\union`) is an `immutable function` of the
  model with its membership law.
- **The laws are the model's own `assumption`s**, with typed binders
  (`∀ (a b : replicaSet)`), and only those the model uses. Membership laws
  alone do not determine `Cardinality`; the model states three laws that
  hold for every finite set (`Cardinality(S) = 0` iff `S` is empty,
  `|A ∪ B| + |A ∩ B| = |A| + |B|`, `A ⊆ B ⇒ |A| ≤ |B|`). They mention no
  state, constant or threshold of the protocol.
- **A threshold guard over a chosen subset** (`\E received \in SUBSET
  msgs[r] : Cardinality(Senders(received)) >= N - T`) is a choice of a
  `replicaSet` per message shape, bounded by membership in the message
  relation, followed by `assume` on `FinSet.card` of the set the source
  counts. With a finite instance the choice enumerates every subset, as
  TLC does.
- **Rounds keyed by a sort.** Message relations indexed by an `Int` round
  would be initialized at every integer, which the explicit-state checker
  refuses. A sort of round indices with an injective `roundOf : idx → Int`
  keeps the source's arithmetic on rounds and gives the checker a finite key.
- **Executable sets.** `Support.lean` interprets `replicaSet` as
  `OrdList (Fin n)` through `TLA.FinSet.ofLawfulTSet`, and proves every law
  from `TLA.LawfulTSet` (the `ConfiguredAssumptions` witness), because the
  checker cannot decide laws quantified over an infinite carrier.
- **Thresholds are first-order arithmetic.** `2 * w > N + T` and
  `w >= T + 1` stay linear integer arithmetic over the `Int` constants.

## Assumption witness

`Support.lean` proves the model's generated `Assumptions` for the
`n3t0f0Theory` and `n6t1f1Theory` theories (`n3t0f0Assumptions`,
`n6t1f1Assumptions`; numeric facts by `decide`, set laws from
`TLA.FinSet.ofLawfulTSet_lawful` and `TLA.LawfulTSet`), and registers them as
`ConfiguredAssumptions`; their axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/ben_or83/BenOr83.lean benchmark/bft/ben_or83/smt.toml \
  --jobs 3 --threads 1 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out /tmp/benor-smt
inveil check-invariants benchmark/bft/ben_or83/inference.json concrete

# TLC: a closed run, then per-depth counts
cd benchmark/bft/ben_or83/reference/tlc
java -DTLA-Library=.. -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config MC_n3t0f0.cfg MC_n3t0f0.tla
./levels.sh n3t0f0 16
./levels.sh n6t1f1 7
./levels.sh n3t0f1 7
./levels.sh n6t1f1_silent 25
cd -

# Veil
inveil validate-protocol benchmark/bft/ben_or83/inference.json --output validation.json
```

The other Veil rows run on a copy of the package (the copy's
`inference.json` names the copied files):

- `MC_n6t1f1`: profile `#model_check { replica := Fin 6, replicaSet :=
  OrdList (Fin 6), val := Fin 3, roundIdx := Fin 2 } { n6t1f1Theory with }
  (maxDepth := 2)` under `validate-protocol --allow-partial`, and
  `inveil run-model` with `--max-depth 3` and `4` on a cfg like
  `instance.toml` with `replica = { size = 6 }` and
  `theory = "BenOr83Concrete.n6t1f1Theory"`.
- `MC_n6t1f1_silent`: remove the `FaultyStep` action from the model copy,
  and use the profile and cfg of `MC_n6t1f1` (`theory =
  "BenOr83Concrete.n6t1f1Theory"`, `replica = { size = 6 }`) under plain
  `validate-protocol`, which closes.
- `MC_n3t0f1`: remove `[F_le_T]` from the model copy, drop the witness
  theorems and instances from the Support copy, add
  `abbrev n3t0f1Theory : ConfiguredTheory 3 2 := theoryOf 3 2 0 1 ⟨[0, 1], by decide⟩ ⟨[2], by decide⟩`
  and use it in the profile.
- The diagnostic: likewise with `[NT]` removed and
  `theoryOf 3 2 1 1 ⟨[0, 1], by decide⟩ ⟨[2], by decide⟩`; on the TLC side
  a copy of `Ben_or83.tla` without `N > 5 * T` and an `MC` module like
  `MC_n3t0f1` with `MCT == 1`.
