# TendermintAcc_004_draft → Veil: Agreement and Validity

## Source

`reference/TendermintAcc_004_draft.tla` and `reference/typedefs.tla`,
verbatim from cometbft/cometbft at `05dbaef8511712aabd088fcf91cc2ca1151452b3`,
`spec/light-client/accountability/` (see [reference/SOURCE.md](reference/SOURCE.md)).
The ported properties are `Agreement` and `Validity`, with at most `T` faulty
processes. The source's third property, `Accountability`, is the property of
[`../tendermint_accountability`](../tendermint_accountability/PORTING_NOTES.md),
from the same source: with at most `T` faulty processes it is `Agreement` again
(its second disjunct needs `T + 1` faulty processes), and upstream checks it with
more faulty processes than that. This package was `tendermint_accountability`
before an independent review split it in two. The
other operators of the module's last section (`NoAmnesia`, `NoEquivocation`,
`NoAgreement`, `AgreementOrAmnesia`, `ShowMeAmnesiaWithoutEquivocation`,
`AmnesiaImpliesEquivocation`, `NeverUndecidedInMaxRound`) are test
predicates for Apalache runs (some are meant to be violated) and are not
ported. The inductive invariant of the same directory
(`TendermintAccInv_004_draft.tla`) and Konnov's single-height version with its
TLAPS proof were not read.

Files added by the port (not upstream): `reference/smt/TendermintAgreementSmt.tla`
and `reference/tlc/` (`MC_*.tla`/`.cfg`, `levels.sh`).

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `Corr`, `Faulty` | `immutable individual Corr Faulty : procSet`, finite sets of the sort `proc` (`TLA.FinSet proc procSet`) |
| `AllProcs == Corr \union Faulty` | the whole sort `proc`, also as the set `AllProcs` (`[AllProcs_all]`, `[proc_Corr_or_Faulty]`) |
| `N`, `T` | `nN`, `tT : Int` (a capitalised single letter is an implicit variable in Veil) |
| `ValidValues`, `InvalidValues` | relations on the sort `value` |
| `NilValue == "None"`, `ValuesOrNil` | the constant `NilValue : value`; the sort `value` is `ValuesOrNil` (`[value_ValuesOrNil]`, `[NilValue_not_value]`) |
| `MaxRound`, `Rounds == 0..MaxRound`, `NilRound == -1`, `RoundsOrNil` | `MaxRound : Int`; `RoundsOrNil` is the range of the injective `roundOf : rnd → Int` (`[roundOf_range]`, `[roundOf_onto]`, `[roundOf_injective]`) |
| `Proposer \in [Rounds -> AllProcs]` | `Proposer : Int → proc`, read only at rounds of `Rounds` |
| `Cardinality` (of sets of processes) | `FinSet.card`; `\union` is the theory function `setUnion` |
| `THRESHOLD1`, `THRESHOLD2` | `tT + 1`, `2 * tT + 1`, written out |
| `Id(v)`, `IsValid(v)` | `v`, `ValidValues v` |

Assumptions:

- `ASSUME N = Cardinality(Corr \union Faulty)` is `[N_card]`.
- Added, not upstream ASSUMEs:
  - `[N_3T1] nN = 3 * tT + 1`. The thresholds' comment says "a quorum when having
    N > 3 * T", and the thresholds `2T + 1` and `T + 1` are those of `N = 3T + 1`.
    Not every upstream instance has `N = 3T + 1`: `MC_n5_f1` and `MC_n5_f2` have
    N = 5, T = 1, and `MC_n6_f1` sets N = 4 with six processes (so it does not
    satisfy the source's own ASSUME). `N > 3T` alone does not make `Agreement`
    true: two quorums of `2T + 1` need not meet in a correct process when
    `N > 3T + 1`, and the review's TLC run on the source with N = 5, T = 1 and one
    faulty process violates `Accountability`, hence `Agreement` (6.54 M states).
  - `[Faulty_le_T] FinSet.card Faulty ≤ tT`. `T` is described as "an upper bound
    on the number of Byzantine processes", and `Agreement` is false without it:
    upstream's `MC_n4_f2` and `MC_n4_f3` set `|Faulty| > T` to show `Agreement`
    violated and `Accountability` holding (TLC finds the violation at depth 7 on
    `../tendermint_accountability/reference/tlc/MC_n4f2r0f_fam`).
  - `[Corr_Faulty_disjoint]`: "the set of correct processes" and "the set of
    Byzantine processes", disjoint in every upstream instance. The review found
    `Agreement` and `Validity` still hold on the source without it; it is kept as
    upstream's instances have it.
  - `[MaxRound_nonneg]`: `Rounds` contains the initial round 0.
- Encoding assumptions (the sorts are the TLA+ sets): `[AllProcs_all]`,
  `[proc_Corr_or_Faulty]`, `[value_ValuesOrNil]`, `[NilValue_not_value]`,
  the three `roundOf` facts, and `[propMsg_onto]`/`[preMsg_onto]` (below).
- Finite-set laws, as in ben_or83: extensionality, the members of `\cap`
  (`FinSet.inter`) and of `\union` (`setUnion`), `card ≥ 0`, `card = 0` iff
  empty, `|A ∪ B| + |A ∩ B| = |A| + |B|`, and `A ⊆ B ⇒ |A| ≤ |B|`.

## State

| TLA+ | Veil |
| --- | --- |
| `round`, `step`, `decision`, `lockedValue`, `lockedRound`, `validValue`, `validRound` (functions on `Corr`) | total functions on `proc`; outside `Corr` they keep their initial values and no property reads them |
| `msgsPropose[r]` ∋ `[type \|-> "PROPOSAL", src \|-> q, round \|-> r, proposal \|-> v, validRound \|-> vr]` | `msgsPropose i q v j` with `roundOf i = r`, `roundOf j = vr` |
| `msgsPrevote[r]`, `msgsPrecommit[r]` ∋ `[type, src \|-> q, round \|-> r, id \|-> v]` | `msgsPrevote i q v`, `msgsPrecommit i q v` |
| `evidencePropose`, `evidencePrevote`, `evidencePrecommit` | relations with the same keys |
| `action` | `actionTaken : actionLabel` (an enum of `"Init"` and the ten action names) |

The `type` field of a message is the relation it is in. A message in
`msgsX[r]` has round field `r`: `Init` requires `BenignRoundsInMessages` and
every broadcast is at the sender's round. So the relation's first index is
both the function's argument and the record's round field.

## Init and actions

- `Init`: the correct processes' fields as upstream; `msgsPropose \in [Rounds ->
  SUBSET AllFaultyProposals]` with `BenignRoundsInMessages` is the choice of a
  `propMsgSet` whose keys all have a round in `Rounds`, a `Faulty` sender and a
  proposal in `Values` (likewise for prevotes and precommits); evidence empty.
- `Next == \E p \in Corr: A1(p) \/ ... \/ A10(p)`: one Veil action per
  disjunct, with the parameter `p` and the guard `FinSet.mem p Corr`. The
  source text of each action is a comment above it.
- **Sets of messages.** `\E S \in SUBSET msgsX[r]` (evidence in
  `UponQuorumOfPrevotesAny`, `UponQuorumOfPrecommitsAny`, `OnRoundCatchup`) is
  the choice of a set of message keys: the sorts `propMsg` and `preMsg` with
  field projections (`propRound`, `propSrc`, …), every combination of field
  values being some key's (`[propMsg_onto]`, `[preMsg_onto]`). A set `S` of
  messages is the set of the messages with the fields of its keys.
- **Cardinalities.** `{m.src : m \in S}` and `{m \in msgsX[r] : m.id = v}` are
  chosen `procSet`s defined by membership (`∀ q, q ∈ s ↔ …`). The messages of
  `{m \in msgsPrevote[vr] : m.id = v}` differ exactly in their `src`, so its
  cardinality is that of its senders.
- `StartRound(p, r)` is inlined in its two callers.
- `UNCHANGED` is implicit.

## Properties

- `Agreement` and `Validity`, as upstream, as `safety` clauses.
- `Accountability`, `EquivocationBy` and `AmnesiaBy` are not ported here (see
  *Source*). The evidence variables, which only they read, are kept: the
  actions write them, and keeping them keeps the state one-to-one with the
  source's (the TLC counts below include them).

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), 3 s per
SMT attempt, `--jobs 3 --threads 1`, `tlapm` 1.6.0-pre (`922c3a2`), this
server. The TLAPS context is `StateSorts` from
`reference/smt/TendermintAgreementSmt.tla`: the Veil field sorts (functions on
`Corr`, the message functions on `Rounds` whose messages have round field
`r`, evidence sets of messages) and nothing about reachable states. Its facts
are the named source ASSUME (`SourceN`), the added assumptions (`Added`) and
the constants' sorts (`ConstantSorts`). Each action is `\E p \in Corr : A(p)`.

| | Proved | Open |
| --- | --- | --- |
| Veil | 21 / 22 (95.5 %) | `UponProposalInPrecommitNoDecision` / `Agreement`: `unknown` (solver timeout) |
| TLAPS | 20 / 22 (90.9 %) | the same goal (timeout), and `OnQuorumOfNilPrevotes` / `Validity` (TLAPS internal timeout: 5.0 s on the 3 s budget) |

All 22 matched goals (init and 10 actions × 2 properties) translated, with no
translation errors, no dropped hypotheses and no unmapped Veil goal. The one
disagreement, `OnQuorumOfNilPrevotes` / `Validity`, is a TLAPS internal
timeout, not a refutation: the action does not write `decision`, and Veil
proves the goal. The gap (4.5 percentage points) is that goal, and it is why
the script exits 1. The goal both leave open is the step where a process
decides: `Agreement` is not inductive by itself. The other actions do not
write `decision`, and `Validity` holds by `ValidValues v`.

## TLC and Veil

TLC 2.19 (`$TLA2TOOLS`), `-workers 1`, no `SYMMETRY` or `VIEW`, `CHECK_DEADLOCK FALSE`, on
`reference/tlc/MC_*.tla`: each `EXTENDS TendermintAcc_004_draft` and fixes the constants. Upstream's
`MC_n4_f1.tla` and the like leave `Proposer` arbitrary and let Apalache choose it
(`ConstInit == Proposer \in [Rounds -> AllProcs]`), but TLC needs a fixed function. The harnesses
cover a correct and a faulty round-0 proposer.

All harnesses have N = 4, T = 1 and InvalidValues = {}. The MaxRound = 0 ones have **two valid
values**, `{v0, v1}`: with one, every decision is `v0` and `Agreement` holds trivially. Per-depth
counts come from `levels.sh`, which bounds `TLCGet("level")`. Veil counts come from
`validate-protocol`'s `levels` and from `run-model --mode bfs --max-depth d`, whose
`explored_states` counts the states through depth `d + 1` (the frontier is generated in full).
Counts are cumulative distinct states; depth 0 is the initial states.

| Instance | TLC | Veil | Verdict |
| --- | --- | --- | --- |
| `MC_n4f0r0c`: Corr = {c0..c3}, Faulty = {}, MaxRound = 0, Proposer = <<c0>> (**the validation profile**) | depths 0–14, closed: 1, 6, 29, 90, 168, 360, 1232, 2900, 5190, 7722, 10368, 12840, 14480, 15214, 15438 | identical, closed (`validate-protocol`) | both hold on both |
| `MC_n4f1r0c`: Corr = {c0, c1, c2}, Faulty = {f3}, MaxRound = 0, Proposer = <<c0>> (correct) | depths 0–11, closed: 256, 1280, 5120, 12416, 29376, 100672, 204480, 313152, 413440, 491776, 526400, 536768 | 29,376 through depth 4 (`run-model --max-depth 3`); 100,672 through depth 5 (an interpreted `validate-protocol` run stopped after 85 min) | TLC: both hold |
| `MC_n4f1r0f`: as above with Proposer = <<f3>> (faulty) | depths 0–10, closed: 256, 1792, 6784, 21312, 110592, 244416, 383376, 512112, 615504, 662112, 676368 | 110,592 through depth 4 (`run-model --max-depth 3`) | TLC: both hold |
| `MC_n4f0r1v1`: Corr = {c0..c3}, Faulty = {}, **one** valid value, MaxRound = 1, Proposer = <<c0, c1>> | 1, 5, 18, 49, 91, 190, 627, 1465, 2815 (depths 0–8); 220,673 through depth 12 | identical; 220,673 through depth 12 | no violation on either |

- **Why the profile has no faulty process.** With a faulty process and two valid values, MaxRound = 0
  has 256 initial states and over half a million reachable ones (`MC_n4f1r0c`, `MC_n4f1r0f`). TLC
  closes them in 2–3 minutes, but Veil's interpreted search, which `validate-protocol` runs, does
  about 35 states/s on them (the evidence choices: every subset of a round's messages): an interpreted
  run of `MC_n4f1r0c` completed depth 4 in 85 minutes, so closing it would take over four hours. The
  profile keeps two valid values and closes by dropping the faulty process instead. The faulty
  process, and the faulty proposer that can equivocate, are in the two parity instances, whose Veil
  counts agree with TLC's at every depth compared.
- **`validate-protocol` exits 1** on the profile: exhaustive, the same levels as TLC, both properties
  hold, but three actions never fire: `UponQuorumOfPrecommitsAny` (needs `round[p] + 1 \in
  Rounds`), `OnRoundCatchup` (needs a later round) and `UponProposalInProposeAndPrevote` (needs
  `vr < round[p]`), all three impossible at MaxRound = 0. The other seven fire
  (`OnQuorumOfNilPrevotes` 599 generated states).
- **The MaxRound = 1 evidence** is `MC_n4f0r1v1`, from the first version of this port (when it was
  `tendermint_accountability`, with `ValidValues = {v0}`): the actions have not changed since, only
  the properties. With a second round and two valid values, a faulty process makes a million initial
  states, out of reach of both checkers' per-depth runs here. On `MC_n4f0r1v1`, in TLC's coverage,
  `UponProposalInProposeAndPrevote` first fires within depth 10 and `OnRoundCatchup` within depth 12;
  a Veil run bounded at depth 12 (`validate-protocol --allow-partial`, 90-minute budget) reached
  220,673 states, TLC's count through depth 12, and fired **every action** (`OnRoundCatchup` 1,296
  and `UponProposalInProposeAndPrevote` 3,586 generated states). Support keeps its theory
  (`n4f0r1v1Theory`, sorts `n4v1r1Sorts`).

So every action fires in Veil on an instance whose counts match TLC's, and the faulty proposer is
compared on a two-value instance. No single instance both closes in Veil and fires them all.

## check-invariants

`inveil check-invariants benchmark/bft/tendermint_agreement/inference.json concrete`
(this server): `unknown` on 1 of the 22 property obligations,
`UponProposalInPrecommitNoDecision` for `Agreement`, the goal the SMT comparison leaves open (result
`error`: "1 verification condition could not be discharged automatically"). The other 21, and all
11 `doesNotThrow` obligations, are proven.

## Assumption witness

`Support.lean` interprets `proc`, `value`, `rnd` as `Fin`, `roundOf i = i - 1`,
and the message keys as `Fin` of the product of the field sizes, the fields
being the key's mixed-radix digits. Every finite set is an `OrdList` with
`TLA.FinSet.ofLawfulTSet`. It proves the generated `Assumptions` for the four
theories (`n4f0r0Theory`, `n4f1r0cTheory`, `n4f1r0fTheory`, `n4f0r1v1Theory`): the
numeric and finite facts by `decide` (the sets are literal sorted lists),
`roundOf_onto` by hand, and the set laws from `TLA.FinSet.ofLawfulTSet_lawful`
and `TLA.LawfulTSet`. The proofs are registered as `ConfiguredAssumptions`.

Support also gives the subset choices a candidate list
(`finSetSubsetCandidates`). Veil extracts the model generically, with every
sort still a parameter, so without it `let S : propMsgSet :| ∀ x, x ∈ S → R x`
enumerates every set of keys: 2^72 at MaxRound = 1 with one value, which ran out of memory
before the first state. The instance is stated for any `TLA.FinSet α κ`. It
builds the sets of each sublist of the keys satisfying `R` with
`FinSet.insert`/`FinSet.empty` and keeps those satisfying the predicate, so it
is sound by construction (`PartialCandidates`). It is complete on these
instances but not proved so, so the extraction is partial
(`#refinement_partial_executable`, in `Validate.check.lean`), and the tools
report the run as partial. The per-depth agreement with TLC above is the
evidence that no step is missing.

## Open issues

- **`validate-protocol` exits 1** on the closing profile because of the three dead actions above, which
  MaxRound = 0 forces. MaxRound = 1 is out of reach here; the evidence that every action is reachable
  is the bounded `MC_n4f0r1v1` run.
- **The profile has no faulty process** (see *TLC and Veil*); the instances with a faulty process,
  correct or faulty proposer, are compared with TLC to depth 4 and 5.
- **`[N_3T1]`, `[Faulty_le_T]` and `[Corr_Faulty_disjoint]`** are not upstream ASSUMEs.
- **The subset candidates are `PartialCandidates`:** sound by construction, complete on these instances
  but not proved so.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/tendermint_agreement/TendermintAgreement.lean benchmark/bft/tendermint_agreement/smt.toml \
  --jobs 3 --threads 1 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out /tmp/tagr-smt
inveil check-invariants benchmark/bft/tendermint_agreement/inference.json concrete

# TLC: closed runs, then per-depth counts
cd benchmark/bft/tendermint_agreement/reference/tlc
cp ../TendermintAcc_004_draft.tla ../typedefs.tla .
for m in n4f0r0c n4f1r0c n4f1r0f; do
  java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config MC_$m.cfg MC_$m.tla
done
rm TendermintAcc_004_draft.tla typedefs.tla
./levels.sh n4f0r0c 15
./levels.sh n4f1r0c 12
./levels.sh n4f1r0f 11
./levels.sh n4f0r1v1 8
cd -

# Veil: the profile
inveil validate-protocol benchmark/bft/tendermint_agreement/inference.json --output validation.json
# Veil: a parity instance, on a copy of instance.toml with
#   theory = "TendermintAgreementConcrete.n4f1r0cTheory" (or n4f1r0fTheory)
inveil run-model benchmark/bft/tendermint_agreement/TendermintAgreement.lean \
  --support benchmark/bft/tendermint_agreement/Support.lean --cfg r0f.toml --mode bfs --max-depth 3
```

`MC_n4f0r1v1` on the Veil side is `run-model --mode bfs` on a cfg with
`instantiation = "TendermintAgreementConcrete.n4v1r1Sorts"`, `theory =
"TendermintAgreementConcrete.n4f0r1v1Theory"`, `value = { size = 2 }`, `rnd = { size = 3 }` and the
`PropMsg423`/`PreMsg423` message keys.
