# TendermintAcc_004_draft → Veil: Accountability and Validity

## Source

`reference/TendermintAcc_004_draft.tla` and `reference/typedefs.tla`,
verbatim from cometbft/cometbft at `05dbaef8511712aabd088fcf91cc2ca1151452b3`,
`spec/light-client/accountability/` (see [reference/SOURCE.md](reference/SOURCE.md)).
The ported properties are `Accountability` and `Validity`, in upstream's
accountability setting: more than `T` faulty processes, where `Agreement` can
fail. Upstream checks `Agreement` with `|Faulty| ≤ T` (`MC_n4_f1`) and
`Accountability` with more faulty processes (`MC_n4_f2`, `MC_n4_f3`,
`MC_n4_f2_amnesia`); `Agreement` with at most `T` faulty processes is the
package [`../tendermint_agreement`](../tendermint_agreement/PORTING_NOTES.md),
from the same source. The two packages share the protocol (sorts, `Init`, the
ten actions) except for the encoding of `evidencePrevote` (below), and differ
in the assumptions and properties.

The other operators of the module's last section (`NoAmnesia`,
`NoEquivocation`, `NoAgreement`, `AgreementOrAmnesia`,
`ShowMeAmnesiaWithoutEquivocation`, `AmnesiaImpliesEquivocation`,
`NeverUndecidedInMaxRound`) are test predicates for Apalache runs (some are
meant to be violated) and are not ported. The inductive invariant of the same
directory (`TendermintAccInv_004_draft.tla`, which holds `TypedInv`) and
Konnov's single-height version with its TLAPS proof were not read.

Files added by the port (not upstream): `reference/smt/TendermintAccountabilitySmt.tla`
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
    Not every upstream instance has `N = 3T + 1` (`MC_n5_f1`, `MC_n5_f2`: N = 5,
    T = 1; `MC_n6_f1`: N = 4 with six processes). It is needed: the review's TLC
    run on the source with N = 5, T = 1 and **one** faulty process violates
    `Accountability` (6.54 M states): two quorums of 3 out of 5 can meet in the
    faulty process alone, so two correct processes decide differently while one
    faulty process is all there is to convict.
  - `[Faulty_lt_quorum] FinSet.card Faulty < 2 * tT + 1`: fewer faulty processes
    than a quorum. Upstream's Synopsis.md states its theorem as
    `~FaultyQuorum /\ TypedInv => Accountability` (in the form `FaultyQuorum \/
    (Init => TypedInv /\ ...)`) and describes the excluded case as "When over
    two-thirds of processes are faulty, `TypedInv` is not inductive ... there is
    no hope to repair the protocol in this case". With `N = 3T + 1`, over two
    thirds of the processes is at least `2T + 1`, a quorum. The exact upstream
    definition of `FaultyQuorum` is in `TendermintAccInv_004_draft.tla`, which this
    port was told not to read (it holds the inductive invariant), so the
    assumption is our reading of Synopsis.md's sentence. Upstream's
    accountability instances satisfy it (`MC_n4_f2`: 2 < 3; `MC_n4_f3` has three
    faulty processes out of four, a quorum, and is outside it).
  - **No `|Faulty| ≤ T`**, unlike `../tendermint_agreement`: under it, no set of
    `T + 1` faulty processes exists and `Accountability` is `Agreement` again.
  - `[Corr_Faulty_disjoint]`: "the set of correct processes" and "the set of
    Byzantine processes", disjoint in every upstream instance.
  - `[MaxRound_nonneg]`: `Rounds` contains the initial round 0.
- Encoding assumptions (the sorts are the TLA+ sets): `[AllProcs_all]`,
  `[proc_Corr_or_Faulty]`, `[value_ValuesOrNil]`, `[NilValue_not_value]`,
  the three `roundOf` facts, `[propMsg_onto]`/`[preMsg_onto]` (below), and
  `[keySrcs_mem]`, the definition of the theory function `keySrcs s v` (the
  senders of the keys of `s` with id `v`): a law about constants only.
- Finite-set laws, as in ben_or83: extensionality, the empty set
  (`[set_empty]`), the members of `\cap` (`FinSet.inter`) and of `\union`
  (`setUnion`), `card ≥ 0`, `card = 0` iff empty, `|A ∪ B| + |A ∩ B| = |A| +
  |B|`, and `A ⊆ B ⇒ |A| ≤ |B|`.

## State

| TLA+ | Veil |
| --- | --- |
| `round`, `step`, `decision`, `lockedValue`, `lockedRound`, `validValue`, `validRound` (functions on `Corr`) | total functions on `proc`; outside `Corr` they keep their initial values and no property reads them |
| `msgsPropose[r]` ∋ `[type \|-> "PROPOSAL", src \|-> q, round \|-> r, proposal \|-> v, validRound \|-> vr]` | `msgsPropose i q v j` with `roundOf i = r`, `roundOf j = vr` |
| `msgsPrevote[r]`, `msgsPrecommit[r]` ∋ `[type, src \|-> q, round \|-> r, id \|-> v]` | `msgsPrevote i q v`, `msgsPrecommit i q v` |
| `evidencePropose`, `evidencePrecommit` | relations with the same keys |
| `evidencePrevote` ∋ `[type \|-> "PREVOTE", src \|-> q, round \|-> r, id \|-> v]` | `function evidencePrevote : rnd → value → procSet`: `FinSet.mem q (evidencePrevote i v)` with `roundOf i = r` |
| `action` | `actionTaken : actionLabel` (an enum of `"Init"` and the ten action names) |

The `type` field of a message is the variable it is in. A message in
`msgsX[r]` has round field `r`: `Init` requires `BenignRoundsInMessages` and
every broadcast is at the sender's round. So the relation's first index is
both the function's argument and the record's round field.

**`evidencePrevote` as sets of senders.** The PREVOTE messages of one round
and id differ only in `src`, so a set of PREVOTE messages is, one to one, a
function from (round, id) to the set of their senders. The port stores that
function. The reason is `AmnesiaBy`, which counts
`{m \in evidencePrevote : m.round = r /\ m.id = Id(v2)}`. With evidence as a
relation, the first version of this port stated the count for "every `procSet`
whose members are the senders", which holds vacuously in a model where no
such set exists: an SMT model of the assumptions need not contain every subset
of `proc`, and the assumptions cannot give one, since the set depends on the
state. Stored as a set, the count is `FinSet.card (evidencePrevote j v2)`, and
`AmnesiaBy` cannot hold vacuously. The new sets that the updates add are
`pvSrcs`, which the actions already choose, and `keySrcs ev V`, a theory
function on constants defined by `[keySrcs_mem]`. `Accountability`'s other set,
`Detectable`, is an existential (`∃ d : procSet`), which no model can satisfy
vacuously. The TLC counts are those of the source, as the encoding is one to
one.

## Init and actions

- `Init`: the correct processes' fields as upstream; `msgsPropose \in [Rounds ->
  SUBSET AllFaultyProposals]` with `BenignRoundsInMessages` is the choice of a
  `propMsgSet` whose keys all have a round in `Rounds`, a `Faulty` sender and a
  proposal in `Values` (likewise for prevotes and precommits); evidence empty
  (`evidencePrevote I V := FinSet.empty`).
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
  cardinality is that of its senders; the same holds in `AmnesiaBy`.
- **Updates of `evidencePrevote`** (see *State*): `PV \union evidencePrevote`
  adds `PV`'s senders, the chosen `pvSrcs`, to the set of round `vr` (or
  `round[p]`) and id `v` (`setUnion`); `MyEvidence \union evidencePrevote` and
  `EvPrevote \union evidencePrevote` add, for each id `V`, the senders of the
  chosen keys with id `V`, `keySrcs ev V`, to the set of that round and id.
- `StartRound(p, r)` is inlined in its two callers.
- `UNCHANGED` is implicit.

## Properties

- `Validity`, as upstream.
- `Accountability == Agreement \/ \E Detectable \in SUBSET Faulty:
  Cardinality(Detectable) >= T + 1 /\ \A p \in Detectable: EquivocationBy(p) \/
  AmnesiaBy(p)`: `Detectable` is a `procSet` included in `Faulty`; `Agreement`
  is the source's definition, a ghost relation (not a property here).
  `EquivocationBy` compares the other fields of two evidence messages of the
  same sender and round. `AmnesiaBy` reads `evidencePrevote`'s sets, as above.
- `Agreement` is not a property: TLC violates it on this package's instances
  (below).

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), 3 s per SMT attempt,
`--jobs 1 --threads 1`, `tlapm` 1.6.0-pre (`922c3a2`), this server. As in `../tendermint_agreement`,
the TLAPS context is `StateSorts` from `reference/smt/TendermintAccountabilitySmt.tla` (the Veil field
sorts, nothing about reachable states), with the named source ASSUME (`SourceN`), the added
assumptions (`Added`: `N = 3T + 1`, `Cardinality(Faulty) < 2 * T + 1`, `Corr \cap Faulty = {}`) and
the constants' sorts (`ConstantSorts`). Each action is `\E p \in Corr : A(p)`; `Accountability`
expands `Agreement`, `EquivocationBy` and `AmnesiaBy`.

| | Proved | Open |
| --- | --- | --- |
| Veil | 15 / 22 (68.2 %) | `Accountability` on `UponProposalInProposeAndPrevote`, `UponQuorumOfPrevotesAny`, `UponProposalInPrevoteOrCommitAndPrevote`, `UponQuorumOfPrecommitsAny`, `UponProposalInPrecommitNoDecision`, `OnQuorumOfNilPrevotes`, `OnRoundCatchup`: `unknown` (solver timeout) |
| TLAPS | 10 / 22 (45.5 %) | the same seven; `Accountability` on `InsertProposal`, `UponProposalInPropose` (timeout) and `OnTimeoutPropose` (internal timeout); `Validity` on `OnQuorumOfNilPrevotes` and `OnRoundCatchup` (internal timeout) |

All 22 matched goals (init and 10 actions × 2 properties) translated, with no translation errors,
no dropped hypotheses and no unmapped Veil goal. The five disagreements are goals Veil proves and
TLAPS leaves open on time, none refuted; three are `Accountability` on the actions that write neither
`decision` nor any evidence but proposal evidence (`InsertProposal`, `UponProposalInPropose`,
`OnTimeoutPropose`), and two are `Validity` on the two largest actions. The 22.7-point gap is these goals, and it is why the script exits 1. A first run
with `--jobs 3` on the same revision, while the machine was loaded (load average 7 on 4 cores),
gave the same Veil results and 17 TLAPS internal timeouts (4 / 22 proved); the table is the rerun.
The seven goals both leave open are `Accountability` on the actions that extend the evidence of
prevotes or precommits or decide: it is not inductive by itself.

## TLC and Veil

TLC 2.19 (`$TLA2TOOLS`), `-workers 1`, `CHECK_DEADLOCK FALSE`, no `SYMMETRY`, on
`reference/tlc/MC_*.tla`: each `EXTENDS TendermintAcc_004_draft` and fixes the constants of
upstream's accountability setting, `MC_n4_f2`: **N = 4, T = 1, Corr = {c0, c1}, Faulty = {f2, f3}**,
InvalidValues = {}. Upstream leaves `Proposer` arbitrary for Apalache (`ConstInit`); TLC needs a
fixed function, and the instances cover correct and faulty proposers. Per-depth counts come from
`levels.sh` (bounding `TLCGet("level")`); Veil's from `validate-protocol`'s `levels` and from
`run-model --mode bfs --max-depth d`, whose `explored_states` counts the states through depth `d + 1`.
Counts are cumulative distinct states; depth 0 is the initial states.

**Instances with the source's `Init`.**

| Instance | TLC | Veil | Verdict |
| --- | --- | --- | --- |
| `MC_n4f2v1r0c`: ValidValues = {v0}, MaxRound = 0, Proposer = <<c0>> (**the validation profile**) | depths 0–8, closed: 256, 768, 1856, 3008, 5952, 9776, 13200, 14928, 15248 | identical, closed (`validate-protocol`) | `Accountability`, `Validity` (and `Agreement`) hold on both |
| `MC_n4f2r0f`: ValidValues = {v0, v1}, MaxRound = 0, Proposer = <<f2>> (faulty) | depths 0–2: 65536, 327680, 1212416 | 65,536 at depth 0, 327,680 through depth 1 (`run-model --max-depth 1`, 43 min) | no violation of `Accountability`/`Validity` within depth 2; `Agreement` violated (below) |
| `MC_n4f2r0c`: as above with Proposer = <<c0>> (correct) | depths 0–2: 65536, 262144, 888832 | not run (each depth-1 run takes Veil about 45 minutes) | no violation within depth 2 |

Two valid values and two faulty processes make 2^8 · 2^4 · 2^4 = 65,536 initial states at
MaxRound = 0 (each faulty process may have sent any set of proposals, prevotes and precommits), and
neither search closes: TLC passed 7 M distinct states at depth 5 in 15 minutes on `MC_n4f2r0f`.

**Instances with `Init` restricted to a family of injected messages.** `MCInit == /\ msgsPropose \in
{Split(S) : S \in PropFam} /\ ... /\ Init`: every initial state is one of `Init`'s, so every behavior is
one of the source's, and a violation found here is one of the full instance's (the families'
constants are the full instances'). `Agreement` is checked with `VIEW NoEvView`, which leaves out the
evidence and `action` variables: no action reads them and `Agreement` does not, so the view keeps
every reachable value of the rest. `Accountability` is checked without a view.

| Instance | Family | `Agreement` | `Accountability`, `Validity` |
| --- | --- | --- | --- |
| `MC_n4f2r0f_fam`: MaxRound = 0, Proposer = <<f2>> | proposals by the round's proposer with validRound -1; any prevotes and precommits | **violated at depth 7** (c0 decides v1, c1 decides v0, after f2 proposed both) | hold, closed: 254,080 states, depth 9 |
| `MC_n4f2r1cc_amn`: MaxRound = 1, Proposer = <<c0, c1>> (correct) | no faulty proposal; faulty votes for v0 in round 0 and v1 in round 1 (amnesia) | **violated at depth 10** | hold, closed: 5,590,109 states, depth 17 |
| `MC_n4f2r1fc`: MaxRound = 1, Proposer = <<f2, c0>> | proposals by the round's proposer with validRound -1; faulty prevotes and precommits of round 0 | **violated at depth 7** | no violation within 8.7 M states (depth 8, 40-minute limit) |

These are the review's numbers for `MC_n4f2r0f_fam` (its `S_f2_r0_f2_acc`, 254,080) and
`MC_n4f2r1cc_amn` (its `S_f2_r1_c0c1_amn`, 5.59 M), rerun here. So on this package's setting
`Accountability` holds where `Agreement` fails, at both MaxRound = 0 and 1 and with a correct and a
faulty proposer: the package tests accountability, not agreement. With a correct proposer at
MaxRound = 0 the correct processes cannot disagree (only the proposer's proposal is decided on, and
the correct proposer proposes one value); the review's run of that case (`S_f2_r0_c0`, 4.55 M states
with the evidence left out) closes with `Agreement` holding.

- **`validate-protocol` exits 1** on the profile: exhaustive, the same levels as TLC, no violation,
  but four actions never fire. `UponQuorumOfPrecommitsAny`, `OnRoundCatchup` and
  `UponProposalInProposeAndPrevote` need a second round (MaxRound = 0). `OnQuorumOfNilPrevotes` needs
  2T + 1 = 3 nil prevotes, and only the two correct processes prevote nil (the injected prevotes are
  for values). The other six fire (`UponQuorumOfPrevotesAny` 17,616, `UponProposalInPrecommitNoDecision`
  4,688 generated states, …).
- **Why the profile has one valid value.** It is the only instance of this setting (two faulty
  processes) that closes: with two values the initial states alone are 65,536 and neither search
  closes. With one value `Accountability` reduces to `Agreement`, which holds; the profile checks the
  model's execution and its assumptions (no `|Faulty| ≤ T`) on a closed search, and the two-value
  instances above carry the accountability evidence.
- **The actions of a second round** were compared with TLC on `../tendermint_agreement`'s
  `MC_n4f0r1v1` (220,673 states through depth 12, every action fired). This package's actions are the
  same except for their updates of `evidencePrevote`, which no action reads: the profile exercises
  the updates of `UponQuorumOfPrevotesAny` and `UponProposalInPrevoteOrCommitAndPrevote` with
  identical levels; those of `UponProposalInProposeAndPrevote`,
  `OnQuorumOfNilPrevotes` and `OnRoundCatchup` are compared only through the SMT comparison.

## check-invariants

`inveil check-invariants benchmark/bft/tendermint_accountability/inference.json concrete`
(this server): result `error`, "6 verification conditions could not be discharged automatically".
`unknown` on `Accountability` for `UponProposalInProposeAndPrevote`, `UponQuorumOfPrevotesAny`,
`UponProposalInPrevoteOrCommitAndPrevote`, `UponProposalInPrecommitNoDecision`,
`OnQuorumOfNilPrevotes` and `OnRoundCatchup`: 6 of the 22 property obligations. `Validity` (11),
`Accountability` on the initializer and the other four actions, and all 11 `doesNotThrow` obligations
are proven. `Accountability` is not inductive by itself: it reads `decision` and the evidence, and the six
open goals are among the eight actions that extend the evidence (`InsertProposal` and
`OnTimeoutPropose` write neither).

## Assumption witness

`Support.lean` interprets `proc`, `value`, `rnd` as `Fin`, `roundOf i = i - 1`,
and the message keys as `Fin` of the product of the field sizes, the fields
being the key's mixed-radix digits. Every finite set is an `OrdList` with
`TLA.FinSet.ofLawfulTSet`; `keySrcs s v` inserts, one by one, the processes
that some key of `s` with id `v` has as its sender (`keySrcsOf`). It proves the
generated `Assumptions` for the three theories (`n4f2v1r0cTheory`,
`n4f2r0cTheory`, `n4f2r0fTheory`): the numeric and finite facts by `decide`
(the sets are literal sorted lists), `roundOf_onto` by hand, the set laws from
`TLA.FinSet.ofLawfulTSet_lawful` and `TLA.LawfulTSet`, and `[keySrcs_mem]` by
induction on the inserted list (`Executable.keySrcs_mem`). The proofs are
registered as `ConfiguredAssumptions`.

Support also gives the subset choices a candidate list
(`finSetSubsetCandidates`), as in `../tendermint_agreement`: sound by
construction (`PartialCandidates`), complete on these instances but not proved
so, so the extraction is partial (`#refinement_partial_executable`, in
`Validate.check.lean`). The per-depth agreement with TLC is the evidence that
no step is missing.

## Open issues

- **`validate-protocol` exits 1** on the closing profile, on the four dead actions above: three need
  MaxRound ≥ 1, and `OnQuorumOfNilPrevotes` needs a third nil prevote, which only a third correct
  process could send. No closing instance of this setting reaches them (two values, or MaxRound = 1,
  is out of reach of both checkers with the full `Init`).
- **The profile has one valid value**, so on it `Accountability` holds because `Agreement` does. The
  accountability evidence (`Agreement` violated, `Accountability` holding) is TLC's, on the source,
  on the restricted-`Init` families; Veil compares with TLC on the two-value instances only to depth 1.
- **`[N_3T1]`, `[Faulty_lt_quorum]` and `[Corr_Faulty_disjoint]`** are not upstream ASSUMEs (see
  *Constants and assumptions*).
- **`AmnesiaBy` reads `evidencePrevote`,** a function the port adds and updates alongside `evidence`
  from the same keys (see *State*), so that it does not quantify over the message keys.
- **The subset candidates are `PartialCandidates`:** sound by construction, complete on these instances
  but not proved so.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/tendermint_accountability/TendermintAccountability.lean \
  benchmark/bft/tendermint_accountability/smt.toml \
  --jobs 3 --threads 1 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out /tmp/tacc-smt
inveil check-invariants benchmark/bft/tendermint_accountability/inference.json concrete

# TLC: the profile, closed and per depth; the two-value instances per depth
cd benchmark/bft/tendermint_accountability/reference/tlc
cp ../TendermintAcc_004_draft.tla ../typedefs.tla .
java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config MC_n4f2v1r0c.cfg MC_n4f2v1r0c.tla
# the families: Accountability and Validity, closed (MC_n4f2r1fc does not close)
for m in n4f2r0f_fam n4f2r1cc_amn n4f2r1fc; do
  java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config MC_$m.cfg MC_$m.tla
done
# Agreement on the families: a copy of the cfg with `INVARIANT Agreement` and `VIEW NoEvView`
for m in n4f2r0f_fam n4f2r1cc_amn n4f2r1fc; do
  sed -e 's/^INVARIANT .*/INVARIANT Agreement/' MC_$m.cfg > A_$m.cfg && echo 'VIEW NoEvView' >> A_$m.cfg
  java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config A_$m.cfg MC_$m.tla
done
rm TendermintAcc_004_draft.tla typedefs.tla A_*.cfg
./levels.sh n4f2v1r0c 8
./levels.sh n4f2r0f 2
./levels.sh n4f2r0c 2
cd -

# Veil: the profile
inveil validate-protocol benchmark/bft/tendermint_accountability/inference.json --output validation.json
# Veil: a two-value instance, on a copy of instance.toml with
#   instantiation = "TendermintAccountabilityConcrete.n4r0Sorts",
#   theory = "TendermintAccountabilityConcrete.n4f2r0fTheory" (or n4f2r0cTheory),
#   value = { size = 3 } and the PropMsg432/PreMsg432 message keys
inveil run-model benchmark/bft/tendermint_accountability/TendermintAccountability.lean \
  --support benchmark/bft/tendermint_accountability/Support.lean --cfg r0f.toml --mode bfs --max-depth 1
```
