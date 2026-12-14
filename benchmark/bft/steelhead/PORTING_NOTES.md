# Steelhead porting notes

The source is [Steelhead §2–5 and Appendix C][paper] and the
[Lean formalization at `4228bc5`][lean-dag]. This model instantiates its
Mysticeti/Mahi-Mahi pair. The immutable universe fixes the pool of potential
signed blocks and the ideal common coin. The mutable set `produced` records
which blocks have been produced. Validators receive causal histories
independently through an authenticated delivery interface. The executable
transition fixtures use four validators and asynchronous wavelength five.
The symbolic model admits wavelengths four and five. The executable scorer
takes the asynchronous wavelength as a parameter, and the score comparison
covers both values.

| Veil declaration | Source meaning |
|---|---|
| `Propose`, `ByzPropose`, `Deliver` | Honest production requires a distinct block per author and round, local parents, and references to held earlier blocks that its own previous block does not cover. Byzantine authors can equivocate. Delivery only adds a produced tip's causal history. Every positive-round block has a parent quorum and a self-parent. |
| `LeaderTimeout` | At a synchronous or canary round the next proposal waits for the public leader's block. The corresponding two-round Mysticeti wait also checks a quorum of votes. A local timeout can release either wait once the parents are ready. Elapsed wall-clock time is abstracted. |
| `wantsShare`, `honestShares`, `coinReady` | A proposal carries due shares for known asynchronous slots and the multiples of the period bound, including shares that become due after the period becomes known. Readiness uses a quorum of distinct authors in the actual view. The ideal result is fixed for each round. |
| `votesFor`, `blamed`, `certificate`, `direct` | Each vote picks the lowest-ID candidate it reaches. A vote with no candidate blames the slot. All thresholds count distinct authors. |
| `controlDecision`, `outputDecision` | Direct evidence settles a slot. Without it, the nearest eligible non-skipped slot can anchor it if committed. A waiting slot, including a scheduled coin without enough shares, blocks that anchor search. Eligibility uses the target slot's wavelength. |
| `ScanInterval` | It uses the current period inside this interval and multiples of the maximum above it. A fully skipped interval retains the period. A pivot advances the agreed cursor on its own causal cone, and a stall selects one. Warm-up keeps the initial period. Otherwise it checks the replay's best period and applies hysteresis. |
| `Publish` | It consumes the longest settled output prefix under the known periods and appends the committed leaders in slot order. |
| `Linearize` | It consumes the leader stream in order and appends every block in that leader's cone that has yet to be emitted. Within a batch the deterministic tie-break is round, then block ID. The source's block-order statement leaves this tie-break open. |

The finite reader and the symbolic model use the same Veil action guards.
`controlChecked` and `outputChecked` validate the local equations represented
by a proposed table. `readRows_valid` and `readRows_unique` prove that the
executable builder has the unique solution to its backward row equations.
`replayScore` computes Algorithm 3's three passes with exact rationals.
`replayCost` supplies the scores to Veil on a single positive integer scale
per pivot. The transition checks the minimizer, both tie-break rules and the
hysteresis inequality. At the symbolic level the scores are deterministic
functions of pivot and candidate; the executable scorer's numerical
correspondence is tested against the pinned source.

The execution model allows late references under A1 of the paper, while
the pinned Lean `ValidWrt` requires all references to target the immediately
preceding round and their authors to be distinct. For example, the execution
fixture's block 21 in round five references block 29 in round three. Veil
requires a quorum of preceding-round parents, so quorum intersection still
carries a direct certificate into a later anchor's causal history. Applying
the full upstream theorem requires a proof for the wider DAG constraints.
[Paper A1][paper-a1] · [Upstream block validity][lean-validity]

The canonical vote in both Veil and the pinned Lean source is the minimum-ID
candidate in the voting block's causal history. The paper describes a
depth-first search's first candidate. The two rules can select different
blocks when the leader equivocates. [Paper §2][paper-a1] · [Upstream vote][lean-vote]

## Safety argument

1. **DAG evidence is persistent.** The same signed block has the same parents
   in every view. Production preserves parent closure, honest authors have
   one produced block per round, and delivery grows a receiver's causal
   view. Honest quorum intersection rules out incompatible vote evidence.
   At a slot's own wavelength, direct skip excludes certificates and direct
   commit carries a certificate into every sufficiently later block.
2. **Two settled readings of a slot agree.** Direct versus indirect
   agreement uses the preceding certificate property at the target's
   wavelength, independent of the anchor's wavelength. For two indirect
   readings, descend over the later eligible slots. A nearest eligible
   commit must be preceded by skips. A validator with insufficient
   evidence waits. A missing coin cannot remove a slot from the schedule or
   make it into a skip.
3. **The period schedules agree where both have advanced.** The initial
   period is shared. Induct on the interval. Once the current period agrees,
   the two scans enumerate the same control slots. The first commit after a
   skipped prefix, or the absence of a pivot after all skips, agrees by
   the reading argument. With a pivot, the agreed cursor advances using the
   same pivot cone and earlier periods. Failover, warm-up, score comparison
   and hysteresis therefore make the same next choice. This is the argument
   for `periodPrefixAgreement`.
4. **The logs are prefixes of a common output.** With the same period for
   every jointly reached interval, two validators that have settled a slot
   use the same wavelength and leader. They agree on the commit or skip.
   `Publish` processes those slots in order, giving `prefixAgreement`.
   The ledger expansion of a common leader prefix is deterministic. Each
   step picks the first not-yet-emitted block in the same immutable cone,
   so one node may lag inside a batch while preserving
   `ledgerPrefixAgreement`. A block is appended only if produced and not
   emitted. Appending both records it and marks it emitted, which gives
   `ledgerIntegrity` and `ledgerNoDuplicates` once the log-to-emitted
   invariant is carried across every step.

This argument uses the source's certificate, anchor and period lemmas.
The full symbolic correspondence from the Veil evidence predicates to the
upstream `Decided` relation is an outstanding proof obligation. The
`prefixAgreement` safety goal is consequently kept as a benchmark obligation
alongside the period and ledger goals.

## Finite configuration and validation

[instance.toml](instance.toml) starts with the signed prefix through round two
of `ByzantineFloor`. The dynamic fixture omits block 21 from block 26's
previous-round parents to exercise the leader timeout. Its honest blocks
include late references uncovered by their self-parent. Split votes trigger
the second wait before honest proposals at round five. It reveals the coin when a receiver
has the third distinct share. The paired comparison uses the unmodified
`ByzantineFloor` DAG and the eager coin of the source decision relation.
The rotating-stall fixture uses the source's scoring parameters. A full
healthy DAG window exercises switching from period one to eight, and the
same scores exercise retaining one at the larger hysteresis threshold.

The paired Lean and Veil run matched 1,759 observation records, including
the 150 causally closed ByzantineFloor views, the rotating-stall scans, and
the exact replay scores and selections. On the healthy window, periods
`[1, 2, 4, 8]` score `[15, 13, 12, 11]` at wavelength four and
`[18, 14, 12, 11]` at wavelength five. Starting from period one with 30%
hysteresis, wavelength four keeps one and wavelength five selects eight.
Both choose eight at 10% and keep one at 50%.

The actual Veil transition replay reaches all seven actions, including the
two wait conditions, split fork delivery, share-gated scans and deduplicated
ledger output. Both honest nodes publish the leader stream `[5, 9]` and
deliver `[0, 1, 2, 3, 5, 28, 4, 6, 7, 9]`. The bounded interpreted search
reports 5,004 states and no safety violation before its depth cutoff. It
fires `Propose`, `ByzPropose`, and `Deliver`. The timeout, scan, publish, and
linearization actions execute in the separate replay. The finite instance's
theory assumptions are established by a kernel-checked witness.

```bash
benchmark/bft/steelhead/reference/check.sh
```

## SMT and admission

The full bare SMT run discharged 43 of 48 verification conditions.
Individual queries with a larger solver budget additionally proved
`Linearize / ledgerIntegrity` and `Linearize / ledgerNoDuplicates`.
The three remaining agreement obligations are
`ScanInterval / periodPrefixAgreement`, `Publish / prefixAgreement` and
`Linearize / ledgerPrefixAgreement`. The focused queries translate their
goals and hypotheses without drops and return `unknown`. The package
remains a candidate. The admission run left five obligations undecided at
its configured budget, and the bounded profile stopped before closure and
full action coverage.

[paper]: https://arxiv.org/html/2609.30163v2
[lean-dag]: https://github.com/gdanezis/lean-dag/tree/4228bc5/LeanDag/Steelhead
[paper-a1]: https://arxiv.org/html/2609.30163v2#S2
[lean-validity]: https://github.com/gdanezis/lean-dag/blob/4228bc5/LeanDag/Common/Block.lean#L61-L72
[lean-vote]: https://github.com/gdanezis/lean-dag/blob/4228bc5/LeanDag/MahiMahi/Model/Rules.lean#L44-L65
