# pbft → Veil

## Status

`Pbft.lean` ports all of `pbft.tla`'s `SpecByz` (`NextByz == Next \/ InjectMessage`):

- the normal case and the checkpoints: `PrePrepare`, `Prepare`, `AcceptPrepare`, `Commit`,
  `AcceptCommit`, `ExecuteNoCheckpoint`, `ExecuteAndCheckpoint`, `UnstableCheckpoint`,
  `StableCheckpoint`;
- the view change: `ViewChange`, `AcceptViewChange`, `NewView`, `AcceptNewView`;
- the Byzantine injections: `InjectPreprepare`, `InjectPrepare`, `InjectCommit`, `InjectReply`,
  `InjectCheckpoint`, `InjectViewChange`, `InjectNewView`.

The properties are `SafetyInv == OneReplyInv /\ OneResultInv` and `CommittedInv`. The package
holds no invariant, lemma or hint.

**Upstream's `OneResultInv` does not hold.** TLC replays two counterexamples (44 and 47 steps) on
the verbatim `pbft.tla`; see "Upstream counterexample to `OneResultInv`" below.

An earlier revision ported only the first fourteen actions, without the view change. Two things
changed since then:

- **`Prepare`'s guard was misread.** The source writes

  ```tla
  /\ \A mpp \in mlogs[i].preprepare :
      /\ mpp.v = m.v
      /\ mpp.n = m.n
      => mpp.d = m.d
  ```

  The `=>` stands in the column of the bullets, so it ends the junction list, and the list's
  conjunction is the antecedent: `(mpp.v = m.v /\ mpp.n = m.n) => mpp.d = m.d`. TLC evaluates the
  formula this way. The earlier revision read it as
  `mpp.v = m.v /\ (mpp.n = m.n => mpp.d = m.d)`. Without the view change `Prepare` never fired, so
  the misreading did not change any count.
- **`Prepare` is reachable through the view change.** A backup prepares only a request in its own
  log. Only `PrePrepare`, which the primary runs, and `Prepare` itself put a request there. So
  only a replica that was primary in an earlier view can prepare, after a view change. With
  `R = {0..3}` and `MaxView = 1`, replica 0 pre-prepares in view 0 and prepares in view 1
  (`MC_n4b0t1c1` below). The earlier note said `Prepare` was dead in the fragment; that remains
  true of the fragment.

## Source

`reference/pbft.tla`, verbatim from heidihoward/pbft-tlaplus at
`b051d12f9ae0e6b6247f21c0cb34f305211e27e4` (see [reference/SOURCE.md](reference/SOURCE.md)).
`APAIndpbft.tla` (an inductive-invariant harness) and upstream's `MCpbft.tla`/`MCpbft.cfg` were not
read. The port added `reference/smt/PbftSmt.tla` and `reference/tlc/` (`MC_pbft.tla`, `MC_*.cfg`,
`levels.sh`); none of these is upstream.

## Constants and assumptions

| TLA+ | Veil |
| --- | --- |
| `R` (a set of integers), `N == Cardinality(R)` | the sort `replica`, also the set `AllR` (`[AllR_all]`); `idx : replica → Int`, the replica's integer; `nN` with `[N_card]` |
| `F == (N - 1) \div 3`, `ASSUME N = 3*F + 1` | `fF` with `[N_3F1] nN = 3 * fF + 1` (the two together) |
| `ByzR`, `ASSUME ByzR \subseteq R` | `ByzR : replicaSet` (a subset by its sort) |
| `Checkpoints`, `ASSUME Checkpoints \subseteq SeqNums` | a relation on `num`, `[Checkpoints_SeqNums]` |
| `Tstamps == Nat \ {0}`, `SeqNums`, `Results`, `States`, `RequestDigests`, `StateDigests` | the sort `num` indexes `0..MaxT` (`numOf`, injective and onto); `Tstamps` is `1..MaxT` |
| `Views == Nat` | the sort `vw` indexes `0..MaxView` (`viewOf`) |
| `RequestDigest(m) == m.t`, `StateDigest(s) == s` | the timestamp or state itself |
| `Cardinality` of flat messages that differ only in their sender | `FinSet.card` of the `replicaSet` of their senders |
| `Cardinality` of a set of checkpoint or view-change messages | `FinSet.card` of the `ckSet`; `TSet.count` of the `vcSet` |
| `k == 10` | written out |

Assumptions not in the source:

- `[ByzR_le_F] FinSet.card ByzR ≤ fF`. The source says "if |ByzR| > F then the protocol is not
  guaranteed to be safe". Without this assumption `SafetyInv` fails: with `N = 1`, `F = 0` and
  `ByzR = {0}`, two replies the Byzantine replica injects decide two results. TLC finds this on
  `MC_n1b1t2c1.cfg` at depth 3.
- `[idx_range]`, `[idx_injective]`: the replicas are the integers `0..N-1`. This is the paper's
  identification, which `v % N` relies on to name a primary.
- **Bounds.** `MaxT` bounds `Tstamps` and `MaxView` bounds `Views`, as upstream's TLC model does.
  `ViewChange` and `NewView` compute `views[i] + 1`, which the bound on `Views` does not limit.
  The TLC harness therefore keeps every view in `0..MaxView` with the state constraint `ViewBound`
  on `views` and `msgs.viewchange`. TLC drops a successor that violates it. On the Veil side, the
  view `views[i] + 1` is chosen in `vw`, which has no value above `MaxView`, so the same steps are
  disabled. The two searches agree on this boundary (below).
- **Records.** For each record sort, `[x_fields]` says the field reads recover the constructor's
  arguments and `[x_eta]` says a record is its fields: two messages with the same content are
  the same message. `[ckSet_extensional]`, `[prfSet_extensional]` and `[ppSet_extensional]` say
  that the members determine the set.
- **Finite-set laws** for sets of replicas, as in ben_or83 and the tendermint packages.

## State

| TLA+ | Veil |
| --- | --- |
| `msgs.request` | not a field: `[t : Tstamps]` in every state |
| `msgs.preprepare` ∋ `[v, p, n, d]` | `msgsPP v p n d` |
| `msgs.prepare`, `msgs.commit` ∋ `[v, i, n, d]` | `msgsPrep v i n d`, `msgsCommit v i n d` |
| `msgs.reply` ∋ `[v, i, t, r]` | `msgsReply v i t r` |
| `msgs.checkpoint` ∋ `[n, d, i]` | `msgsCkpt n d i` |
| `msgs.viewchange`, `msgs.newview` | `msgsVC : vcSet`, `msgsNV : nvSet` |
| `mlogs[i].request`, `.preprepare`, `.prepare`, `.commit`, `.checkpoint` | `logReq i t`, `logPP i v p n d`, `logPrep i …`, `logCommit i …`, `logCkpt i n d j` |
| `mlogs[i].viewchange` | `logVC i : vcSet` |
| `mlogs[i].reply` | not a field: no action writes it |
| `views`, `states`, `vChange` | `views`, `states : replica → Int`, `vChange : replica → Bool` |
| `sCheckpoint[i]` (a set of checkpoint messages) | `sCk i n d j` |

### Messages inside messages: canonical record sorts

A view-change message carries a set of checkpoint messages and a set of prepare proofs. A new-view
message carries a set of view-change messages and a set of pre-prepares. These messages are
values, so each is a **record sort** with a constructor and field reads:

| TLA+ record | Veil sort, constructor | Fields |
| --- | --- | --- |
| `CheckpointMessages` | `ckMsg`, `mkCk n d i` | `ckN`, `ckD`, `ckI` |
| `PrepareProof` | `prf`, `mkPrf v p n d senders` | `prfV`, `prfP`, `prfN`, `prfD`, `prfS` |
| `ViewChangeMessages` | `vcMsg`, `mkVC v n c p i` | `vcV`, `vcN`, `vcC : ckSet`, `vcP : prfSet`, `vcI` |
| `PrePrepareMessages` (as values) | `ppMsg`, `mkPP v p n d` | `ppV`, `ppP`, `ppN`, `ppD` |
| `NewViewMessages` | `nvMsg`, `mkNV v vc o p` | `nvV`, `nvVC : vcSet`, `nvO : ppSet`, `nvP` |

**A message is its content.** A message's ID is the record of its fields, so it is canonical:
with `[x_fields]` and `[x_eta]`, one record exists for each content, and the model can never
allocate two IDs with the same content. Support makes each record sort a Lean structure of its
fields (`Ck`, `Prf`, `VC`, `PP`, `NV`), whose constructor and projections are the model's
constructor and field reads. A set of messages is therefore exactly TLA+'s set, and a state is
exactly TLC's state, so state counts compare one to one.

**Prepare proofs.** `PrepareProof == [preprepare : PrePrepareMessages, prepare : SUBSET
PrepareMessages]`. Every proof the source builds has prepares that match the pre-prepare's `v`, `n`
and `d`:

- in `Pm`, by the filter `pm.v = v /\ pm.n = n /\ pm.d = RequestDigest(m)`;
- in `InjectViewChange`, by `ValidPrepareProof`.

So `prepare` is determined by its senders, and a proof is `mkPrf v p n d senders`. This is a
bijection on every proof that can exist, not a reachability argument. `Cardinality(pp.prepare)` is
the number of senders.

**Sets.**

- The sets of view-change and new-view messages are Veil `TSet`s. The executable model visits
  their stored members; the content space of these sorts is far too large to enumerate.
- The other sets of records (`ckSet`, `prfSet`, `ppSet`) are `TLA.FinSet`s, as are the sets of
  replicas.

Veil's SMT queries choke on a `TSet` instance. The SMT comparison measured this with every set of
records a `TSet`: 0 / 63 proved, every goal a `TIME_LIMIT`, and the record laws were not the cause.
With all of them `TLA.FinSet` (a variant that cannot execute), 15 / 63 were proved. With the
split above, 13 / 63 are proved (below).

## Actions

- **Picks.**
  - Each `\E` of the source is a pick (`let x :| …`). Where a pick's predicate repeats a guard the
    source states later, the guard is moved into the predicate.
  - A pick of a member of a `TSet` is `let m :| m ∈ s` followed by `require`, which means the same as
    the source's conjunction.
  - In `InjectViewChange` (`p`) and `InjectNewView` (`vc`), a subset's two conditions on each member
    are taken together.
- **`Max0`.** `h(i)`, `NextN(i)` and `GenerateViewChangeMsg`'s `n` are picks of the maximum, with
  `Max0`'s default 0.
- **`CHOOSE`.** TLC's `CHOOSE` takes the least record in TLC's order. In the pbft module, TLC orders
  pre-prepare records by view first, with any primary, sequence number or digest
  (`GetDigest({[v↦0,d↦1],[v↦1,d↦0]}, 1) = 1`), then by digest within a view (TLC checks, recorded
  here). The port takes the same choice:
  - `Pm`'s pre-prepare has the least primary; the candidates differ only in it.
  - `GetDigest` is the digest of the least pre-prepare by view, then primary, then digest
    (`PPBefore`).

  A logged pre-prepare's primary is always its view's primary, so the primary order is never used
  in reachable states.
- **`GenerateO`.** `InO V i v x` is `x \in GenerateO(V, i, v)`. For `sn >= 1`, `mins + 1 <= sn` is
  "every checkpoint `n` in `V` is below `sn`", and `sn <= maxs` is "some proof's `n` is at least
  `sn`".
- **`NewView`.** `V` is the logged view-change messages for `views[i] + 1`, plus the replica's own
  `GenerateViewChangeMsg(i)` (computed as in `ViewChange`). Because messages are canonical, an own
  message equal to a logged one counts once, as in TLA+. `mlogs[i].preprepare \cup O` is
  `logPP X V P N D ∨ (X = i ∧ mkPP V P N D ∈ O)`.
- **`AcceptNewView`.** `m.o = GenerateO(m.vc, m.p, m.v)` is "same members". `pms` is the set of
  the replica's prepares for the pre-prepares of `m.o`.
- **`Execute*`.** `states[i] = n - 1` determines `n`.
- **`StableCheckpoint`.** `sCheckpoint'` reads the unprimed checkpoint log, so `sCk` is assigned
  before the log is pruned.
- **`Inject*`** require `i \in ByzR`, as `InjectMessage == \E i \in ByzR : …` does.

## Properties

- **`OneReplyInv`, `OneResultInv`** (the conjuncts of `SafetyInv`), over `Decided t r`: a set of
  `F + 1` repliers exists.
- **`CommittedInv`,** with `Prepared` and `CommittedLocal` as ghost relations. `Committed(m,v,n)` is
  the existence of the set of correct replicas that prepared, or whose `h(i) >= n`.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 1 --threads 1
--smt-timeout 3 --timeout 10800`, `tlapm` 1.6.0-pre (`922c3a2`), this server, shared with an InVeil
inference run.

- **TLAPS context.** `StateSorts` from `reference/smt/PbftSmt.tla`: the record and function sorts
  of the fields, with `msgs.request = [t : Tstamps]` and `mlogs[i].reply = {}`.
- **Facts.** The named source ASSUMEs (`SourceAssumes`), the added `Cardinality(ByzR) <= F` and
  `R = 0..N-1` (`Added`), and finiteness (`ConstantSorts`).
- **Actions.** Each action is `\E i \in R : A(i)`, or `\E i \in ByzR : A(i)` for the injections;
  all 21 actions are mapped.

| SMT time limit | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| 3 s | 13 / 63 (20.6 %) | 1 / 63 (1.6 %) | 19.0 pp (Veil ahead) |

All 63 goals (init and 21 actions × 3 properties) were mapped and translated. Veil reported no
translation error and no dropped hypothesis.

- **Veil** proves init for the three properties, and `CommittedInv` after `ExecuteNoCheckpoint`,
  `ExecuteAndCheckpoint`, `UnstableCheckpoint`, `ViewChange`, the five flat injections and
  `InjectViewChange`. The other 50 are `unknown` (`TIME_LIMIT`). `check-invariants`, with its own
  budget, settles more of them (below).
- **TLAPS** proves init for `CommittedInv`. Two goals time out at 3 s, and 60 are `internal timeout`
  (the backend is killed at 5 s, whatever the limit). With the view-change records in the context,
  every action's goal reaches that limit, including those that TLAPS proved in the fragment.

The gap is in Veil's favour. Both sides failed by solver time, not by translation. No TLAPS proof
script was available or written.

## TLC and Veil

TLC 2.19, `-workers 1`, on `reference/tlc/MC_pbft.tla`. The harness is deterministic: the source's
`Init` and `NextByz` unchanged, with `Tstamps <- 1..MaxT`, `Views <- 0..MaxView` and the
constraint `ViewBound`. Upstream's MCpbft injects through randomized `Sim*` actions instead.

- Per-depth TLC counts come from `levels.sh`, which bounds `TLCGet("level")`.
- Veil counts come from `validate-protocol`'s `levels`, on the package, or on a scratch copy whose
  profile names another theory of Support (`n4b0t1c1Theory`, `n4b1t1c1Theory`) and, for the
  Byzantine instance, `(maxDepth := 5)` under `--allow-partial`.
- For `MC_n4b0t1c1v2`, the scratch copy also adds the following to Support, by analogy with
  `n4b0t1c1Theory`:
  - a `ConfiguredTheory 4 2 3` theory;
  - its assumption witness, with `Executable.val_onto 3` for `vw`;
  - the abbreviations `Prf 4 2 3`, `VC 4 2 3`, `PP 4 2 3` and `NV 4 2 3`.

  It runs with `(maxDepth := 31)`. The package's Support does not carry this theory, because no
  validation profile uses it.

Counts are cumulative distinct states; depth 0 is the initial state.

| Instance | Depths | TLC | Veil | Verdict |
| --- | --- | --- | --- | --- |
| `MC_n1b0t2c1` (R = {0}, ByzR = {}, Checkpoints = {1}, MaxT = 2, MaxView = 1) | 0–11, closed | 1, 4, 12, 30, 62, 112, 188, 300, 422, 516, 562, 574 | same; 574 closed | both hold |
| `MC_n4b0t1c1` (R = {0..3}, ByzR = {}, Checkpoints = {1}, MaxT = 1, MaxView = 1) | 0–15, closed | 1, 5, 14, 27, 40, 52, 67, 88, 110, 126, 136, 145, 155, 163, 167, 168 | same; 168 closed | both hold |
| `MC_n4b1t1c1` (R = {0..3}, ByzR = {1}, Checkpoints = {1}, MaxT = 1, MaxView = 1) | 0–5 | 1, 22, 263, 2255, 15432, 89090 | same | no violation on either |
| `MC_n4b0t1c1v2` (as `MC_n4b0t1c1`, MaxView = 2) | 0–31 | 1, 5, 14, 27, 40, 52, 67, 91, 129, 185, 260, 351, 456, 577, 719, 887, 1076, 1268, 1457, 1664, 1908, 2187, 2508, 2918, 3506, 4424, 5957, 8573, 12893, 19610, 29353, 42531 | same | no violation on either. TLC's full search does not close: 1.34 M distinct states at depth 45 after 25 min |
| `MC_n1b1t2c1` (R = {0}, ByzR = {0}: \|ByzR\| > F, outside `[ByzR_le_F]`, MaxView = 0) | TLC only | violation of `SafetyInv` at depth 3 (PrePrepare, InjectReply, InjectReply) | — | expected violation |

Action coverage (distinct states / states generated):

- **`MC_n1b0t2c1`.**
  - With one replica, every quorum is that replica, and it is the primary of every view. These
    actions fire: `PrePrepare`, `Commit`, `AcceptCommit`, both `Execute` actions,
    `StableCheckpoint` and `NewView`.
  - TLC's and Veil's per-action counts agree. TLC also counts the `NewView` successors that
    `ViewBound` drops.
  - These cannot fire with one replica:
    - `Prepare`, `AcceptPrepare` and `UnstableCheckpoint`;
    - `ViewChange`, `AcceptViewChange` and `AcceptNewView`;
    - the injections, since `ByzR = {}`.

  This instance is the validation profile (`Validate.check.lean`). `validate-protocol` closes it
  with identical levels and **exits 1** on those 13 dead actions.
- **`MC_n4b0t1c1`.**
  - Fire: `PrePrepare`, `Prepare`, `AcceptPrepare`, `ViewChange`, `AcceptViewChange`, `NewView` and
    `AcceptNewView`, in the same counts on both sides.
  - Never fire: `Commit` and later actions. With `MaxView = 1`, only replica 0 has the request and
    can prepare in view 1, so no replica collects `2F = 2` prepares.
- **`MC_n4b0t1c1v2`, Veil, within depth 31.**
  - Fire: `PrePrepare`, `Prepare`, `AcceptPrepare`, `Commit`, `AcceptCommit`,
    `ExecuteAndCheckpoint`, `UnstableCheckpoint` and the four view-change actions.
  - Not yet fired: `ExecuteNoCheckpoint` (`Checkpoints = {1}` and `MaxT = 1`), `StableCheckpoint`,
    and the injections (`ByzR = {}`).
- **`MC_n4b1t1c1`.**
  - Fire within depth 5, on the Veil side: every injection (including `InjectViewChange` and
    `InjectNewView`), every view-change action, `PrePrepare`, `AcceptPrepare`, `AcceptCommit` and
    `UnstableCheckpoint`.
  - Not yet fired within depth 5: `Prepare`, `Commit`, both `Execute` actions and
    `StableCheckpoint`.

  TLC enumerates `SUBSET [preprepare : msgs.preprepare, prepare : SUBSET msgs.prepare]` in
  `InjectViewChange`, so its cost grows doubly exponentially in the injected prepares. Depth 6 did
  not finish in 10 minutes and was stopped.

**A reply needs two view changes.** `MC_n4b0t1c1v2.cfg` is `MC_n4b0t1c1` with `MaxView = 2`. Its
search does not close on this machine: TLC reached 1.34 M distinct states at depth 45 in 25 minutes.
A TLC BFS on it, with `NoCommit == msgs.commit = {}` or `NoReply == msgs.reply = {}` added as an
`INVARIANT` in a scratch module that extends `MC_pbft`, finds the shortest traces:

- The first `Commit` is at depth 22 (2,342 distinct states).
- The first reply (`ExecuteAndCheckpoint`) is at depth 30 (24,216 distinct states).

The trace is:

1. `PrePrepare`.
2. Two `ViewChange`/`AcceptViewChange` pairs, then `NewView` and `AcceptNewView`, into view 1.
3. More view changes and new-view acceptances, with a `PrePrepare` in view 1, then a second
   `NewView` into view 2.
4. `PrePrepare`, two `Prepare`s, then `AcceptPrepare`s, `Commit`s, `AcceptCommit`s and
   `ExecuteAndCheckpoint`.

Both traces pass through a second `NewView`. This is consistent with the closed
`MC_n4b0t1c1` (`MaxView = 1`) search, which has no `Commit`. In the source, only `PrePrepare` adds a request to a
replica's log, and only for the primary of that replica's view. A backup can therefore `Prepare`
(which needs `rm \in mlogs[i].request`) only if it was the primary of an earlier view. The trace's
three `PrePrepare`s are by replicas 0, 1 and 2, in views 0, 1 and 2. In view 2, replicas 0 and 1
prepare, which gives the primary `2F = 2` prepares. With `MaxView = 1`, at most one backup holds
the request, so no `Commit` follows.

**Closure and `validate-protocol`.** An instance where every action can fire needs:

- four replicas and a Byzantine replica;
- three views, because a correct replica first commits after two view changes (above);
- `MaxT ≥ 2`, so that some sequence number lies outside `Checkpoints` for `ExecuteNoCheckpoint`.

No such instance closes on this machine: `MC_n4b0t1c1v2` alone does not. The
validation profile is therefore the closed single-replica instance, and `validate-protocol` exits 1
on its dead actions.

## check-invariants

`inveil check-invariants benchmark/bft/pbft/inference.json concrete`, with no invariants (only the
three properties):

- **Result:** 84 obligations (21 initializer and action groups × 4 clauses). 70 are proven and 14
  are `unknown`.
- **Proven:** all 21 `doesNotThrow` and all initiations.
- **`CommittedInv` preservation unknown in 8 actions:** PrePrepare, Prepare, AcceptPrepare, Commit,
  AcceptCommit, StableCheckpoint, NewView and AcceptNewView.
- **`OneReplyInv` and `OneResultInv` preservation unknown in 3 actions:** ExecuteNoCheckpoint,
  ExecuteAndCheckpoint and InjectReply.

These properties are not inductive alone, so unknowns are expected without a strengthening
invariant.

**Memory.** The run needs more than the default memory budget (half of physical memory, 7.7 GiB
here). With the default it stops with "memory budget exhausted" before reporting any obligation.
It completed in 24 minutes with `INVEIL_SEARCH_MEMORY_GIB=12`.

## Assumption witness

`Support.lean` interprets:

- `replica` as `Fin np` (`idx` the value), and `num` and `vw` as `Fin`;
- the record sorts as structures;
- every set as an `OrdList`: `TLA.FinSet.ofLawfulTSet` for the `FinSet`s, and Veil's `TSet`
  instance for the view-change and new-view sets.

It proves the generated `Assumptions` for `n1b0t2c1Theory`, `n4b0t1c1Theory` and `n4b1t1c1Theory`:

- the constant facts by `decide` on literal sorted lists;
- the `onto` facts by hand;
- the set laws from `TLA.LawfulTSet`;
- the record laws by `rfl`.

All three are registered as `ConfiguredAssumptions`.

The executable choices over a `TSet` visit its stored members (`tsetBall`, `tsetBex`,
`tsetMemberCandidates`, `tsetFilterCandidates`, `tsetStoredSubsetCandidates`). The choices of a set
of an enumerated sort list the set of the values satisfying the choice (`finSetCompCandidates`), or
its subsets (`finSetSubsetCandidates`).

Each candidate list is checked when it is listed, so it is sound by construction
(`PartialCandidates`). Its completeness is what the per-depth TLC agreement checks.

The enumerations of `vcMsg`, `nvMsg` and their sets, which Veil requires of every sort, are never
computed.

## Upstream counterexample to `OneResultInv`

An InVeil inference run on this package (2026-12-03) stopped without an invariant. The agent
reported that `OneResultInv` is false and gave a 44-step trace; a separate judge re-checked each
step against `Pbft.lean`. InVeil could not certify the trace itself: replay evaluates every
assumption, and `nv_fields`/`nv_eta` quantify over all view-change sets (at least 2^36 values on any
4-replica instance).

`reference/tlc/counterexample/` replays the trace with TLC on the **verbatim upstream**
`pbft.tla`. `MC_pbft_cex.tla` extends the spec with a step counter `pc`. Step `s` is the source
action named in the trace, as written, conjoined with a pin on its result (the message added or
logged). No guard is edited. The instance is `R = {0..3}`, `ByzR = {3}`, `Checkpoints = {1}`,
`Tstamps = 1..2`, `Views = 0..2`.

- **Result:** all 44 steps fire, and TLC reports `OneResultInv` (so `SafetyInv`) violated at
  `pc = 44`. Honest replicas 0 and 1 execute request 1 at sequence number 1 in view 1. Honest
  replica 2 executes request 2 at sequence number 1 in view 2. The replies make both
  `Decided(1, 1)` and `Decided(2, 1)` true.
- **How:** Byzantine replica 3 injects two view-2 messages, one with `n = 0` and one with a valid
  checkpoint certificate for `n = 1`. `NewView` and `AcceptNewView` count view-change *messages*
  (`Cardinality({m \in mlogs[i].viewchange : m.v = views[i] + 1}) = 2*F`,
  `Cardinality(m.vc) = 2*F + 1`), not senders, so the two give primary 2 its `2F`. Since the
  checkpoint covers sequence 1, `GenerateO` yields `O = {}`, and `PrePrepare(2)` reuses sequence
  number 1.
- **Bounds:** the trace does not depend on the finite `Tstamps` and `Views`. No action guard
  quantifies universally over them, and the one set built from them (`O` in `GenerateO`) is empty
  at both new-view steps.
- **Sender counts:** `senders.diff` makes both actions count distinct senders, and
  `senders_viewchange.diff` also makes `AcceptViewChange`'s `< 2*F` count senders. The same replay
  then deadlocks at `pc = 29` on both: `NewView(2)` is not enabled, because primary 2's two view-2
  messages have one sender. That blocks this trace, but not the second one.
- **Upstream checks:** upstream has no proof, and its CI runs Apalache to depth 4, 20 Apalache
  simulations of 25 steps, and 10 minutes of randomized TLC simulation. None reaches 44 steps.

**Second trace, 47 steps (`MC_pbft_cex2.tla`).** Written with TLC afterwards, to check whether
counting senders makes the spec safe. It does not: all 47 steps fire and `OneResultInv` is violated
at `pc = 47` on upstream and on both patched copies. Every view-change quorum in it has distinct
senders.

- Steps 1–25 are the first trace's: replicas 0 and 1 execute request 1 at sequence 1 in view 1.
- Steps 27–29: **honest** replica 0 makes checkpoint 1 stable, so its view-change message carries
  the checkpoint and no prepare proofs for sequence 1.
- Steps 30–32: primary 2 accepts the view-change messages of replicas 3 and 0, and `NewView(2)`
  gives `O = {}`.
- Step 35: `PrePrepare(2)` uses `NextN(2) = Max0({}) + 1 = 1` for request 2.
- Steps 36–47: replica 1, whose low watermark is still 0, and replica 3 prepare and commit it;
  honest replica 2 executes request 2 at sequence 1, and replica 3's reply completes the quorum.

**Cause.** Both traces rely on the new primary's sequence numbering. When the quorum's latest
stable checkpoint already covers the old requests, `O` is empty, `NextN` counts from the primary's
own empty log, and `NewView`/`AcceptNewView` do not move `sCheckpoint` or `h`. So sequence 1 is
reused. In Castro and Liskov, the new view's numbering continues after the checkpoint (min-s
becomes the low watermark). Counting messages instead of senders, which the first trace also uses,
is a second deviation from the paper (which requires `2f+1` distinct replicas). Both are bugs in
the specification, not in PBFT. No patched spec has been checked to be safe.

The port agrees with the source here, so `Pbft.lean` is unchanged. A safe variant would need at
least a fix to the sequence numbering, as a documented divergence from upstream, checked with TLC
first.

## Open issues

- **`OneResultInv` is false upstream:** see "Upstream counterexample to `OneResultInv`".
- **`validate-protocol` exits 1** on the dead actions of the closed single-replica profile; see
  "Closure and `validate-protocol`".
- **Parity with Byzantine replicas is shallow:** depths 0–5. Both searches grow too fast to go
  deeper, TLC through `InjectViewChange`'s nested `SUBSET`.
- **`[ByzR_le_F]`** is not an upstream ASSUME.
- **`Prepare` needs a view change, and a commit needs two at N = 4.** A backup must have the
  request in its own log, which only a former primary has. A maintainer may want to confirm this is intended upstream: the comment above
  `Init` says requests go to all replicas.
- **A view-change message with more than `2F` matching prepares is invalid**
  (`ValidPrepareProof`'s `Cardinality(pp.prepare) = 2*F`). `Pm` puts every matching prepare in, so
  a correct replica that collected more than `2F` sends a view change no one accepts. This is the
  source's TODO, ported as written.
- **SMT:** Veil `TIME_LIMIT` on 50 goals. TLAPS reports `internal timeout` on 60, so its rate is
  low. Veil's `TSet` instances make every Veil goal time out (above), which is why only the
  view-change and new-view sets are `TSet`s.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
# SMT comparison
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/pbft/Pbft.lean benchmark/bft/pbft/smt.toml \
  --jobs 1 --threads 1 --smt-timeout 3 --timeout 10800 --tlapm "$(command -v tlapm)" --out /tmp/pbft-smt
INVEIL_SEARCH_MEMORY_GIB=12 inveil check-invariants benchmark/bft/pbft/inference.json concrete

# TLC
cd benchmark/bft/pbft/reference/tlc
cp ../pbft.tla . && java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config MC_n1b0t2c1.cfg MC_pbft.tla; rm pbft.tla
./levels.sh n1b0t2c1 12
./levels.sh n4b0t1c1 15
./levels.sh n4b1t1c1 5
./levels.sh n4b0t1c1v2 31
./counterexample/run.sh   # 44-step trace: violated on upstream, deadlock at pc = 29 when counting senders;
                          # 47-step trace: violated at pc = 47 on all three
cd -

# Veil
inveil validate-protocol benchmark/bft/pbft/inference.json --output validation.json
```

The `MC_n4b0t1c1` and `MC_n4b1t1c1` rows run on a copy of the package with this profile:

```lean
#refinement_partial_executable
#model_check { replica := Fin 4, replicaSet := OrdList (Fin 4), num := Fin 2, vw := Fin 2, ckMsg := CkN4, ckSet := OrdList CkN4, prf := PrfN4, prfSet := OrdList PrfN4, vcMsg := VCN4, vcSet := OrdList VCN4, ppMsg := PPN4, ppSet := OrdList PPN4, nvMsg := NVN4, nvSet := OrdList NVN4 } { n4b0t1c1Theory with }
```

That profile uses `{ n4b1t1c1Theory with } (maxDepth := 5)` and `--allow-partial` for the Byzantine
row.

The `MC_n4b0t1c1v2` row adds the following to the copy's Support. It adds the assumption witness
`n4b0t1c1v2Assumptions` and its `ConfiguredAssumptions` instance as copies of the `n4b0t1c1` ones,
with `4 2 3` for `4 2 2` and the second `Executable.val_onto 2` (for `vw`) changed to
`val_onto 3`:

```lean
abbrev n4b0t1c1v2Theory : ConfiguredTheory 4 2 3 :=
  theoryOf 4 2 3 ⟨[0, 1, 2, 3], by decide⟩ ⟨[], by decide⟩ 1 (fun n => decide (n = 1))
abbrev PrfV3 := Prf 4 2 3
abbrev VCV3 := VC 4 2 3
abbrev PPV3 := PP 4 2 3
abbrev NVV3 := NV 4 2 3
```

It runs this profile under `--allow-partial`:

```lean
#refinement_partial_executable
#model_check { replica := Fin 4, replicaSet := OrdList (Fin 4), num := Fin 2, vw := Fin 3, ckMsg := CkN4, ckSet := OrdList CkN4, prf := PrfV3, prfSet := OrdList PrfV3, vcMsg := VCV3, vcSet := OrdList VCV3, ppMsg := PPV3, ppSet := OrdList PPV3, nvMsg := NVV3, nvSet := OrdList NVV3 } { n4b0t1c1v2Theory with } (maxDepth := 31)
```
