# A counterexample to etcd_raft `CommitLiveness`

**Fixed upstream.** [TLAPS-Bench #207](https://github.com/specular-org/TLAPS-Bench/pull/207)
strengthened the [receive fairness assumptions](https://github.com/specular-org/TLAPS-Bench/blob/bb81f1169c7e3dc448645cb004208e885fca61dd/source/etcd_raft/etcd_raft.tla#L960-L983)
on December 9, 2026. The loop below no longer satisfies `ReceiveThrough` fairness.

This replay uses [TLAPS-Bench at `548406c`](https://github.com/specular-org/TLAPS-Bench/blob/548406c6bc88c379c1febf3521c3d06d6aca852c/benchmark/proof-from-scratch-module/etcd_raft/etcd_raft.tla#L47-L49),
where `CommitLiveness` is false.
In a two-server run the leader `s0` holds two entries of its own term
forever and never commits either of them, yet the run satisfies every
conjunct of `LiveSpec(s0, {s0, s1}, 2)`. The cause is the premise
`SF_vars(ReceiveThrough(l, j, n))` in `ReplicationFairness`. The premise is
satisfied when the follower rejects a request, so it never forces the follower
to receive a request it would accept.

This directory contains a TLC replay of the counterexample. The replay only
selects actions and their parameters. The benchmark's own actions update the
state. TLC checks every step and every fairness condition along the run.

| Property | Model revision | TLC result |
| --- | --- | --- |
| `CommitLiveness`, `l = s0`, `Q = {s0, s1}`, `n = 2` | `548406c` (etcd files last changed in `a960a74`, #191) | All replay checks pass. 40 states: a 15-step prefix and 4 iterations of a 6-step loop. |

The original replay used TLC `2026.09.25.163503` (revision `8f4bc8b`).

## The defect

`ReceiveThrough(l, j, n)` holds when a step receives *some* `"app"` request
from `l` to `j` in `l`'s current term whose range covers `n`
(`mprevLogIndex < n <= mprevLogIndex + Len(mentries)`). `Receive(m)` includes
`RejectAppendEntriesRequest`. In `ReplicationNext`, the leader may send
`AppendEntries(i, j, <<b, e>>)` with any `b` in
`matchIndex[i][j]+1 .. Len(log[i])+1`. A request with `b` beyond the follower's
log covers `n`, but the follower rejects it.

So the leader can keep sending such a request, and the follower can keep
rejecting it. Each rejection is a `ReceiveThrough` step, which satisfies the
strong-fairness premise. The request that `SendThrough(l, j, n)` sends, with
`prevLogIndex = matchIndex[l][j]`, would be accepted. Nothing forces the
follower to receive it, so it stays in `messages`. Then `matchIndex[l][j]`
never reaches `n`, no quorum agrees on `n`, and `commitIndex[l]` stays below
`n`.

## The run

`Server = InitServer = {s0, s1}`, `l = s0`, `Q = {s0, s1}` (the only quorum),
`n = 2`.

Prefix (15 steps): `Timeout(s0)`; `RequestVote(s0, s0)`; `RequestVote(s0, s1)`;
`Ready(s0)`; `s1` receives the vote request (`UpdateTerm`, then
`HandleRequestVoteRequest`, which grants the vote); `Ready(s1)`; `s0` receives
both votes; `BecomeLeader(s0)`; `ClientRequest(s0, 0)` twice; `AppendEntriesToSelf(s0)`;
`Ready(s0)`; `s0` receives its own acknowledgement, so `matchIndex[s0][s0] = 2`.
Now `s0` is leader in term 1 with two term-1 entries, `s1` has an empty log,
and `CurrentTermEntry(s0, 2)` holds.

Loop body (6 steps), repeated forever:

| Step | Action | Effect |
| --- | --- | --- |
| a | `AppendEntries(s0, s1, <<1, 3>>)` | This is `SendThrough(s0, s1, 2)`. It sends request `G`: prevLogIndex 0, entries 1..2. `s1` would accept it. |
| b | `AppendEntries(s0, s1, <<2, 3>>)` | Sends request `B`: prevLogIndex 1, entry 2. `B` also covers index 2. |
| c | `Ready(s0)` | Moves `G` and `B` into `messages`. |
| d | `Receive(B)` by `s1`: `RejectAppendEntriesRequest` | `s1`'s log is empty, so `logOk` is false. This is a `ReceiveThrough(s0, s1, 2)` step. |
| e | `Ready(s1)` | Moves the reject response into `messages`. |
| f | `Receive` of the reject by `s0` | `HandleAppendEntriesResponse` with `msuccess = FALSE`. `matchIndex` is unchanged. |

After each iteration the state is the loop entry state with one more copy of
`G` in `messages`. No other variable changes.

## Why the run satisfies `LiveSpec(s0, {s0, s1}, 2)`

- `Spec`: every step is a `Next` step.
- `StableReplication`: from `BecomeLeader(s0)` on, `s0` is leader in term 1 and
  `s1` is in term 1. Every loop step is a `ReplicationNext` step that keeps
  `currentTerm[s0]` and `state[s0]`, so `StableReplicationNext` holds.
- `WF_vars(Ready(j) /\ RecordEvents)` for `j` in `Q`: taken in every iteration
  (steps c and e).
- `WF_vars(SendThrough(s0, s1, 2))`: taken in every iteration (step a).
- `SF_vars(ReceiveThrough(s0, s1, 2))`: taken in every iteration (step d).
- `WF_vars(matchIndex[l][l] < n /\ AppendEntriesToSelf(l) /\ RecordEvents)`:
  disabled throughout the loop, because `matchIndex[s0][s0] = 2`.
- `WF_vars(AdvanceCommitIndex(l) /\ RecordEvents)`: disabled throughout the
  loop as an `<<_>>_vars` action. `matchIndex[s0][s1] = 0`, so no index in
  `1..2` has a quorum, and `AdvanceCommitIndex` can only stutter.
- `SF_vars(ReceiveAckThrough(s0, j, 2))`: disabled throughout the loop. `s0`
  consumes its own acknowledgement in the prefix, and `s1` sends only rejects.

`CommitProgress(s0, 2)` fails. `CurrentTermEntry(s0, 2)` holds in every state
from the second `ClientRequest` on, and `commitIndex[s0] = 0` in every state.

## Why TLC cannot find this as a lasso

The run is not ultimately periodic, because the number of copies of `G` in
`messages` grows by one per iteration. This holds for every counterexample of
this kind, not only for this run. While `matchIndex[l][j] < n`,
`WF(SendThrough)` keeps adding `G`. A copy of `G` can leave `messages` in only
three ways:

- `DropMessage`, which `StableReplicationNext` forbids between members of `Q`.
- A reject by `j`, which cannot happen while `j` holds `l`'s entry at
  `matchIndex[l][j]`.
- Acceptance, which produces a success acknowledgement. Receiving that
  acknowledgement raises `matchIndex[l][j]`, which breaks the loop; leaving it
  unreceived makes acknowledgements accumulate instead.

So TLC's liveness checking, which works on finite state graphs, does not report
this run. The replay therefore checks a finite part of the run, and the
argument above extends it. Each iteration starts from the loop entry state plus
copies of `G`, and no loop step reads the multiplicity of `G`.

## What the replay checks

`CommitLivenessReplay.tla` extends `etcd_raftDefs`, so it uses the benchmark
definitions unchanged. With `MaxLoops = 4` it checks:

- `StepsAreNext`: `[][Next]_vars` for every step.
- `StableInLoop`: every loop step satisfies `StableReplicationNext(s0, Q)` and
  changes `vars`.
- `LoopObligations`: step a is `SendThrough(s0, s1, 2)`, step d is
  `ReceiveThrough(s0, s1, 2)`, and steps c and e are `Ready(s0)` and `Ready(s1)`.
- `LoopState`, in every loop state: `CurrentTermEntry(s0, 2)`,
  `commitIndex[s0] < 2`, the stable leader condition, and `~ENABLED` of each
  fairness action that the loop does not take: `AppendEntriesToSelf`,
  `AdvanceCommitIndex`, and `ReceiveAckThrough(s0, j, 2)` for both `j`.
- `LoopEntry`: at each return to the loop entry, every variable except
  `messages` equals its value at the first entry, and `messages` holds exactly
  `k` copies of `G`.

## Reproducing

```sh
export TLAPS_BENCH=/absolute/path/to/TLAPS-Bench
export TLA2TOOLS_JAR=/absolute/path/to/tla2tools.jar
export COMMUNITY_LIB="$TLAPS_BENCH/lib/community"
```

From the `etcd_raft-CommitLiveness` directory:

```sh
work=$(mktemp -d)
git -C "$TLAPS_BENCH" archive 548406c6bc88c379c1febf3521c3d06d6aca852c \
  benchmark/proof-from-scratch-module/etcd_raft \
  | tar -x -C "$work" --strip-components=3
cp CommitLivenessReplay.tla CommitLivenessReplay.cfg "$work/"
cd "$work"
java -Xmx1g "-DTLA-Library=$COMMUNITY_LIB" -cp "$TLA2TOOLS_JAR" tlc2.TLC \
  -workers 1 -noGenerateSpecTE -config CommitLivenessReplay.cfg \
  CommitLivenessReplay.tla
```

Expected result: `Model checking completed. No error has been found.`, with 40
distinct states at depth 40. The run prints the loop entry state for
`k = 0..4`.
