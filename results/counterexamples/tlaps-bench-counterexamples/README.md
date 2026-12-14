# Three TLC counterexamples for TLAPS-Bench

This directory includes one PirateShip replay and two distinct ZooKeeper
LowLevel replays. The wrappers only select an action sequence and its
parameters; the original benchmark actions perform the protocol-state updates.

| Case | Model revision | TLC result |
| --- | --- | --- |
| PirateShip `CommittedBranchAppendOnlyPropCorrect` | `596963b` | Violated at state 33; the prefix has a fair continuation. |
| ZooKeeper LowLevel `PrefixConsistency`, SNAP path | PR #204 base `e32e52b` | Violated at state 135. The same replay passes all nine safety checks at merge `f964005`. |
| ZooKeeper LowLevel `PrefixConsistency`, stale-`ackSid` path | PR #204 merge `f964005` | Violated at state 140. |

These are violations of the benchmark properties. The replays do not by
themselves establish bugs in the Apache ZooKeeper implementation.

The original runs used TLC `2026.09.25.163503` (revision
`8f4bc8b`).

Set these variables before running the commands below:

```sh
export TLAPS_BENCH=/absolute/path/to/TLAPS-Bench
export TLA2TOOLS_JAR=/absolute/path/to/tla2tools.jar
export TLAPS_TLA=/absolute/path/to/TLAPS.tla
export COMMUNITY_LIB="$TLAPS_BENCH/lib/community"
```

## PirateShip

In a four-replica replay with `u = fsafe = 1` and no Byzantine actions,
`ReceiveNewView(2, 3)` changes replica 2's committed branch without advancing
its commit index. TLC reports `CommittedBranchAppendOnlyProp` at state 33. A
second replay confirms that the same prefix has a fair continuation under the
original `Fairness` assumption.

The commands below use the
CommunityModules vendored by TLAPS-Bench in `lib/community/`, pinned there to
CommunityModules commit `e5c823f1f151a17ce868fdb2190299c31b5efc32`.
From the `PirateShip` directory, prepare a temporary work directory:

```sh
work=$(mktemp -d)
git -C "$TLAPS_BENCH" show \
  596963bbaff1b46b88c4962bb442764888c5d291:benchmark/proof-from-scratch-module/PirateShip/PirateShipProof/PirateShip.tla \
  > "$work/PirateShip.tla"
cp Replay.tla ReplayFair.tla ReplayOriginal.cfg ReplayFair.cfg \
  "$work/"
```

Run the two commands separately because TLC returns a nonzero status when it
finds the expected counterexample:

```sh
cd "$work"
java -Xmx1g "-DTLA-Library=$COMMUNITY_LIB" \
  -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -noGenerateSpecTE -config ReplayOriginal.cfg Replay.tla
```

```sh
cd "$work"
java -Xmx1g "-DTLA-Library=$COMMUNITY_LIB" \
  -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -noGenerateSpecTE -config ReplayFair.cfg ReplayFair.tla
```

Expected messages are `Action property CommittedBranchAppendOnlyProp is
violated` and `Temporal property NoFairCompletion was violated`. The latter
means TLC found a fair completion of the selected bad prefix.

## ZooKeeper LowLevel: SNAP path before PR #204

Follower `T` processes leader `B`'s `SNAP` and records zxid `(1,1)` as committed
at index 2 before a quorum has committed it. After `B` crashes, leader `C`
commits `(3,1)` at the same index. `PrefixConsistency` fails at state 135.

PR #204 changes the delivery predicates to read `confirmedHistory`. The same
134-transition replay passes all nine configured safety checks on the merge
commit.

From the `ZooKeeper-LowLevel-pre-204` directory, run this block once for each
revision shown:

```sh
for rev in \
  e32e52be6146fecc9fffd21d9360e17faff66e75 \
  f96400505ef8e524046b2fde2b61b6b03181cdbd
do
  work=$(mktemp -d)
  git -C "$TLAPS_BENCH" archive "$rev" \
    benchmark/proof-from-scratch-module/ZooKeeper_LowLevel \
    | tar -x -C "$work" --strip-components=3
  cp ZkllCounterexample.tla ZkllCounterexample.cfg "$work/"
  cp "$TLAPS_TLA" "$work/TLAPS.tla"
  (
    cd "$work" || exit
    java -Xmx1g "-DTLA-Library=$PWD/ZkV3_7_0" \
      -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 -deadlock \
      -noGenerateSpecTE -config ZkllCounterexample.cfg ZkllCounterexample.tla
  )
done
```

The base reports `Invariant PrefixConsistency is violated` at state 135. The
merge commit reports `Model checking completed. No error has been found` after
135 distinct states.

## ZooKeeper LowLevel: stale `ackSid` path after PR #204

Follower `E` acknowledges an uncommitted proposal `p`. After `E` reconnects,
`TRUNC` removes `p` from its log, but leader `B` retains `E` in the proposal's
`ackSid`. A later acknowledgement from `D` is therefore counted with the stale
one and makes `B` confirm `p`. After `B` crashes, `C` commits a different
proposal at the same index. The two confirmed histories disagree, and
`PrefixConsistency` fails at state 140 on PR #204's merge commit.

From the `ZooKeeper-LowLevel-post-204` directory:

```sh
work=$(mktemp -d)
git -C "$TLAPS_BENCH" archive \
  f96400505ef8e524046b2fde2b61b6b03181cdbd source/ZooKeeper_LowLevel \
  | tar -x -C "$work" --strip-components=2
cp PrefixConsistencyCounterexample.tla PrefixConsistencyCounterexample.cfg \
  "$work/"
cp "$TLAPS_TLA" "$work/TLAPS.tla"
cd "$work"
java -Xmx2g -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -noGenerateSpecTE -config PrefixConsistencyCounterexample.cfg \
  PrefixConsistencyCounterexample.tla
```

Expected result: `Invariant PrefixConsistency is violated`, with 140 distinct
states at depth 140.

