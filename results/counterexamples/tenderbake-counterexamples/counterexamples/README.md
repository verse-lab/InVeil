# Tenderbake: two issues found with TLC

Both are on the unmodified `../Tenderbake.tla` (commit `bd45384`). The harnesses here only add
constants, a scripted trace, and properties to check.

## 1. `Validity` is violated

`Validity == \A p \in CORRECT_PROCS : validChain(blockchain[p], head_cert[p])` fails: a correct
process appends a block that its own certificate does not justify.

**Cause.** A process can collect an endorsement quorum without having locked a value:
`updateEndorsable` locks only when it handles an Endorse message in phase `E` or `E_`, but Endorse
messages can also be handled earlier (by an observer in phase `P_`, or by a committee member before
it reaches `E`). When the process then advances, `get_decision` builds the decided block from its
lock, `locked_round[p] = 0` and `locked_value[p] = NULL`, rather than from the value and round that
the endorsements are for. `justify` then rejects the block: `isValidEQC(l, 0, …)` compares round 0
with the certificate's round 1, and the `l = 1 /\ r = 1` case does not apply.

**Traces.**

- `MC_trace.tla`: 26 steps on upstream's own model (`MC_safety.tla` and `MC_safety.cfg` constants,
  upstream's `Hash.java`): processes 0..4, faulty {0}, `Committee[1] = {0, 2, 3, 4}`,
  `Proposer[1][1] = 2`. Process 2 proposes, 2, 3 and 4 preendorse and endorse, and observer 1
  handles the proposal and the three Endorse messages in phase `P_`, moves to `PE_` and `E_`, and
  advances (`ObserveE_advance`). Its chain is then the block
  `[level 1, round 0, proposer 2, contents NULL, eQC = the three round-1 Endorse messages]` on
  genesis. No faulty action is used. Each step is one disjunct of `Next` as written, conjoined with
  a constraint that pins the event it handles or the phase it moves to; `MC_trace_reach.cfg`
  checks that all 26 steps fire.
- `MC_tb.tla` with `MC_tb_validity.cfg`: a small instance (2 correct processes, no faulty ones,
  every process in every committee, `Hash` the identity, level and round at most 2). Plain BFS
  finds the violation at depth 9, in a few seconds. Here process 2, a committee member, advances
  with `locked_round = 0`.

## 2. The validity check for Preendorsements messages compares the wrong values

A Preendorsements message carries a preendorsement quorum certificate (pQC). `isValidMessage`
checks it with

```tla
/\ msg.pred = hash(head(p))
/\ isValidPQC(level[p], msg.round, head(p).header.pred, u, _pQC)
```

Two arguments look wrong:

- **Predecessor.** The pQC's preendorsements point at `hash(head(p))`, the same hash the line
  above requires of the message, but the check compares them with `head(p).header.pred`, the head's
  own predecessor.
- **Round.** The pQC comes from the round in which the sender's value became endorsable, which can
  be earlier than the message's round, but the check requires it to equal `msg.round`.

For comparison, the `Propose` case of `isValidMessage` checks its pQC with `hash(head(p))` and the
pQC's own round (`eR`). `isValidPQC` accepts anything at level 1, round 1, so as far as we can tell
a Preendorsements message is accepted only there. This affects progress (a locked baker cannot
justify its lock to others), not safety.

**Checks** (`MC_pqc.tla`, on the small instance above):

| Config | Property | Result |
| --- | --- | --- |
| `pqc_reachable.cfg` | `NoCandOutside11` | violated at depth 13: a Preendorsements message with a non-empty pQC reaches `isValidMessage` (it passes the event handler's level, predecessor, round and committee checks) at level 1, round 2 |
| `pqc_round.cfg` | `PQCRoundIsMsgRound` | violated: a reachable round-2 message carries a round-1 pQC |
| `pqc_fixed.cfg` | `NoFixedBothAcceptOutside11` | violated: with the predecessor `hash(head(p))` and the pQC's own round, the check would accept such a message |
| `pqc_never.cfg` | `AcceptedOnlyAt11`, `NeverStoredOutside11`, `PQCPredNeverHeaderPred` | no violation in 56.6 M distinct states, every state through depth 17 checked (4 workers, stopped after 30 minutes; the search does not terminate) |

So the current check never accepts these messages outside level 1, round 1 within those bounds,
and a corrected check would accept a message that is reachable. Beyond the bound, the argument is
the one above: the pQC's predecessor is `hash(head(p))`, which differs from
`head(p).header.pred`.

## Running

With TLC 2.19 (`tla2tools.jar`, from https://github.com/tlaplus/tlaplus/releases) and Java 11 or
later with `javac`:

```sh
TLA2TOOLS=/path/to/tla2tools.jar ./run.sh
```

`run.sh` copies the spec and the harnesses into a temporary directory, compiles `../Hash.java`
there, and runs every config except `pqc_never.cfg` (under a minute in total). Expected output:

```
== MC_trace_reach
Error: Invariant NotDone is violated.
/\ pc = 26
== MC_trace
Error: Invariant Validity is violated.
/\ pc = 26
== MC_tb_validity
Error: Invariant Validity is violated.
== pqc_reachable
Error: Invariant NoCandOutside11 is violated.
== pqc_round
Error: Invariant PQCRoundIsMsgRound is violated.
== pqc_fixed
Error: Invariant NoFixedBothAcceptOutside11 is violated.
```

(TLC also prints the depth of each search.) To run the long check, copy `../Tenderbake.tla`,
`../Hash.tla`, `MC_tb.tla` and `MC_pqc.tla` into one directory with `pqc_never.cfg` and run

```sh
java -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC -workers 4 -config pqc_never.cfg MC_pqc.tla
```

and stop it when you like.
