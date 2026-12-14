# OneResultInv counterexamples

`OneResultInv` (part of `SafetyInv`) is violated by reachable states of `../pbft.tla` (commit
`b051d12`): two honest replicas execute different requests at the same sequence number. This
directory has two traces, guided TLC replays of them, and a script that runs them.

## Cause

The spec departs from the PBFT paper (Castro and Liskov, OSDI 1999) in two places:

1. **The new view ignores the latest stable checkpoint.** `NewView` and `AcceptNewView` compute
   `min-s` (in `GenerateO`) but do not adopt that checkpoint, so `sCheckpoint` and the low water
   mark `h` stay where they were (there is a `TODO: checkpoint and GC mlogs` at `NewView`). The new
   primary takes its next sequence number from its own pre-prepare log (`NextN`). When `O` is empty
   and that log holds nothing at or above `min-s`, it reuses a sequence number at or below the
   checkpoint: in both traces, sequence 1, which honest replicas executed in the previous view. In
   the paper (Section 4.4), the primary "inserts the proof of stability for the checkpoint with
   sequence number min-s in its log", and a backup "adds the new information to its log as
   described for the primary", so `h` becomes `min-s` and a backup accepts only sequence numbers
   above it.
2. **Counting messages, not senders.** `NewView` and `AcceptNewView` (and `AcceptViewChange`'s
   `< 2*F` cap) count view-change messages rather than distinct senders. In the paper, the primary
   waits for "2f valid view-change messages for view v+1 from other replicas". A Byzantine replica
   can send two different view-change messages for the same view and fill two quorum slots.

## Traces

Both use `R = {0, 1, 2, 3}`, `ByzR = {3}`, two requests, and views 0 to 2.

| Module | Steps | What happens |
| --- | --- | --- |
| `MC_pbft_cex.tla` | 44 | Uses both deviations. Byzantine replica 3's two view-change messages complete the view-2 quorum. Honest replicas 0 and 1 execute request 1 at sequence 1; honest replica 2 executes request 2 at sequence 1. |
| `MC_pbft_cex2.tla` | 47 | Uses only the first. Every view-change quorum has distinct senders: honest replica 0 makes checkpoint 1 stable, its view-change message carries it, the new view's `O` is empty, and `PrePrepare` reuses sequence 1. |

Each module `EXTENDS pbft` and adds a counter `pc`. Its `Init` is `Init /\ pc = 0`, and step
`s` fires when `pc = s - 1`. Each step is one action of `pbft.tla` as written, conjoined with a
constraint on its result that pins the existential choice (the message chosen, or the injected
record). No guard is edited, so if a step were not enabled, TLC would report a deadlock at that
`pc`. Each module has two configurations:

- `*_reach.cfg` checks `NotDone`. A violation at the last `pc` shows that every step fires.
- `*.cfg` checks `OneResultInv`.

Timestamps and views are bounded by cfg overrides, as `MCpbft.tla` bounds them. The traces do
not depend on those bounds: no action guard quantifies universally over them, and the one set built
from them (`O` in `GenerateO`) is empty at both new-view steps, so the same steps fire in the
unbounded spec.

## Counting senders is not enough

Every view-change quorum in the 47-step trace has distinct senders, so making `NewView`,
`AcceptNewView` and `AcceptViewChange` count distinct senders would block the 44-step trace (we checked
this with TLC) but not the 47-step one. We have not checked whether fixing the sequence numbering makes the spec safe.

## Running

With TLC 2.19 (`tla2tools.jar`, from https://github.com/tlaplus/tlaplus/releases) and Java 11 or
later:

```sh
TLA2TOOLS=/path/to/tla2tools.jar ./run.sh
```

`run.sh` copies `../pbft.tla` and the harnesses into a temporary directory and runs both
configurations of both traces (about 20 seconds). Expected output:

```
== MC_pbft_cex_reach
Error: Invariant NotDone is violated.
/\ pc = 44
== MC_pbft_cex
Error: Invariant OneResultInv is violated.
/\ pc = 44
== MC_pbft_cex2_reach
Error: Invariant NotDone is violated.
/\ pc = 47
== MC_pbft_cex2
Error: Invariant OneResultInv is violated.
/\ pc = 47
```

To run one configuration by hand:

```sh
work=$(mktemp -d)
cp ../pbft.tla MC_pbft_cex.tla MC_pbft_cex.cfg "$work/" && cd "$work"
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config MC_pbft_cex.cfg MC_pbft_cex.tla
```

TLC prints the full trace; the `pc` field numbers the steps.
