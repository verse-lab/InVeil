# PirateShip committed branch append-only counterexample

TLC checks the original `CommittedBranchAppendOnlyProp` on the PirateShip
benchmark at TLAPS-Bench commit
`596963bbaff1b46b88c4962bb442764888c5d291`. It finds a violation at step 32,
when replica 2 handles `ReceiveNewView(2, 3)`. The initial state is TLC state 1,
so the violation is reported at state 33.

There are four replicas, with `u = 1`, `fsafe = 1`, and replica 3 designated
Byzantine. The execution takes no Byzantine actions, so `byzActions` stays 0.
There is no `Small` state constraint. At step 25, view 2's leader (replica 2)
stabilizes and advances its commit index from 1 to 3. View 3 then selects a
different branch with a higher audit-QC view. At step 32, replica 2's commit
index stays 3, but its committed batches' transaction sequences change from
`[<<1>>, <<2>>, <<>>]` to `[<<1>>, <<>>, <<1>>]`. The old second batch contains
transaction 2, so the exception allowing empty old batches does not apply.

## Reproduce with TLC

Run these commands from this directory with Java and a TLC jar. The replay
was checked with TLC `2026.09.25.163503` (revision `8f4bc8b`).

```sh
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config ReplayOriginal.cfg Replay.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -workers 1 -config ReplayFair.cfg ReplayFair.tla
```

- The first run checks the upstream property directly. Expect
  `Action property CommittedBranchAppendOnlyProp is violated` with 33 distinct
  states.
- The second run conjoins the original `Fairness` and checks the negation of
  fair completion. Expect `Temporal property NoFairCompletion was violated`.
  The reported behavior executes the same 32 steps, then six discard actions
  and stutters. The config disables TLC's deadlock check so that it can
  check this stuttering suffix. This shows that the bad prefix can occur under the original
  fairness conditions.

The replay modules select actions and choices from the original protocol.
The model is byte-for-byte the benchmark module at the pinned revision.
The bundled dependencies are from CommunityModules and TLAPM.

[Benchmark source](https://github.com/specula-org/tlaps-bench/tree/596963bbaff1b46b88c4962bb442764888c5d291/benchmark/proof-from-scratch-module/PirateShip) · [CommunityModules license](https://github.com/tlaplus/CommunityModules/blob/master/LICENSE) · [TLAPM license](https://github.com/tlaplus/tlapm/blob/main/LICENSE)
