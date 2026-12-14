# I3DP's MongoLoglessDynamicRaft invariant is not inductive (4-server counterexample, TLC)

I3DP's artifact ([SoftWiser-group/I3DP](https://github.com/SoftWiser-group/I3DP/tree/7ce4948)) reports this invariant for MongoLoglessDynamicRaft,
in `MongoLoglessDynamicRaft.out` ("Inductive invariant found!"), checked on 3 servers. With 4
servers it is not inductive: a state satisfies every conjunct, and one `SendConfig` step from it
violates the conjunct

```
\A s \in Server : state[s] = Primary => \A t \in config[s] : IsNewerOrEqualConfig(s, t) \/ currentTerm[t] > currentTerm[s]
```

(`StrConj_12` in I3DP).

## Run

Needs Java 11+ and `tla2tools.jar`.

```bash
TLA2TOOLS=~/tla-tools/tla2tools.jar ./run.sh
```

To check one configuration by hand, run the following command.

```bash
java -cp ~/tla-tools/tla2tools.jar tlc2.TLC -workers 1 -config cti4.cfg MLDR_CTI4.tla
```

## What each check shows

| Config | Initial state | Invariant checked | Result |
|---|---|---|---|
| `cti4.cfg` | the 4-server state below | I3DP's whole invariant (`I3DPOutLB`) | holds in the state, violated after `SendConfig` |
| `cti4-only12.cfg` | same | `StrConj_12` alone | violated after `SendConfig` |
| `cti4-without12.cfg` | same | every other conjunct | holds on the one-step search |

TLC checks the invariant on the initial state too, so the trace (State 1 holds, State 2 violates)
shows that the state satisfies the invariant and its successor does not. `NEXT` is the spec's own
`Next` (all four actions), and `CONSTRAINT OneStep` keeps only the state and its direct successors.

The state (`MLDR_CTI4.tla`, `CTIInit`), with `InitTerm = 0` and `config[s] = Server` for all `s`:

| | state | currentTerm | configTerm | configVersion |
|---|---|---|---|---|
| n1 | Primary | 1 | 1 | 1 |
| n2 | Secondary | 1 | 1 | 1 |
| n3 | Secondary | 2 | 2 | 1 |
| n4 | Secondary | 2 | 2 | 1 |

`SendConfig(n3, n2)` gives `n2` config term 2. Then `n2 \in config[n1]` has a newer config than the
primary `n1`, and `currentTerm[n2] = 1` is not greater than `currentTerm[n1] = 1`. The servers in
term 2, `{n3, n4}`, are exactly half of `config[n1]`, so no quorum clause excludes the state. With 3
servers, `{n1, n2}` would be a majority in term 1 and the state would violate another conjunct,
which is why I3DP's 3-server check does not find it.

## Files

- `MongoLoglessDynamicRaft.tla`, `Randomization.tla`: I3DP's spec, byte-identical to
  `benchmarks/MongoLoglessDynamicRaft/` at `7ce4948`.
- `MLDR_IndCheck.tla`: I3DP's invariant, each conjunct quoted verbatim from the `IndAuto` in
  `MongoLoglessDynamicRaft.out`, as `I3DP_StrConj_k`. `TypeOKRandom` is replaced by `TypeOK` plus
  its lower bounds (`currentTerm, configTerm >= InitTerm`), as in I3DP's TLAPS proof; the state
  is within `InitTerm..MaxTerm` anyway. (`MLDR_IndCheck.tla` also holds older checks of Endive's
  invariant, unused here.)
- `MLDR_CTI4.tla`: the state (`CTIInit`) and `OneStep`.
- `cti4*.cfg`: the three configs.

- `run.sh`: runs all three.

Found while checking I3DP's invariant in Veil: Veil proves 94 of its 95 verification conditions
and cannot prove the last one (`SendConfig` / `StrConj_12`). This state was then built for 4
servers and checked with TLC. That the conjunct is also false in a reachable state is shown below.

## Update: the invariant is violated in a reachable state (4 servers)

`StrConj_12` is not just non-inductive: TLC finds it false in a state reachable from `Init` in five
steps, with 4 servers, `MaxTerm = 2`, `MaxConfigVersion = 2` (breadth-first, so a shortest trace).

```bash
cd reachable
java -cp ~/tla-tools/tla2tools.jar tlc2.TLC -workers 4 -config n4t2v2-only12.cfg MLDR_BFS4.tla
```

prints `Error: Invariant I3DP_StrConj_12 is violated.` after 18,357 distinct states, with the trace
`Init`, `BecomeLeader` (n1, term 1), `SendConfig`, `Reconfig` (n1 adds n4: config {n1,n2,n3,n4},
version 2), `BecomeLeader` (n2, term 2), `SendConfig` (n4 gets n2's config term 2). In the last
state `n1` is still primary in term 1, `n4 \in config[n1]` has a newer config than `n1`, and
`currentTerm[n4] = 0` is not greater than 1. `MongoLoglessDynamicRaft.tla` here is again I3DP's
file, byte-identical. Safety (`OnePrimaryPerTerm`)
still holds: the two primaries are in different terms.

## For comparison: the invariant of our live I3DP run holds on the same instance

`live-run/` checks the invariant our own live I3DP run found (10 conjuncts, quoted verbatim from
that run's `IndAuto` in `MLDR_Live4.tla`) with the same BFS from `Init`, 4 servers,
`MaxTerm = 2`, `MaxConfigVersion = 2`:

```bash
cd live-run
java -cp ~/tla-tools/tla2tools.jar tlc2.TLC -workers 4 -config n4t2v2.cfg MLDR_Live4.tla
```

`Model checking completed. No error has been found.` (239,831 distinct states). This says the
invariant is true on that instance, not that it is inductive.
