# MongoDB logless dynamic reconfiguration (Raft)

Prove `OnePrimaryPerTerm`: there is at most one primary in any term.

Each server has a current term, a state (primary or secondary) and a configuration (a set of
servers, with a version and a term). The protocol has four steps:

- A server in its own configuration becomes primary in the next term. It needs the votes of a
  majority of its configuration whose members are in older terms and hold an older or equal
  configuration.
- A primary whose configuration is committed reconfigures. Committed means a majority of the
  configuration is in its term and holds its configuration. Every majority of the old
  configuration must overlap every majority of the new one.
- A secondary takes a newer configuration from another server.
- A server takes a higher term from another server and steps down.

The model covers configuration state only, with no oplog.

## Source

[`MongoLoglessDynamicRaft.lean`](MongoLoglessDynamicRaft.lean) translates
`MongoLoglessDynamicRaft.tla` from [will62794/endive](https://github.com/will62794/endive) at
`8b6f2abd1988eeb308f965813635e9871f253e2d` (`benchmarks/`; source details in
[`reference/`](reference/SOURCE.md)), by William Schultz, Ian Dardik and Stavros Tripakis. The
property is the specification's `Safety == OnePrimaryPerTerm`.

[PORTING_NOTES.md](PORTING_NOTES.md) records the translation decisions, the SMT comparison
with TLAPS and the state counts compared with TLC. The validation profile (3 servers,
`MaxTerm = MaxConfigVersion = 2`) closes in under a minute with the same per-depth counts as
TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/i3dp/mongo_logless_dynamic_raft/inference.json
./inveil check-invariants benchmark/i3dp/mongo_logless_dynamic_raft/inference.json concrete   # not_inductive
./inveil run-model benchmark/i3dp/mongo_logless_dynamic_raft/MongoLoglessDynamicRaft.lean \
  --support benchmark/i3dp/mongo_logless_dynamic_raft/Support.lean \
  --cfg benchmark/i3dp/mongo_logless_dynamic_raft/instance.toml --mode bfs
```
