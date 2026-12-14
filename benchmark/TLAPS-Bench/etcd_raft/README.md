# etcd Raft

Start with [inference.json](inference.json). Its `concrete.model` points to
the protocol and `upstream.units` maps each goal to a TLA+ proof task.

| File or directory | What to look for |
| --- | --- |
| [etcd_raft.lean](etcd_raft.lean) | The state, initialization, actions, eight safety properties and the temporal goal `CommitLiveness`. |
| [CommitLiveness/](CommitLiveness/) | A separate input package with its own manifest and model for the liveness goal alone. |
| [PORTING_NOTES.md](PORTING_NOTES.md) | The source TLA+ module and its pinned revision. |
| [Support.lean](Support.lean) and [instance.toml](instance.toml) | Executable operations and the two-server instance used for finite checks. |
| [tlc.cfg](tlc.cfg) and [tlc-defs.tla](tlc-defs.tla) | The TLC configuration and supporting TLA+ definitions, including a starting snapshot. |

[Follow the safety proof and liveness counterexample](../../README.md#following-the-raft-results)
