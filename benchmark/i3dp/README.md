# Endive and I3DP benchmarks

| Package | Veil model | Safety property |
| --- | --- | --- |
| [MongoDB logless dynamic Raft](mongo_logless_dynamic_raft/) | [MongoLoglessDynamicRaft.lean](mongo_logless_dynamic_raft/MongoLoglessDynamicRaft.lean) | At most one primary per term |
| [Leader-based consensus](consensus_forall/) | [ConsensusForall.lean](consensus_forall/ConsensusForall.lean) | No two nodes decide different values |
| [Learning switch](learning_switch/) | [LearningSwitch.lean](learning_switch/LearningSwitch.lean) | Forwarding table consistency |
| [Learning switch (I4)](learning_switch_i4/) | [LearningSwitchI4.lean](learning_switch_i4/LearningSwitchI4.lean) | Consistency of learned routes |
| [Paxos EPR](paxos_epr/) | [PaxosEpr.lean](paxos_epr/PaxosEpr.lean) | No two different values are decided |

The first four models translate [Endive's TLA+ benchmarks](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks).
Paxos EPR uses the [mypyvy model](paxos_epr/reference/SOURCE.md).
The reference notes identify the source revisions. InVeil inference and
finite validation use the supplied Lean files. The separate TLC and SMT
comparisons in the porting notes require the original Endive files. The
upstream repository has no license file, so this collection links to the
pinned sources. See the [I4 translation notes](learning_switch_i4/PORTING_NOTES.md)
for the tuple rewrites used with TLAPM.

The [four-server Raft counterexample](../../results/counterexamples/I3DP/)
shows that one step can break I3DP's proposed invariant. Whether two
primaries can occur in the same term is a separate question.

To inspect the input without an agent, run this from the repository root.

```sh
python3 scripts/infer benchmark/i3dp/mongo_logless_dynamic_raft --prepare-only
```
