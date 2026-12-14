import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V7
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V8
import VeilChain.Audit
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false

set_option chain.relativeProofNames true in
#chain_ghost AddCommitTermGhost : HashicorpRaft_v7 => HashicorpRaft_v8
  preserve [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains] from [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains]

end
