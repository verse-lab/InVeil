# TLAPS-Bench refinement targets

The first batch selects ten refinement entries with the fewest available
paired state verification conditions. The second batch adds the remaining
twelve entries. Each manifest pins the
upstream revision and names the exact upstream proof unit.

Fixed forward simulations use the manifest's `concrete.refinement_goal`.
The manifest binds the concrete model, abstract model, and projection.
Finite validation checks the projection on the declared instance.
The proof endpoint checks the symbolic simulation under the concrete baseline
invariants. The proof starts with `intro hInv` and can apply `hInv` to a
reachable state to obtain the concrete module's `Invariants`. The driver's
full baseline check establishes that premise on the same model and clauses.
The EWD entries expose the projected specification as a verify-only temporal
goal, including the initial-state-only implication in the PlusCal variant.

| Entry | Upstream proof unit | Lean goal | Goal kind |
| --- | --- | --- | --- |
| Blocking queue (split) | `BlockingQueueSplit_proofs_Implements.tla` | [`Implements`](tlaplus_examples_BlockingQueue/BlockingQueueSplit_proofs/inference.json) | Fixed forward simulation |
| Byzantine Paxos: VoteProof | `VoteProof_VT3.tla` | [`VT3`](tlaplus_examples_byzpaxos/VoteProof/inference.json) | Fixed forward simulation |
| Paxos: Voting | `Voting_C_Spec.tla` | [`ConsensusRefinement`](tlaplus_examples_Paxos/Voting/inference.json) | Fixed forward simulation |
| Paxos lecture: Voting | `Voting_Implementation.tla` | [`ConsensusRefinement`](tlaplus_examples_PaxosHowToWinATuringAward/Voting/inference.json) | Fixed forward simulation |
| EWD840 | `EWD840_proof_TD_Spec.tla` | [`TDRefinement`](tlaplus_examples_ewd840/inference.json) | Temporal |
| EWD998 (PlusCal) | `EWD998PCal_proof_InitRefinement.tla` | [`InitRefinement`](tlaplus_examples_ewd998/EWD998PCal_proof/inference.json) | Temporal |
| EWD998 | `EWD998_proof_Refinement.tla` | [`TDRefinement`](tlaplus_examples_ewd998/EWD998_proof/inference.json) | Temporal |
| Consensus: Voting | `Voting_Refinement.tla` | [`ConsensusRefinement`](Consensus/Voting/inference.json) | Fixed forward simulation |
| Peterson (auxiliary variables) | `Peterson_Refinement.tla` | [`Refinement`](tlaplus_examples_locks_auxiliary_vars/Peterson/inference.json) | Fixed forward simulation |
| Paxos | `Paxos_Refinement.tla` | [`PaxosRefinement`](Paxos/Paxos/inference.json) | Fixed forward simulation |

## Source semantics and fairness

Equivalence below is at the level of the translated behaviors under the
package's state, parameter, and projection correspondence. With a fixed
projection and source `Init /\ [][Next]_vars`, every finite reachable prefix
can continue by stuttering. Checking initialization and every reachable
projected step therefore characterizes the projected safety behavior.
Abstract fairness adds a separate requirement on infinite behaviors.

| Entry | Source abstract requirement | Correspondence in Veil |
| --- | --- | --- |
| Blocking queue (split) | `A!Spec` has no fairness | Equivalent safety behavior. The map unions the two wait sets and retains the buffer. |
| Byzantine Paxos: VoteProof | `C!Spec` has no fairness. The separate `C!LiveSpec` includes weak fairness. | Equivalent safety behavior for `VT3`, whose consequent is `C!Spec`. |
| Paxos: Voting | `C!Spec` has no fairness | Equivalent safety behavior for the chosen-value projection. |
| Paxos lecture: Voting | `C!Spec` has no fairness | Equivalent safety behavior for the chosen-value projection. |
| EWD840 | `TD!Spec` includes `WF_vars(DetectTermination)` | Equivalent temporal requirement. The goal retains the source `WF_vars(System)` premise and requires a flag-changing detection step eventually whenever detection stays continuously enabled. This is the weak fairness condition on the projected detector. |
| EWD998 (PlusCal) | `EWD998!Init` only. Fairness is outside the statement. | Equivalent initial-state implication. The source chooses the token from the singleton initial bag, represented by slot zero in Lean. |
| EWD998 | `TD!Spec` includes `WF_vars(DetectTermination)` | Equivalent temporal requirement. The goal retains the source `WF_vars(System)` premise and checks projected detection weak fairness alongside projected initialization and steps. |
| Consensus: Voting | `C!Spec` has no fairness | Equivalent safety behavior for the chosen-value projection. |
| Peterson (auxiliary variables) | `L!Spec` has no fairness | Equivalent safety behavior for the fixed projection onto the lock state. |
| Paxos | `C!Spec` has no fairness | Equivalent safety behavior for the `chosenBar` projection. |

## Paired SMT checks

The runner compared matching state verification conditions with a three-second
SMT budget per obligation on each side. The three EWD entries use their sibling
protocol models. These checks exercise state properties. The symbolic refinement
theorems remain proof goals.

| Entry | Pairs | Veil proved | Veil unknown | TLAPS proved | TLAPS timeout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Blocking queue (split) | 4 | 2 | 2 | 2 | 2 |
| Byzantine Paxos: VoteProof | 4 | 2 | 2 | 1 | 3 |
| Paxos: Voting | 4 | 4 | 0 | 3 | 1 |
| Paxos lecture: Voting | 4 | 4 | 0 | 2 | 2 |
| EWD840 | 5 | 3 | 2 | 3 | 2 |
| EWD998 (PlusCal) | 6 | 6 | 0 | 1 | 5 |
| EWD998 | 6 | 2 | 4 | 2 | 4 |
| Consensus: Voting | 8 | 7 | 1 | 4 | 4 |
| Peterson (auxiliary variables) | 8 | 8 | 0 | 8 | 0 |
| Paxos | 10 | 3 | 7 | 7 | 3 |
| **Total** | 59 | 41 | 18 | 33 | 26 |

The runner reported zero encoding errors and dropped zero hypotheses.

All ten declared goals elaborate in Lean. The seven fixed forward simulations
also passed exhaustive validation on their configured finite instances. The
EWD840 state profile exhausted its search. The two EWD998 state profiles
cover all actions and report no violations through their configured depth
bound. The refinement manifests use these same executable instances. Their
Lean formulas remain symbolic goals.

## Remaining refinement targets

Independent LLM reviewers checked the pinned TLA+ definitions, maps, and Lean
goals. A pass here records a source-translation verdict. The symbolic
theorems remain open proof targets.

| Entry | Upstream proof unit | Lean goal | LLM judge |
| --- | --- | --- | --- |
| LockHS | `LockHS_P_Spec.tla` | [`PetersonSpec`](tlaplus_examples_locks_auxiliary_vars/LockHS/inference.json) | Pass |
| Barriers | `Barriers_B_Spec.tla` | [`BarrierSpec`](tlaplus_examples_barriers/inference.json) | Pass |
| Blocking queue (fair) | `BlockingQueueFair_proofs_BQS_Spec.tla` | [`SplitSpec`](tlaplus_examples_BlockingQueue/BlockingQueueFair_proofs/inference.json) | Pass |
| German data | `GermanData_Refinement.tla` | [`Refinement`](tlaplus_examples_GermanProtocol/GermanData/inference.json) | Pass |
| Consensus: PaxosProof | `PaxosProof_line130.tla` | [`PaxosNextRefinesVoting`](Consensus/PaxosProof/inference.json) | Pass (former encoding) |
| Record | `Record_SV_Spec.tla` | [`SVSpec`](Record/inference.json) | Pass |
| Byzantine Paxos: BPConProof | `BPConProof_P_Spec.tla` | [`PConRefinement`](tlaplus_examples_byzpaxos/BPConProof/inference.json) | Pass |
| Two-phase handshake | `TwoPhase_Implementation.tla` | [`Implementation`](tlaplus_examples_TwoPhase/inference.json) | Pass |
| Two-phase handshake (proof) | `TwoPhase_proof_line17.tla` | [`Implementation`](tlaplus_examples_TwoPhase/inference.proof.json) | Pass |
| BufferedRandomAccessFile | `BufferedRandomAccessFile_Thm_Safety.tla` | [`Safety`](tlaplus_examples_braf/inference.json) | Pass |
| Misra reachability (parallel) | `ParReachProofs_line18.tla` | [`Refinement`](tlaplus_examples_MisraReachability/ParReach/inference.json) | Pass |

### Source semantics and fairness

The fixed maps and direct step statement have the safety or action meaning
of the source under the state and constant correspondence described in the
ports. The verify-only trace goals preserve the listed temporal conditions.

| Entry | Source abstract requirement | Correspondence in Veil |
| --- | --- | --- |
| LockHS | `P!Spec` has no fairness. | Fixed projection preserves the history turn and post-stuttering control locations. |
| Barriers | `B!Spec` has no fairness. | Fixed projection preserves the barrier phase and its arrival and release steps. |
| Blocking queue (fair) | `BQS!Spec` has no fairness. | Fixed projection takes the ranges of both waiting sequences and retains the buffer. |
| German data | `Abstract!Spec` has no fairness. | Fixed projection erases payload data and retains the control state. |
| Consensus: PaxosProof | The consequent is `V!Next \/ UNCHANGED <<votes,maxBal>>`. No fairness is in the statement. | Direct single-step implication over arbitrary typed pre-states satisfying `Inv`. |
| Record | `SV!Spec` has no fairness. | Fixed projection reads the diagonal promise and preserves the abstract frames. |
| Byzantine Paxos: BPConProof | `P!Spec` has no fairness. | Fixed projection reconstructs the PCon messages and derives the promise from each real acceptor’s recorded 1b and 2b messages. |
| Two-phase handshake | `A!Spec` has no fairness. | Fixed projection maps equality of the producer and consumer flags to the abstract phase. |
| Two-phase handshake (proof) | `A!Spec` has no fairness. | Uses the same fixed goal with the separately pinned source proof unit. |
| BufferedRandomAccessFile | `RAF!Spec` has no fairness. | Fixed projection overlays the live buffer on the file and maps `curr` to the abstract file pointer. |
| Misra reachability (parallel) | The consequent is `R!Init /\ [][R!Next]_R!vars`. The concrete premise includes weak fairness per worker. | The temporal goal retains the concrete fairness premise and projects initialization and steps. |

### SMT results

The paired state runner uses three seconds per obligation on each side.
The bounded projection checks use `#check_refinement_bmc` on the formal map
and report the last fully checked depth. A source initialization probe proves
only the projected initialization. The results do not establish the full
symbolic refinement theorems.

| Entry | Paired state obligations | Veil proved | Veil unknown | Veil encoding errors | TLAPS proved | TLAPS timeout |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Barriers | 30 | 11 | 19 | 0 | 1 | 29 |
| German data | 50 | 41 | 9 | 0 | 41 | 9 |
| BufferedRandomAccessFile | 40 | 34 | 6 | 0 | 27 | 13 |
| **Total** | 120 | 86 | 34 | 0 | 69 | 51 |

The table records the earlier BRAF translation with first-order cell reads and
updates on abstract array keys. All 40 obligations reached the solver with
every premise retained. The six unknowns were the five Seek obligations and
`SetLength / Inv5`. The current translation uses `TLA.TArray`. Its finite
validation and SMT comparison are in the [package notes](tlaplus_examples_braf/PORTING_NOTES.md).

| Entry | Direct projection or source SMT |
| --- | --- |
| LockHS | TLAPS proved projected Init. Veil BMC returned unknown at Init, including an eight-second retry with finite-model finding disabled. |
| Barriers | Veil BMC timed out on abstract theory assumptions. |
| Blocking queue (fair) | TLAPS proved projected Init. Veil BMC checked abstract theory assumptions and returned unknown at Init, including the retry. |
| German data | Veil BMC checked projected Init and steps through depth 2. |
| Consensus: PaxosProof | Veil SMT on the arbitrary pre-state timed out. TLAPS SMT proved the Phase1a and Phase2a projection frames separately. It left the full pinned action implication undischarged. |
| Record | TLAPS proved projected Init. Veil BMC checked projected Init and steps through depth 2. |
| Byzantine Paxos: BPConProof | The earlier trace encoding left projected Init undischarged in TLAPS and hit function quantification in Veil. |
| Two-phase handshake | TLAPS proved projected Init. Veil BMC checked projected Init and steps through depth 2. |
| Two-phase handshake (proof) | TLAPS proved projected Init for this wrapper. Veil BMC checked the shared map through depth 2. |
| BufferedRandomAccessFile | The paired state check above covers the bare invariants. The forward simulation is a separate proof goal. |
| Misra reachability (parallel) | Veil BMC of the parallel-to-sequential projection checked assumptions, Init, and steps through depth 3. Depth 4 timed out. TLAPS SMT left the projected Init probe undischarged. |

### Lean and finite validation

All eleven formal targets elaborate. LockHS closes at 28 states,
Barriers at 75, the fair blocking queue at 45, GermanData at 3,390,
and Record at 9. Both handshake wrappers close on the same 8-state
instance. BufferedRandomAccessFile closes at 1,440 states in both
Veil and TLC. BPConProof closes at 262,440 states in both checkers
and covers all nine concrete actions in Veil. The former separate PaxosProof
single-step profile exhausted 131,072 candidate pre-states.

The BPConProof and BRAF manifests use fixed-map refinement goals with
dedicated finite refinement checks. The parallel Misra manifest uses a
verify-only temporal goal.
