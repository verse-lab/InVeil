---- MODULE Consensus ----
EXTENDS ConsensusDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* <<Next>>_vars is enabled exactly when nothing has been chosen yet.  The *)
(* right-hand side is written as ~(chosen # {}) (not chosen = {}) so that  *)
(* the PTL backend sees the same atom as in Success and LiveSpecEquals.    *)
(***************************************************************************)
LEMMA CnsEnabledNextIff == (ENABLED <<Next>>_vars) <=> ~(chosen # {})
<1>1. ASSUME chosen = {} PROVE ENABLED <<Next>>_vars
  <2>1. PICK w \in Value : TRUE
    BY ValueNonempty, SMTT("r30")
  <2>2. <<{w}>> # <<chosen>>
    BY <1>1, SMTT("r30")
  <2>3. \E c : (chosen = {} /\ \E v \in Value : c = {v}) /\ ~(<<c>> = <<chosen>>)
    BY <1>1, <2>1, <2>2, SMTT("r30")
  <2>4. QED
    BY <2>3, ExpandENABLED, SMTT("r30") DEF Next, vars
<1>2. ASSUME ENABLED <<Next>>_vars PROVE chosen = {}
  BY <1>2, ExpandENABLED, SMTT("r30") DEF Next, vars
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")
\* END AGENT HELPERS

THEOREM Invariance == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/Consensus_Invariance.tla
<1>1. Init => Inv
  BY FS_EmptySet, SMTT("r30") DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    BY SMTT("r30")
  <2>1. CASE Next
    BY <2>1, FS_Singleton, SMTT("r30") DEF Inv, TypeOK, Next
  <2>2. CASE UNCHANGED vars
    BY <2>2, SMTT("r30") DEF Inv, TypeOK, vars
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_byzpaxos/Consensus_Invariance.tla

THEOREM Liveness == LiveSpec => Success
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/Consensus_Liveness.tla
<1>1. <<Next>>_vars => (chosen # {})'
  BY SMTT("r30") DEF Next, vars
<1>2. QED
  BY <1>1, CnsEnabledNextIff, PTL DEF LiveSpec, Success
\* END AGENT PROOF tlaplus_examples_byzpaxos/Consensus_Liveness.tla

THEOREM LiveSpecEquals ==
          LiveSpec <=> Spec /\ ([]<><<Next>>_vars \/ []<>(chosen # {}))
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/Consensus_LiveSpecEquals.tla
BY CnsEnabledNextIff, PTL DEF LiveSpec
\* END AGENT PROOF tlaplus_examples_byzpaxos/Consensus_LiveSpecEquals.tla
====
