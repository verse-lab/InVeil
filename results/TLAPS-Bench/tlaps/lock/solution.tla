---- MODULE Lock ----
EXTENDS LockDefs

\* BEGIN AGENT HELPERS
LockTypeOK ==
  /\ pc \in [ProcSet -> {"l0", "l1", "cs", "l2"}]
  /\ lock \in {0, 1}

LockIndInv == LockTypeOK /\ LockInv
\* END AGENT HELPERS

THEOREM MutualExclusion == Spec => []LockInv
\* BEGIN AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Lock_MutualExclusion.tla
<1>1. Init => LockIndInv
  BY SMTT("r10") DEF Init, LockIndInv, LockTypeOK, LockInv, lockcs, ProcSet
<1>2. LockIndInv /\ [Next]_vars => LockIndInv'
  <2> SUFFICES ASSUME LockIndInv, [Next]_vars PROVE LockIndInv'
    OBVIOUS
  <2> USE DEF LockIndInv, LockTypeOK, LockInv, lockcs, ProcSet
  <2>1. ASSUME NEW self \in 1..2, l0(self) PROVE LockIndInv'
    BY <2>1, SMTT("r10") DEF l0
  <2>2. ASSUME NEW self \in 1..2, l1(self) PROVE LockIndInv'
    BY <2>2, SMTT("r10") DEF l1
  <2>3. ASSUME NEW self \in 1..2, cs(self) PROVE LockIndInv'
    BY <2>3, SMTT("r10") DEF cs
  <2>4. ASSUME NEW self \in 1..2, l2(self) PROVE LockIndInv'
    BY <2>4, SMTT("r10") DEF l2
  <2>5. CASE UNCHANGED vars
    BY <2>5, SMTT("r10") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, Zenon DEF Next, proc
<1>3. LockIndInv => LockInv
  BY Zenon DEF LockIndInv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Lock_MutualExclusion.tla
====
