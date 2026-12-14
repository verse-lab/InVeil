---- MODULE Peterson ----
EXTENDS PetersonDefs

\* BEGIN AGENT HELPERS
PetTypeOK ==
  /\ pc \in [ProcSet -> {"a0", "a1", "a2", "a3", "cs", "a4"}]
  /\ c \in [ProcSet -> BOOLEAN]
  /\ turn \in ProcSet

PetIInv == PetTypeOK /\ Inv

LEMMA PetInitIInv == Init => PetIInv
  BY SMTT("r10") DEF Init, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other

LEMMA PetNextIInv == PetIInv /\ [Next]_vars => PetIInv'
  <1> SUFFICES ASSUME PetIInv, [Next]_vars PROVE PetIInv'
    BY SMTT("r5")
  <1>1. CASE UNCHANGED vars
    BY <1>1, SMTT("r10")
       DEF vars, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>2. ASSUME NEW self \in ProcSet, a0(self) PROVE PetIInv'
    BY <1>2, SMTT("r10")
       DEF a0, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>3. ASSUME NEW self \in ProcSet, a1(self) PROVE PetIInv'
    BY <1>3, SMTT("r10")
       DEF a1, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>4. ASSUME NEW self \in ProcSet, a2(self) PROVE PetIInv'
    BY <1>4, SMTT("r10")
       DEF a2, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>5. ASSUME NEW self \in ProcSet, a3(self) PROVE PetIInv'
    BY <1>5, SMTT("r10")
       DEF a3, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>6. ASSUME NEW self \in ProcSet, cs(self) PROVE PetIInv'
    BY <1>6, SMTT("r10")
       DEF cs, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>7. ASSUME NEW self \in ProcSet, a4(self) PROVE PetIInv'
    BY <1>7, SMTT("r10")
       DEF a4, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other
  <1>8. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, SMTT("r10")
       DEF Next, proc, ProcSet

LEMMA PetSpecIInv == Spec => []PetIInv
  BY PetInitIInv, PetNextIInv, PTL DEF Spec
\* END AGENT HELPERS

THEOREM IndInvariant == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Peterson_IndInvariant.tla
  BY PetSpecIInv, PTL DEF PetIInv
\* END AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Peterson_IndInvariant.tla

THEOREM Refinement == Spec => L!Spec
\* BEGIN AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Peterson_Refinement.tla
  <1>1. Init => L!Init
    BY SMTT("r10")
       DEF Init, L!Init, ProcSet, L!ProcSet, pc_translation, lock_translation
  <1>2. PetIInv /\ PetIInv' /\ [Next]_vars => [L!Next]_L!vars
    <2> SUFFICES ASSUME PetIInv, PetIInv', [Next]_vars
                 PROVE  [L!Next]_L!vars
      BY SMTT("r5")
    <2>1. CASE UNCHANGED vars
      BY <2>1, SMTT("r10")
         DEF vars, L!vars, ProcSet, lock_translation
    <2>2. ASSUME NEW self \in ProcSet, a0(self) PROVE [L!Next]_L!vars
      <3>1. L!l0(self)
        BY <2>2, SMTT("r10")
           DEF a0, L!l0, PetIInv, PetTypeOK, ProcSet,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10") DEF L!Next, L!proc, ProcSet
    <2>3. ASSUME NEW self \in ProcSet, a1(self) PROVE [L!Next]_L!vars
      <3>1. UNCHANGED L!vars
        BY <2>3, SMTT("r10")
           DEF a1, L!vars, PetIInv, PetTypeOK, ProcSet,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10")
    <2>4. ASSUME NEW self \in ProcSet, a2(self) PROVE [L!Next]_L!vars
      <3>1. UNCHANGED L!vars
        BY <2>4, SMTT("r10")
           DEF a2, L!vars, PetIInv, PetTypeOK, ProcSet,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10")
    <2>5. ASSUME NEW self \in ProcSet, a3(self) PROVE [L!Next]_L!vars
      <3>1. L!l1(self)
        BY <2>5, SMTT("r20")
           DEF a3, L!l1, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10") DEF L!Next, L!proc, ProcSet
    <2>6. ASSUME NEW self \in ProcSet, cs(self) PROVE [L!Next]_L!vars
      <3>1. L!cs(self)
        BY <2>6, SMTT("r10")
           DEF cs, L!cs, PetIInv, PetTypeOK, ProcSet,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10") DEF L!Next, L!proc, ProcSet
    <2>7. ASSUME NEW self \in ProcSet, a4(self) PROVE [L!Next]_L!vars
      <3>1. L!l2(self)
        BY <2>7, SMTT("r20")
           DEF a4, L!l2, PetIInv, PetTypeOK, Inv, lockcs, ProcSet, Other,
               pc_translation, lock_translation
      <3>2. QED
        BY <3>1, SMTT("r10") DEF L!Next, L!proc, ProcSet
    <2>8. QED
      BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, SMTT("r10")
         DEF Next, proc, ProcSet
  <1>3. QED
    BY <1>1, <1>2, PetSpecIInv, PTL DEF Spec, L!Spec
\* END AGENT PROOF tlaplus_examples_locks_auxiliary_vars/Peterson_Refinement.tla
====
