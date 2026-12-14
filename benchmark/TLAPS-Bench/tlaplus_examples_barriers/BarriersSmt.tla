---- MODULE BarriersSmt ----
EXTENDS BarriersDefs
PortStateTypes ==
  /\ lock \in Int
  /\ gate_1 \in Int
  /\ gate_2 \in Int
  /\ rdv \in Int
  /\ pc \in [ProcSet -> {"a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
                     "a8", "a9", "a10", "a11", "a12"}]

\* The top-level conjuncts of Inv in BarriersDefs, for paired SMT checks.
Gate1Bounds == gate_1 \in 0..N

Gate2Bounds == gate_2 \in 0..N

RendezvousCount == rdv = Cardinality(ProcsInRdv)

Gate1HasLeavingProcess == gate_1 > 0 => \E p \in ProcSet : pc[p] \in {"a5", "a6"}

Gate2HasLeavingProcess == gate_2 > 0 => \E p \in ProcSet : pc[p] \in {"a11", "a12"}

OneGateClosed == (gate_1 = 0) \/ (gate_2 = 0)

EarlyExcludesLate == (\E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"})
      => ~(\E p \in ProcSet: pc[p] \in {"a7", "a8", "a9", "a10"})

LateExcludesEarly == (\E p \in ProcSet: pc[p] \in {"a7", "a8", "a9", "a10"})
      => ~(\E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"})

Gate1AtMostPhaseSize == gate_1 =< Cardinality(ProcsInB1)

Gate1ClosedInEarlyPhase == (\E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"})
      => gate_1 = 0

AtA4 == \A p \in ProcSet: pc[p] = "a4" => (
          /\ rdv = N
          /\ \A q \in ProcSet : (p # q) => pc[q] = "a6"
     )

Gate2AtMostPhaseSize == gate_2 =< Cardinality(ProcsInB2)

Gate2ClosedInLatePhase == (\E p \in ProcSet: pc[p] \in{"a7", "a8", "a9", "a10"})
      => gate_2 = 0

AtA10 == \A p \in ProcSet: pc[p] = "a10" => (
          /\ rdv = 0
          /\ \A q \in ProcSet : (p # q) => pc[q] = "a12"
     )

====
