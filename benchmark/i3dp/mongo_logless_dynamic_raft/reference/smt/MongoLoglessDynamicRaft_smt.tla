---------------------- MODULE MongoLoglessDynamicRaft_smt ----------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md), for
 * the TLAPS side of the SMT comparison in ../../smt.toml. The source has no
 * ASSUME; this module names the facts that the Veil model's sorts give for
 * free. It adds nothing about reachable states.
 *)
EXTENDS MongoLoglessDynamicRaft, FiniteSets, Integers

\* Sorts of the Veil constants: a finite set of servers (`node`, whose
\* subsets are the finite sets `nodeSet`), the two distinct states of the
\* enum `serverState`, and an integer InitTerm.
ASSUME ConstantSorts ==
  /\ IsFiniteSet(Server)
  /\ Secondary # Primary
  /\ InitTerm \in Int

\* Sorts of the Veil state.
StateSorts ==
  /\ currentTerm \in [Server -> Int]
  /\ state \in [Server -> {Secondary, Primary}]
  /\ configVersion \in [Server -> Int]
  /\ configTerm \in [Server -> Int]
  /\ config \in [Server -> SUBSET Server]
================================================================================
