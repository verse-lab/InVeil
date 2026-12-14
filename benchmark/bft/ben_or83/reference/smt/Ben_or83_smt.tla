--------------------------- MODULE Ben_or83_smt ---------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's ASSUMEs, the port's added F <= T, and the facts that
 * the Veil model's sorts give for free, for the TLAPS side of the SMT
 * comparison in ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS Ben_or83, FiniteSets, Integers

\* The source's ASSUMEs, named.
ASSUME SourceNTF == N > 5 * T /\ Cardinality(CORRECT) = N - F /\ Cardinality(FAULTY) = F
ASSUME SourceRounds == 1 \in ROUNDS
ASSUME SourceNoDecision == NO_DECISION \notin VALUES

\* Not in the source: the Veil model's assumption [F_le_T].
ASSUME FLeT == F <= T

\* Sorts of the Veil constants: N, T, F : Int, finite replica sets and a
\* finite set of Int rounds.
ASSUME ConstantSorts ==
  /\ N \in Int /\ T \in Int /\ F \in Int
  /\ IsFiniteSet(CORRECT) /\ IsFiniteSet(FAULTY)
  /\ ROUNDS \subseteq Int /\ IsFiniteSet(ROUNDS)

\* Sorts of the Veil state: value, decision, round : replica -> Int,
\* step : replica -> STEP, and the messages of msgs1[r] and msgs2[r] stored
\* by their payload, with the record's round field equal to r.
StateSorts ==
  /\ value \in [CORRECT -> Int]
  /\ decision \in [CORRECT -> Int]
  /\ round \in [CORRECT -> Int]
  /\ step \in [CORRECT -> {S1, S2, S3}]
  /\ msgs1 = [r \in ROUNDS |-> msgs1[r]]
  /\ \A r \in ROUNDS: \A m \in msgs1[r]: m = M1(m.src, r, m.v) /\ m.v \in Int
  /\ msgs2 = [r \in ROUNDS |-> msgs2[r]]
  /\ \A r \in ROUNDS: \A m \in msgs2[r]:
        \/ m = D2(AsD2(m).src, r, AsD2(m).v) /\ AsD2(m).v \in Int
        \/ m = Q2(AsQ2(m).src, r)
===========================================================================
