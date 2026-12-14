----------------------------- MODULE SpanningTypes -----------------------------
EXTENDS spanning_proofDefs

TypeOK ==
  /\ prnt \in [Proc -> Proc \cup {NoPrnt}]
  /\ rpt \in [Proc -> BOOLEAN]
  /\ msg \subseteq Proc \times Proc

Adopt(i, j) == i # root /\ prnt[i] = NoPrnt /\ <<j, i>> \in msg
=============================================================================
