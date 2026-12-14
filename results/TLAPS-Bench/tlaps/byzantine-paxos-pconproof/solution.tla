---- MODULE PConProof ----
EXTENDS PConProofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM NextDef == (Next <=> TLANext)
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/PConProof_NextDef.tla
<1>1. ASSUME NEW self \in Acceptor
      PROVE  acceptor(self) <=>
               \E b \in Ballot : \/ Phase1b(self, b)
                                 \/ Phase2b(self, b)
  BY Zenon DEF acceptor, Phase1b, Phase2b
<1>2. ASSUME NEW self \in Ballot
      PROVE  leader(self) <=>
               \/ Phase1a(self)
               \/ \E S \in SUBSET Value : Phase1c(self, S)
               \/ \E v \in Value : Phase2a(self, v)
  BY Zenon DEF leader, Phase1a, Phase1c, Phase2a
<1>3. QED
  BY <1>1, <1>2, Zenon DEF Next, TLANext
\* END AGENT PROOF tlaplus_examples_byzpaxos/PConProof_NextDef.tla
====
