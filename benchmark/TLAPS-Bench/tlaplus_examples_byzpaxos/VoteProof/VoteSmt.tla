---- MODULE VoteSmt ----
EXTENDS VoteProofDefs
PortStateTypes ==
  /\ votes \in [Acceptor -> SUBSET (Ballot \X Value)]
  /\ maxBal \in [Acceptor -> Int]
====
