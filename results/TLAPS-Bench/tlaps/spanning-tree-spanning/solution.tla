---- MODULE spanning_proof ----
EXTENDS spanning_proofDefs

\* BEGIN AGENT HELPERS
SpnPrntTyped == prnt \in [Proc -> Proc \cup {NoPrnt}]

SpnIndInv == SpnPrntTyped /\ SntMsg

LEMMA SpnIndInvInit == Init => SpnIndInv
BY NoPrntFact, SMTT("r10") DEF Init, SpnIndInv, SpnPrntTyped, SntMsg

LEMMA SpnIndInvStep == SpnIndInv /\ [Next]_vars => SpnIndInv'
<1> SUFFICES ASSUME SpnIndInv, [Next]_vars PROVE SpnIndInv'
  BY SMTT("r10")
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r10") DEF SpnIndInv, SpnPrntTyped, SntMsg, vars
<1>2. CASE Next
  <2>1. PICK i \in Proc, j \in Proc :
          IF i # root /\ prnt[i] = NoPrnt /\ <<j, i>> \in msg
          THEN Update(i, j)
          ELSE \/ Send(i) \/ Parent(i) \/ UNCHANGED <<prnt, msg, rpt>>
    BY <1>2, SMTT("r10") DEF Next
  <2>2. CASE i # root /\ prnt[i] = NoPrnt /\ <<j, i>> \in msg
    <3>1. Update(i, j)
      BY <2>1, <2>2, SMTT("r10")
    <3>. QED
      BY <3>1, NoPrntFact, SMTT("r10") DEF Update, SpnIndInv, SpnPrntTyped, SntMsg
  <2>3. CASE ~(i # root /\ prnt[i] = NoPrnt /\ <<j, i>> \in msg)
    <3>1. \/ Send(i) \/ Parent(i) \/ UNCHANGED <<prnt, msg, rpt>>
      BY <2>1, <2>3, SMTT("r10")
    <3>2. CASE Send(i)
      BY <3>2, SMTT("r10") DEF Send, CanSend, SpnIndInv, SpnPrntTyped, SntMsg
    <3>3. CASE Parent(i)
      BY <3>3, SMTT("r10") DEF Parent, SpnIndInv, SpnPrntTyped, SntMsg
    <3>4. CASE UNCHANGED <<prnt, msg, rpt>>
      BY <3>4, SMTT("r10") DEF SpnIndInv, SpnPrntTyped, SntMsg
    <3>. QED
      BY <3>1, <3>2, <3>3, <3>4, SMTT("r10")
  <2>. QED
    BY <2>2, <2>3, SMTT("r10")
<1>. QED
  BY <1>1, <1>2, SMTT("r10")
\* END AGENT HELPERS

THEOREM SntMsgInv == Spec => []SntMsg
\* BEGIN AGENT PROOF tlaplus_examples_spanning/spanning_proof_SntMsgInv.tla
<1>1. Init => SpnIndInv
  BY SpnIndInvInit, SMTT("r10")
<1>2. SpnIndInv /\ [Next]_vars => SpnIndInv'
  BY SpnIndInvStep, SMTT("r10")
<1>3. SpnIndInv => SntMsg
  BY SMTT("r10") DEF SpnIndInv
<1>4. Init /\ [][Next]_vars => []SntMsg
  BY <1>1, <1>2, <1>3, PTL
<1>. QED
  BY <1>4, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_spanning/spanning_proof_SntMsgInv.tla
====
