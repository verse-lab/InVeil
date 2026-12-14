---- MODULE ivy_examples_alternating_bit_protocol ----
EXTENDS ivy_examples_alternating_bit_protocolDefs

\* BEGIN AGENT HELPERS
ABPMsgs == [value : Value, bit : BOOLEAN]

ABPTypeOK ==
  /\ sender_array \in [Nat -> Value]
  /\ receiver_array \in [Nat -> Value]
  /\ sender_i \in Nat
  /\ sender_gen_i \in Nat
  /\ receiver_i \in Nat
  /\ sender_bit \in BOOLEAN
  /\ receiver_bit \in BOOLEAN
  /\ data_chan \in Seq(ABPMsgs)
  /\ ack_chan \in Seq(BOOLEAN)

ABPSenderArr == \A j \in Nat : sender_array[j] # Bot <=> j < sender_gen_i
ABPRecvArr == \A j \in Nat : receiver_array[j] # Bot <=> j < receiver_i
ABPDataNonBot == \A k \in 1..Len(data_chan) : data_chan[k].value # Bot
ABPDataCur ==
  \A k \in 1..Len(data_chan) :
    data_chan[k].bit = sender_bit => data_chan[k].value = sender_array[sender_i]
ABPDataOrd ==
  \A k1, k2 \in 1..Len(data_chan) :
    (k1 <= k2 /\ data_chan[k1].bit = sender_bit) => data_chan[k2].bit = sender_bit
ABPDataAllCur == \A k \in 1..Len(data_chan) : data_chan[k].bit = sender_bit
ABPAckNoCur == \A k \in 1..Len(ack_chan) : ack_chan[k] # sender_bit
ABPAckOrd ==
  \A k1, k2 \in 1..Len(ack_chan) :
    (k1 <= k2 /\ ack_chan[k1] = sender_bit) => ack_chan[k2] = sender_bit

ABPPhaseA ==
  sender_bit = receiver_bit =>
    /\ receiver_i = sender_i
    /\ ABPDataOrd
    /\ ABPAckNoCur
ABPPhaseB ==
  sender_bit # receiver_bit =>
    /\ receiver_i = sender_i + 1
    /\ ABPDataAllCur
    /\ ABPAckOrd

ABPInv ==
  /\ ABPTypeOK
  /\ ABPSenderArr
  /\ ABPRecvArr
  /\ ReceiverValuesFromSender
  /\ ABPDataNonBot
  /\ ABPDataCur
  /\ ABPPhaseA
  /\ ABPPhaseB

LEMMA ABPTailFacts ==
  ASSUME NEW S, NEW s \in Seq(S), s # <<>>
  PROVE  /\ Tail(s) \in Seq(S)
         /\ Len(s) \in Nat \ {0}
         /\ Len(Tail(s)) = Len(s) - 1
         /\ \A k \in 1..Len(Tail(s)) : Tail(s)[k] = s[k+1]
         /\ Head(s) = s[1]
  BY SMTT("r10")

LEMMA ABPAppendFacts ==
  ASSUME NEW S, NEW s \in Seq(S), NEW e \in S
  PROVE  /\ Append(s, e) \in Seq(S)
         /\ Len(Append(s, e)) = Len(s) + 1
         /\ \A k \in 1..Len(s) : Append(s, e)[k] = s[k]
         /\ Append(s, e)[Len(s)+1] = e
  BY SMTT("r10")

LEMMA ABPRemoveAtFacts ==
  ASSUME NEW S, NEW s \in Seq(S), NEW j \in 1..Len(s)
  PROVE  /\ RemoveAt(s, j) \in Seq(S)
         /\ Len(RemoveAt(s, j)) = Len(s) - 1
         /\ \A k \in 1..Len(RemoveAt(s, j)) :
              RemoveAt(s, j)[k] = IF k < j THEN s[k] ELSE s[k+1]
  BY SMTT("r10") DEF RemoveAt

LEMMA ABPOrdTailM ==
  ASSUME NEW s \in Seq(ABPMsgs), s # <<>>, NEW b,
         \A k1, k2 \in 1..Len(s) : (k1 <= k2 /\ s[k1].bit = b) => s[k2].bit = b
  PROVE  \A k1, k2 \in 1..Len(Tail(s)) :
           (k1 <= k2 /\ Tail(s)[k1].bit = b) => Tail(s)[k2].bit = b
<1> SUFFICES ASSUME NEW k1 \in 1..Len(Tail(s)), NEW k2 \in 1..Len(Tail(s)),
                    k1 <= k2, Tail(s)[k1].bit = b
             PROVE  Tail(s)[k2].bit = b
  BY Zenon
<1>0. /\ Len(s) \in Nat \ {0}
      /\ Len(Tail(s)) = Len(s) - 1
      /\ \A k \in 1..Len(Tail(s)) : Tail(s)[k] = s[k+1]
  BY ABPTailFacts, Zenon
<1>1. /\ Tail(s)[k1] = s[k1+1]
      /\ Tail(s)[k2] = s[k2+1]
      /\ k1+1 \in 1..Len(s)
      /\ k2+1 \in 1..Len(s)
  BY <1>0, SMTT("r10")
<1>2. s[k1+1].bit = b BY <1>1, Zenon
<1>3. k1+1 <= k2+1 BY SMTT("r10")
<1> QED BY <1>1, <1>2, <1>3, Zenon

LEMMA ABPOrdTailB ==
  ASSUME NEW s \in Seq(BOOLEAN), s # <<>>, NEW b,
         \A k1, k2 \in 1..Len(s) : (k1 <= k2 /\ s[k1] = b) => s[k2] = b
  PROVE  \A k1, k2 \in 1..Len(Tail(s)) :
           (k1 <= k2 /\ Tail(s)[k1] = b) => Tail(s)[k2] = b
<1> SUFFICES ASSUME NEW k1 \in 1..Len(Tail(s)), NEW k2 \in 1..Len(Tail(s)),
                    k1 <= k2, Tail(s)[k1] = b
             PROVE  Tail(s)[k2] = b
  BY Zenon
<1>0. /\ Len(s) \in Nat \ {0}
      /\ Len(Tail(s)) = Len(s) - 1
      /\ \A k \in 1..Len(Tail(s)) : Tail(s)[k] = s[k+1]
  BY ABPTailFacts, Zenon
<1>1. /\ Tail(s)[k1] = s[k1+1]
      /\ Tail(s)[k2] = s[k2+1]
      /\ k1+1 \in 1..Len(s)
      /\ k2+1 \in 1..Len(s)
  BY <1>0, SMTT("r10")
<1>2. s[k1+1] = b BY <1>1, Zenon
<1>3. k1+1 <= k2+1 BY SMTT("r10")
<1> QED BY <1>1, <1>2, <1>3, Zenon

LEMMA ABPOrdRemM ==
  ASSUME NEW s \in Seq(ABPMsgs), NEW j \in 1..Len(s), NEW b,
         \A k1, k2 \in 1..Len(s) : (k1 <= k2 /\ s[k1].bit = b) => s[k2].bit = b
  PROVE  \A k1, k2 \in 1..Len(RemoveAt(s, j)) :
           (k1 <= k2 /\ RemoveAt(s, j)[k1].bit = b) => RemoveAt(s, j)[k2].bit = b
<1> SUFFICES ASSUME NEW k1 \in 1..Len(RemoveAt(s, j)), NEW k2 \in 1..Len(RemoveAt(s, j)),
                    k1 <= k2, RemoveAt(s, j)[k1].bit = b
             PROVE  RemoveAt(s, j)[k2].bit = b
  BY Zenon
<1> DEFINE f(k) == IF k < j THEN k ELSE k+1
<1>1. /\ Len(RemoveAt(s, j)) = Len(s) - 1
      /\ RemoveAt(s, j)[k1] = s[f(k1)]
      /\ RemoveAt(s, j)[k2] = s[f(k2)]
      /\ f(k1) \in 1..Len(s)
      /\ f(k2) \in 1..Len(s)
      /\ f(k1) <= f(k2)
  BY SMTT("r10") DEF RemoveAt
<1> QED BY <1>1, SMTT("r10")

LEMMA ABPOrdRemB ==
  ASSUME NEW s \in Seq(BOOLEAN), NEW j \in 1..Len(s), NEW b,
         \A k1, k2 \in 1..Len(s) : (k1 <= k2 /\ s[k1] = b) => s[k2] = b
  PROVE  \A k1, k2 \in 1..Len(RemoveAt(s, j)) :
           (k1 <= k2 /\ RemoveAt(s, j)[k1] = b) => RemoveAt(s, j)[k2] = b
<1> SUFFICES ASSUME NEW k1 \in 1..Len(RemoveAt(s, j)), NEW k2 \in 1..Len(RemoveAt(s, j)),
                    k1 <= k2, RemoveAt(s, j)[k1] = b
             PROVE  RemoveAt(s, j)[k2] = b
  BY Zenon
<1> DEFINE f(k) == IF k < j THEN k ELSE k+1
<1>1. /\ Len(RemoveAt(s, j)) = Len(s) - 1
      /\ RemoveAt(s, j)[k1] = s[f(k1)]
      /\ RemoveAt(s, j)[k2] = s[f(k2)]
      /\ f(k1) \in 1..Len(s)
      /\ f(k2) \in 1..Len(s)
      /\ f(k1) <= f(k2)
  BY SMTT("r10") DEF RemoveAt
<1> QED BY <1>1, SMTT("r10")
LEMMA ABPInitInv == Init => ABPInv
<1> SUFFICES ASSUME Init PROVE ABPInv BY Zenon
<1>1. ABPTypeOK BY ValueAssumption, SMTT("r10") DEF Init, ABPTypeOK
<1>2. ABPSenderArr /\ ABPRecvArr /\ ReceiverValuesFromSender
  BY SMTT("r10") DEF Init, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
<1>3. ABPDataNonBot /\ ABPDataCur /\ ABPPhaseA /\ ABPPhaseB
  BY SMTT("r10") DEF Init, ABPDataNonBot, ABPDataCur, ABPPhaseA, ABPPhaseB,
     ABPDataOrd, ABPAckNoCur, ABPDataAllCur, ABPAckOrd
<1> QED BY <1>1, <1>2, <1>3, Zenon DEF ABPInv

LEMMA ABPInvStep == ABPInv /\ [Next]_vars => ABPInv'
<1> SUFFICES ASSUME ABPInv, [Next]_vars PROVE ABPInv' BY Zenon
<1>0. /\ sender_array \in [Nat -> Value]
      /\ receiver_array \in [Nat -> Value]
      /\ sender_i \in Nat
      /\ sender_gen_i \in Nat
      /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN
      /\ receiver_bit \in BOOLEAN
      /\ data_chan \in Seq(ABPMsgs)
      /\ ack_chan \in Seq(BOOLEAN)
  BY Zenon DEF ABPInv, ABPTypeOK
<1>1. CASE \E v \in DataValue : GenerateData(v)
  <2>1. PICK v \in DataValue : GenerateData(v) BY <1>1, Zenon
  <2>2. /\ v \in Value
        /\ v # Bot
        /\ sender_array' = [sender_array EXCEPT ![sender_gen_i] = v]
        /\ sender_gen_i' = sender_gen_i + 1
        /\ UNCHANGED << receiver_array, sender_i, receiver_i,
                        sender_bit, receiver_bit, data_chan, ack_chan >>
    BY <2>1, Zenon DEF GenerateData, DataValue
  <2>3. ABPTypeOK' BY <1>0, <2>2, SMTT("r10") DEF ABPTypeOK
  <2>4. ABPSenderArr' BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPSenderArr
  <2>5. ABPRecvArr' BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPRecvArr
  <2>6. ReceiverValuesFromSender'
    BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPSenderArr, ReceiverValuesFromSender
  <2>7. ABPDataNonBot' BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPDataNonBot
  <2>8. ABPDataCur'
    BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPSenderArr, ABPDataNonBot, ABPDataCur
  <2>9. ABPPhaseA' /\ ABPPhaseB'
    BY <1>0, <2>2, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPPhaseB, ABPDataOrd, ABPAckNoCur,
       ABPDataAllCur, ABPAckOrd
  <2> QED BY <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, Zenon DEF ABPInv
<1>2. CASE SenderSendData
  <2> DEFINE m == [value |-> sender_array[sender_i], bit |-> sender_bit]
  <2>1. /\ sender_array[sender_i] # Bot
        /\ data_chan' = Append(data_chan, m)
        /\ UNCHANGED << sender_array, receiver_array,
                        sender_i, sender_gen_i, receiver_i,
                        sender_bit, receiver_bit, ack_chan >>
    BY <1>2, Zenon DEF SenderSendData
  <2>2. m \in ABPMsgs BY <1>0, Zenon DEF ABPMsgs
  <2>3. /\ data_chan' \in Seq(ABPMsgs)
        /\ Len(data_chan') = Len(data_chan) + 1
        /\ \A k \in 1..Len(data_chan) : data_chan'[k] = data_chan[k]
        /\ data_chan'[Len(data_chan)+1] = m
    BY <1>0, <2>1, <2>2, ABPAppendFacts, SMTT("r10")
  <2>4. ABPTypeOK' BY <1>0, <2>1, <2>3, Zenon DEF ABPTypeOK
  <2>5. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender'
    BY <2>1, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
  <2>6. ABPDataNonBot' BY <1>0, <2>1, <2>3, SMTT("r10") DEF ABPInv, ABPDataNonBot
  <2>7. ABPDataCur' BY <1>0, <2>1, <2>3, SMTT("r10") DEF ABPInv, ABPDataCur
  <2>8. ABPPhaseA'
    BY <1>0, <2>1, <2>3, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPDataOrd, ABPAckNoCur
  <2>9. ABPPhaseB'
    BY <1>0, <2>1, <2>3, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPDataAllCur, ABPAckOrd
  <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, Zenon DEF ABPInv
<1>3. CASE SenderReceiveAck
  <2>1. /\ ack_chan # <<>>
        /\ ack_chan' = Tail(ack_chan)
        /\ IF Head(ack_chan) = sender_bit
             THEN /\ sender_bit' = ~sender_bit
                  /\ sender_i' = sender_i + 1
             ELSE /\ sender_bit' = sender_bit
                  /\ sender_i' = sender_i
        /\ UNCHANGED << sender_array, receiver_array,
                        sender_gen_i, receiver_i, receiver_bit, data_chan >>
    BY <1>3, Zenon DEF SenderReceiveAck
  <2>2. /\ ack_chan' \in Seq(BOOLEAN)
        /\ Len(ack_chan) \in Nat \ {0}
        /\ Len(ack_chan') = Len(ack_chan) - 1
        /\ \A k \in 1..Len(ack_chan') : ack_chan'[k] = ack_chan[k+1]
        /\ Head(ack_chan) = ack_chan[1]
    BY <1>0, <2>1, ABPTailFacts, Zenon
  <2>3. CASE Head(ack_chan) = sender_bit
    <3>1. sender_bit # receiver_bit
      BY <1>0, <2>2, <2>3, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPAckNoCur
    <3>2. /\ sender_bit' = ~sender_bit
          /\ sender_i' = sender_i + 1
      BY <2>1, <2>3, Zenon
    <3>3. \A k \in 1..Len(ack_chan) : ack_chan[k] = sender_bit
      BY <1>0, <2>2, <2>3, <3>1, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPAckOrd
    <3>4. ABPTypeOK' BY <1>0, <2>1, <2>2, <3>2, SMTT("r10") DEF ABPTypeOK
    <3>5. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender'
      BY <2>1, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
    <3>6. ABPDataNonBot' BY <2>1, Zenon DEF ABPInv, ABPDataNonBot
    <3>7. ABPDataCur'
      BY <1>0, <2>1, <3>1, <3>2, SMTT("r10") DEF ABPInv, ABPDataCur, ABPPhaseB, ABPDataAllCur
    <3>8. ABPPhaseA'
      BY <1>0, <2>1, <2>2, <3>1, <3>2, <3>3, SMTT("r10")
      DEF ABPInv, ABPPhaseA, ABPPhaseB, ABPDataOrd, ABPAckNoCur, ABPDataAllCur
    <3>9. ABPPhaseB'
      BY <1>0, <2>1, <3>1, <3>2, SMTT("r10") DEF ABPPhaseB
    <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, Zenon DEF ABPInv
  <2>4. CASE Head(ack_chan) # sender_bit
    <3>1. /\ sender_bit' = sender_bit
          /\ sender_i' = sender_i
      BY <2>1, <2>4, Zenon
    <3>4. ABPTypeOK' BY <1>0, <2>1, <2>2, <3>1, Zenon DEF ABPTypeOK
    <3>5. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender'
      BY <2>1, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
    <3>6. ABPDataNonBot' BY <2>1, Zenon DEF ABPInv, ABPDataNonBot
    <3>7. ABPDataCur' BY <2>1, <3>1, Zenon DEF ABPInv, ABPDataCur
    <3>8. ABPPhaseA'
      BY <1>0, <2>1, <2>2, <3>1, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPDataOrd, ABPAckNoCur
    <3>9. ABPPhaseB'
      <4> SUFFICES ASSUME sender_bit' # receiver_bit'
                   PROVE  receiver_i' = sender_i' + 1 /\ ABPDataAllCur' /\ ABPAckOrd'
        BY Zenon DEF ABPPhaseB
      <4>1. sender_bit # receiver_bit BY <2>1, <3>1, Zenon
      <4>2. receiver_i = sender_i + 1 /\ ABPDataAllCur /\ ABPAckOrd BY <4>1, Zenon DEF ABPInv, ABPPhaseB
      <4>3. \A k1, k2 \in 1..Len(Tail(ack_chan)) :
              (k1 <= k2 /\ Tail(ack_chan)[k1] = sender_bit) => Tail(ack_chan)[k2] = sender_bit
        BY <1>0, <2>1, <4>2, ABPOrdTailB, Zenon DEF ABPAckOrd
      <4> QED BY <2>1, <3>1, <4>2, <4>3, Zenon DEF ABPDataAllCur, ABPAckOrd
    <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, Zenon DEF ABPInv
  <2> QED BY <2>3, <2>4, Zenon
<1>4. CASE ReceiverReceiveData
  <2> DEFINE msg == Head(data_chan)
  <2>1. /\ data_chan # <<>>
        /\ data_chan' = Tail(data_chan)
        /\ IF msg.bit = receiver_bit
              THEN /\ receiver_bit' = ~receiver_bit
                   /\ receiver_array' =
                        [receiver_array EXCEPT ![receiver_i] = msg.value]
                   /\ receiver_i' = receiver_i + 1
              ELSE /\ receiver_bit' = receiver_bit
                   /\ receiver_array' = receiver_array
                   /\ receiver_i' = receiver_i
        /\ UNCHANGED << sender_array, sender_i, sender_gen_i,
                        sender_bit, ack_chan >>
    BY <1>4, Zenon DEF ReceiverReceiveData
  <2>2. /\ data_chan' \in Seq(ABPMsgs)
        /\ Len(data_chan) \in Nat \ {0}
        /\ Len(data_chan') = Len(data_chan) - 1
        /\ \A k \in 1..Len(data_chan') : data_chan'[k] = data_chan[k+1]
        /\ msg = data_chan[1]
    BY <1>0, <2>1, ABPTailFacts, Zenon
  <2>3. msg \in ABPMsgs BY <1>0, <2>2, SMTT("r10")
  <2>4. CASE msg.bit = receiver_bit
    <3>1. sender_bit = receiver_bit
      BY <1>0, <2>2, <2>4, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPDataAllCur
    <3>2. /\ receiver_bit' = ~receiver_bit
          /\ receiver_array' = [receiver_array EXCEPT ![receiver_i] = msg.value]
          /\ receiver_i' = receiver_i + 1
      BY <2>1, <2>4, Zenon
    <3>3. \A k \in 1..Len(data_chan) : data_chan[k].bit = sender_bit
      BY <1>0, <2>2, <2>4, <3>1, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPDataOrd
    <3>4. msg.value = sender_array[sender_i] /\ msg.value # Bot /\ msg.value \in Value
      BY <1>0, <2>2, <2>3, <2>4, <3>1, SMTT("r10") DEF ABPInv, ABPDataCur, ABPDataNonBot, ABPMsgs
    <3>5. receiver_i = sender_i BY <3>1, Zenon DEF ABPInv, ABPPhaseA
    <3>6. ABPTypeOK' BY <1>0, <2>1, <2>2, <3>2, <3>4, SMTT("r10") DEF ABPTypeOK
    <3>7. ABPSenderArr' BY <2>1, Zenon DEF ABPInv, ABPSenderArr
    <3>8. ABPRecvArr' BY <1>0, <2>1, <3>2, <3>4, SMTT("r10") DEF ABPInv, ABPRecvArr
    <3>9. ReceiverValuesFromSender'
      BY <1>0, <2>1, <3>2, <3>4, <3>5, SMTT("r10") DEF ABPInv, ReceiverValuesFromSender
    <3>10. ABPDataNonBot' BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPDataNonBot
    <3>11. ABPDataCur' BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPDataCur
    <3>12. ABPPhaseA' BY <1>0, <2>1, <3>1, <3>2, SMTT("r10") DEF ABPPhaseA
    <3>13. ABPPhaseB'
      BY <1>0, <2>1, <2>2, <3>1, <3>2, <3>3, <3>5, SMTT("r10")
      DEF ABPInv, ABPPhaseA, ABPPhaseB, ABPDataAllCur, ABPAckOrd, ABPAckNoCur
    <3> QED BY <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, <3>13, Zenon DEF ABPInv
  <2>5. CASE msg.bit # receiver_bit
    <3>1. /\ receiver_bit' = receiver_bit
          /\ receiver_array' = receiver_array
          /\ receiver_i' = receiver_i
      BY <2>1, <2>5, Zenon
    <3>6. ABPTypeOK' BY <1>0, <2>1, <2>2, <3>1, Zenon DEF ABPTypeOK
    <3>7. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender'
      BY <2>1, <3>1, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
    <3>10. ABPDataNonBot' BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPDataNonBot
    <3>11. ABPDataCur' BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPDataCur
    <3>12. ABPPhaseA'
      <4> SUFFICES ASSUME sender_bit' = receiver_bit'
                   PROVE  receiver_i' = sender_i' /\ ABPDataOrd' /\ ABPAckNoCur'
        BY Zenon DEF ABPPhaseA
      <4>1. sender_bit = receiver_bit BY <2>1, <3>1, Zenon
      <4>2. receiver_i = sender_i /\ ABPDataOrd /\ ABPAckNoCur BY <4>1, Zenon DEF ABPInv, ABPPhaseA
      <4>3. \A k1, k2 \in 1..Len(Tail(data_chan)) :
              (k1 <= k2 /\ Tail(data_chan)[k1].bit = sender_bit) => Tail(data_chan)[k2].bit = sender_bit
        BY <1>0, <2>1, <4>2, ABPOrdTailM, Zenon DEF ABPDataOrd
      <4> QED BY <2>1, <3>1, <4>2, <4>3, Zenon DEF ABPAckNoCur, ABPDataOrd
    <3>13. ABPPhaseB'
      BY <1>0, <2>1, <2>2, <3>1, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPDataAllCur, ABPAckOrd
    <3> QED BY <3>6, <3>7, <3>10, <3>11, <3>12, <3>13, Zenon DEF ABPInv
  <2> QED BY <2>4, <2>5, Zenon
<1>5. CASE ReceiverSendAck
  <2>1. /\ ack_chan' = Append(ack_chan, ~receiver_bit)
        /\ UNCHANGED << sender_array, receiver_array,
                        sender_i, sender_gen_i, receiver_i,
                        sender_bit, receiver_bit, data_chan >>
    BY <1>5, Zenon DEF ReceiverSendAck
  <2>2. /\ ack_chan' \in Seq(BOOLEAN)
        /\ Len(ack_chan') = Len(ack_chan) + 1
        /\ \A k \in 1..Len(ack_chan) : ack_chan'[k] = ack_chan[k]
        /\ ack_chan'[Len(ack_chan)+1] = ~receiver_bit
    BY <1>0, <2>1, ABPAppendFacts, SMTT("r10")
  <2>3. ABPTypeOK' BY <1>0, <2>1, <2>2, Zenon DEF ABPTypeOK
  <2>4. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender' /\ ABPDataNonBot' /\ ABPDataCur'
    BY <2>1, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender, ABPDataNonBot, ABPDataCur
  <2>5. ABPPhaseA'
    BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPDataOrd, ABPAckNoCur
  <2>6. ABPPhaseB'
    BY <1>0, <2>1, <2>2, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPDataAllCur, ABPAckOrd
  <2> QED BY <2>3, <2>4, <2>5, <2>6, Zenon DEF ABPInv
<1>6. CASE \E j \in 1..Len(data_chan) : DataMsgDrop(j)
  <2>1. PICK j \in 1..Len(data_chan) : DataMsgDrop(j) BY <1>6, Zenon
  <2>2. /\ data_chan' = RemoveAt(data_chan, j)
        /\ UNCHANGED << sender_array, receiver_array,
                        sender_i, sender_gen_i, receiver_i,
                        sender_bit, receiver_bit, ack_chan >>
    BY <2>1, Zenon DEF DataMsgDrop
  <2>3. /\ data_chan' \in Seq(ABPMsgs)
        /\ Len(data_chan') = Len(data_chan) - 1
        /\ \A k \in 1..Len(data_chan') :
             data_chan'[k] = IF k < j THEN data_chan[k] ELSE data_chan[k+1]
    BY <1>0, <2>2, ABPRemoveAtFacts, Zenon
  <2>4. ABPTypeOK' BY <1>0, <2>2, <2>3, Zenon DEF ABPTypeOK
  <2>5. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender'
    BY <2>2, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender
  <2>6. ABPDataNonBot' BY <1>0, <2>2, <2>3, SMTT("r10") DEF ABPInv, ABPDataNonBot
  <2>7. ABPDataCur' BY <1>0, <2>2, <2>3, SMTT("r10") DEF ABPInv, ABPDataCur
  <2>8. ABPPhaseA'
    <3> SUFFICES ASSUME sender_bit' = receiver_bit'
                 PROVE  receiver_i' = sender_i' /\ ABPDataOrd' /\ ABPAckNoCur'
      BY Zenon DEF ABPPhaseA
    <3>1. sender_bit = receiver_bit BY <2>2, Zenon
    <3>2. receiver_i = sender_i /\ ABPDataOrd /\ ABPAckNoCur BY <3>1, Zenon DEF ABPInv, ABPPhaseA
    <3>3. \A k1, k2 \in 1..Len(RemoveAt(data_chan, j)) :
            (k1 <= k2 /\ RemoveAt(data_chan, j)[k1].bit = sender_bit) => RemoveAt(data_chan, j)[k2].bit = sender_bit
      BY <1>0, <3>2, ABPOrdRemM, Zenon DEF ABPDataOrd
    <3> QED BY <2>2, <3>2, <3>3, Zenon DEF ABPAckNoCur, ABPDataOrd
  <2>9. ABPPhaseB'
    BY <1>0, <2>2, <2>3, SMTT("r10") DEF ABPInv, ABPPhaseB, ABPDataAllCur, ABPAckOrd
  <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, Zenon DEF ABPInv
<1>7. CASE \E j \in 1..Len(ack_chan) : AckMsgDrop(j)
  <2>1. PICK j \in 1..Len(ack_chan) : AckMsgDrop(j) BY <1>7, Zenon
  <2>2. /\ ack_chan' = RemoveAt(ack_chan, j)
        /\ UNCHANGED << sender_array, receiver_array,
                        sender_i, sender_gen_i, receiver_i,
                        sender_bit, receiver_bit, data_chan >>
    BY <2>1, Zenon DEF AckMsgDrop
  <2>3. /\ ack_chan' \in Seq(BOOLEAN)
        /\ Len(ack_chan') = Len(ack_chan) - 1
        /\ \A k \in 1..Len(ack_chan') :
             ack_chan'[k] = IF k < j THEN ack_chan[k] ELSE ack_chan[k+1]
    BY <1>0, <2>2, ABPRemoveAtFacts, Zenon
  <2>4. ABPTypeOK' BY <1>0, <2>2, <2>3, Zenon DEF ABPTypeOK
  <2>5. ABPSenderArr' /\ ABPRecvArr' /\ ReceiverValuesFromSender' /\ ABPDataNonBot' /\ ABPDataCur'
    BY <2>2, Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender, ABPDataNonBot, ABPDataCur
  <2>8. ABPPhaseA'
    BY <1>0, <2>2, <2>3, SMTT("r10") DEF ABPInv, ABPPhaseA, ABPDataOrd, ABPAckNoCur
  <2>9. ABPPhaseB'
    <3> SUFFICES ASSUME sender_bit' # receiver_bit'
                 PROVE  receiver_i' = sender_i' + 1 /\ ABPDataAllCur' /\ ABPAckOrd'
      BY Zenon DEF ABPPhaseB
    <3>1. sender_bit # receiver_bit BY <2>2, Zenon
    <3>2. receiver_i = sender_i + 1 /\ ABPDataAllCur /\ ABPAckOrd BY <3>1, Zenon DEF ABPInv, ABPPhaseB
    <3>3. \A k1, k2 \in 1..Len(RemoveAt(ack_chan, j)) :
            (k1 <= k2 /\ RemoveAt(ack_chan, j)[k1] = sender_bit) => RemoveAt(ack_chan, j)[k2] = sender_bit
      BY <1>0, <3>2, ABPOrdRemB, Zenon DEF ABPAckOrd
    <3> QED BY <2>2, <3>2, <3>3, Zenon DEF ABPDataAllCur, ABPAckOrd
  <2> QED BY <2>4, <2>5, <2>8, <2>9, Zenon DEF ABPInv
<1>8. CASE UNCHANGED vars
  <2>1. UNCHANGED << sender_array, receiver_array,
                     sender_i, sender_gen_i, receiver_i,
                     sender_bit, receiver_bit, data_chan, ack_chan >>
    BY <1>8, Zenon DEF vars
  <2> QED BY <2>1, Zenon DEF ABPInv, ABPTypeOK, ABPSenderArr, ABPRecvArr, ReceiverValuesFromSender,
       ABPDataNonBot, ABPDataCur, ABPPhaseA, ABPPhaseB, ABPDataOrd, ABPAckNoCur,
       ABPDataAllCur, ABPAckOrd
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, Zenon DEF Next

THEOREM ABPSafetyInv == SafetySpec => []ABPInv
BY ABPInitInv, ABPInvStep, PTL DEF SafetySpec

LEMMA ABPEnRRD == ABPInv /\ data_chan # <<>> => ENABLED <<ReceiverReceiveData>>_vars
<1> SUFFICES ASSUME ABPInv, data_chan # <<>> PROVE ENABLED <<ReceiverReceiveData>>_vars
  BY Zenon
<1>1. data_chan \in Seq(ABPMsgs) BY Zenon DEF ABPInv, ABPTypeOK
<1>2. Len(Tail(data_chan)) = Len(data_chan) - 1 /\ Len(data_chan) \in Nat \ {0}
  BY <1>1, ABPTailFacts, Zenon
<1>3. Tail(data_chan) # data_chan BY <1>2, SMTT("r10")
<1> QED BY <1>3, ExpandENABLED DEF ReceiverReceiveData, vars

LEMMA ABPEnSRA == ABPInv /\ ack_chan # <<>> => ENABLED <<SenderReceiveAck>>_vars
<1> SUFFICES ASSUME ABPInv, ack_chan # <<>> PROVE ENABLED <<SenderReceiveAck>>_vars
  BY Zenon
<1>1. ack_chan \in Seq(BOOLEAN) BY Zenon DEF ABPInv, ABPTypeOK
<1>2. Len(Tail(ack_chan)) = Len(ack_chan) - 1 /\ Len(ack_chan) \in Nat \ {0}
  BY <1>1, ABPTailFacts, Zenon
<1>3. Tail(ack_chan) # ack_chan BY <1>2, SMTT("r10")
<1> QED BY <1>3, ExpandENABLED DEF SenderReceiveAck, vars

LEMMA ABPEnSSD == ABPInv /\ sender_array[sender_i] # Bot => ENABLED <<SenderSendData>>_vars
<1> SUFFICES ASSUME ABPInv, sender_array[sender_i] # Bot PROVE ENABLED <<SenderSendData>>_vars
  BY Zenon
<1>1. data_chan \in Seq(ABPMsgs) BY Zenon DEF ABPInv, ABPTypeOK
<1> DEFINE m == [value |-> sender_array[sender_i], bit |-> sender_bit]
<1>2. Len(Append(data_chan, m)) = Len(data_chan) + 1 BY <1>1, SMTT("r10")
<1>3. Append(data_chan, m) # data_chan BY <1>1, <1>2, SMTT("r10")
<1> QED BY <1>3, ExpandENABLED DEF SenderSendData, vars

LEMMA ABPEnRSA == ABPInv => ENABLED <<ReceiverSendAck>>_vars
<1> SUFFICES ASSUME ABPInv PROVE ENABLED <<ReceiverSendAck>>_vars
  BY Zenon
<1>1. ack_chan \in Seq(BOOLEAN) BY Zenon DEF ABPInv, ABPTypeOK
<1>2. Len(Append(ack_chan, ~receiver_bit)) = Len(ack_chan) + 1 BY <1>1, SMTT("r10")
<1>3. Append(ack_chan, ~receiver_bit) # ack_chan BY <1>1, <1>2, SMTT("r10")
<1> QED BY <1>3, ExpandENABLED DEF ReceiverSendAck, vars
ABPSum == sender_i + receiver_i
ABPDataStaleLE(n) == \A k \in 1..Len(data_chan) : n < k => data_chan[k].bit = sender_bit
ABPAckStaleLE(n) == \A k \in 1..Len(ack_chan) : n < k => ack_chan[k] = sender_bit

LEMMA ABPStepMono ==
  ASSUME ABPInv, [Next]_vars
  PROVE  /\ sender_gen_i <= sender_gen_i'
         /\ receiver_i <= receiver_i'
         /\ \/ ABPSum' = ABPSum + 1
            \/ /\ ABPSum' = ABPSum
               /\ sender_bit' = sender_bit
               /\ receiver_bit' = receiver_bit
               /\ receiver_i' = receiver_i
               /\ sender_i' = sender_i
<1>0. sender_i \in Nat /\ sender_gen_i \in Nat /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
  BY Zenon DEF ABPInv, ABPTypeOK
<1>1. CASE \E v \in DataValue : GenerateData(v)
  BY <1>0, <1>1, SMTT("r10") DEF GenerateData, ABPSum
<1>2. CASE SenderSendData
  BY <1>0, <1>2, SMTT("r10") DEF SenderSendData, ABPSum
<1>3. CASE SenderReceiveAck
  BY <1>0, <1>3, SMTT("r10") DEF SenderReceiveAck, ABPSum
<1>4. CASE ReceiverReceiveData
  BY <1>0, <1>4, SMTT("r10") DEF ReceiverReceiveData, ABPSum
<1>5. CASE ReceiverSendAck
  BY <1>0, <1>5, SMTT("r10") DEF ReceiverSendAck, ABPSum
<1>6. CASE \E j \in 1..Len(data_chan) : DataMsgDrop(j)
  BY <1>0, <1>6, SMTT("r10") DEF DataMsgDrop, ABPSum
<1>7. CASE \E j \in 1..Len(ack_chan) : AckMsgDrop(j)
  BY <1>0, <1>7, SMTT("r10") DEF AckMsgDrop, ABPSum
<1>8. CASE UNCHANGED vars
  BY <1>0, <1>8, SMTT("r10") DEF vars, ABPSum
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, Zenon DEF Next

LEMMA ABPStepStaleA ==
  ASSUME NEW n \in Nat, ABPInv, [Next]_vars, sender_bit = receiver_bit,
         ABPSum' = ABPSum, ABPDataStaleLE(n)
  PROVE  ABPDataStaleLE(n)'
<1>0. /\ sender_array \in [Nat -> Value]
      /\ sender_i \in Nat /\ sender_gen_i \in Nat /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
      /\ data_chan \in Seq(ABPMsgs) /\ ack_chan \in Seq(BOOLEAN)
  BY Zenon DEF ABPInv, ABPTypeOK
<1>a. sender_bit' = sender_bit /\ receiver_bit' = receiver_bit
  BY <1>0, ABPStepMono, SMTT("r10") DEF ABPSum
<1>1. CASE \E v \in DataValue : GenerateData(v)
  BY <1>1, <1>a, Zenon DEF GenerateData, ABPDataStaleLE
<1>2. CASE SenderSendData
  <2> DEFINE m == [value |-> sender_array[sender_i], bit |-> sender_bit]
  <2>1. data_chan' = Append(data_chan, m) BY <1>2, Zenon DEF SenderSendData
  <2>2. m \in ABPMsgs BY <1>0, Zenon DEF ABPMsgs
  <2>3. /\ Len(data_chan') = Len(data_chan) + 1
        /\ \A k \in 1..Len(data_chan) : data_chan'[k] = data_chan[k]
        /\ data_chan'[Len(data_chan)+1] = m
    BY <1>0, <2>1, <2>2, ABPAppendFacts, SMTT("r10")
  <2> QED BY <1>0, <1>a, <2>3, SMTT("r10") DEF ABPDataStaleLE
<1>3. CASE SenderReceiveAck
  BY <1>3, <1>a, Zenon DEF SenderReceiveAck, ABPDataStaleLE
<1>4. CASE ReceiverReceiveData
  <2>1. data_chan # <<>> /\ data_chan' = Tail(data_chan) BY <1>4, Zenon DEF ReceiverReceiveData
  <2>2. /\ Len(data_chan) \in Nat \ {0}
        /\ Len(data_chan') = Len(data_chan) - 1
        /\ \A k \in 1..Len(data_chan') : data_chan'[k] = data_chan[k+1]
    BY <1>0, <2>1, ABPTailFacts, Zenon
  <2> QED BY <1>0, <1>a, <2>2, SMTT("r10") DEF ABPDataStaleLE
<1>5. CASE ReceiverSendAck
  BY <1>5, <1>a, Zenon DEF ReceiverSendAck, ABPDataStaleLE
<1>6. CASE \E j \in 1..Len(data_chan) : DataMsgDrop(j)
  <2>1. PICK j \in 1..Len(data_chan) : DataMsgDrop(j) BY <1>6, Zenon
  <2>2. data_chan' = RemoveAt(data_chan, j) BY <2>1, Zenon DEF DataMsgDrop
  <2>3. /\ Len(data_chan') = Len(data_chan) - 1
        /\ \A k \in 1..Len(data_chan') :
             data_chan'[k] = IF k < j THEN data_chan[k] ELSE data_chan[k+1]
    BY <1>0, <2>2, ABPRemoveAtFacts, Zenon
  <2> QED BY <1>0, <1>a, <2>3, SMTT("r10") DEF ABPDataStaleLE
<1>7. CASE \E j \in 1..Len(ack_chan) : AckMsgDrop(j)
  BY <1>7, <1>a, Zenon DEF AckMsgDrop, ABPDataStaleLE
<1>8. CASE UNCHANGED vars
  BY <1>8, <1>a, Zenon DEF vars, ABPDataStaleLE
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, Zenon DEF Next

LEMMA ABPStepStaleB ==
  ASSUME NEW n \in Nat, ABPInv, [Next]_vars, sender_bit # receiver_bit,
         ABPSum' = ABPSum, ABPAckStaleLE(n)
  PROVE  ABPAckStaleLE(n)'
<1>0. /\ sender_i \in Nat /\ sender_gen_i \in Nat /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
      /\ data_chan \in Seq(ABPMsgs) /\ ack_chan \in Seq(BOOLEAN)
  BY Zenon DEF ABPInv, ABPTypeOK
<1>a. sender_bit' = sender_bit /\ receiver_bit' = receiver_bit
  BY <1>0, ABPStepMono, SMTT("r10") DEF ABPSum
<1>1. CASE \E v \in DataValue : GenerateData(v)
  BY <1>1, <1>a, Zenon DEF GenerateData, ABPAckStaleLE
<1>2. CASE SenderSendData
  BY <1>2, <1>a, Zenon DEF SenderSendData, ABPAckStaleLE
<1>3. CASE SenderReceiveAck
  <2>1. ack_chan # <<>> /\ ack_chan' = Tail(ack_chan) BY <1>3, Zenon DEF SenderReceiveAck
  <2>2. /\ Len(ack_chan) \in Nat \ {0}
        /\ Len(ack_chan') = Len(ack_chan) - 1
        /\ \A k \in 1..Len(ack_chan') : ack_chan'[k] = ack_chan[k+1]
    BY <1>0, <2>1, ABPTailFacts, Zenon
  <2> QED BY <1>0, <1>a, <2>2, SMTT("r10") DEF ABPAckStaleLE
<1>4. CASE ReceiverReceiveData
  BY <1>4, <1>a, Zenon DEF ReceiverReceiveData, ABPAckStaleLE
<1>5. CASE ReceiverSendAck
  <2>1. ack_chan' = Append(ack_chan, ~receiver_bit) BY <1>5, Zenon DEF ReceiverSendAck
  <2>2. /\ Len(ack_chan') = Len(ack_chan) + 1
        /\ \A k \in 1..Len(ack_chan) : ack_chan'[k] = ack_chan[k]
        /\ ack_chan'[Len(ack_chan)+1] = ~receiver_bit
    BY <1>0, <2>1, ABPAppendFacts, SMTT("r10")
  <2> QED BY <1>0, <1>a, <2>2, SMTT("r10") DEF ABPAckStaleLE
<1>6. CASE \E j \in 1..Len(data_chan) : DataMsgDrop(j)
  BY <1>6, <1>a, Zenon DEF DataMsgDrop, ABPAckStaleLE
<1>7. CASE \E j \in 1..Len(ack_chan) : AckMsgDrop(j)
  <2>1. PICK j \in 1..Len(ack_chan) : AckMsgDrop(j) BY <1>7, Zenon
  <2>2. ack_chan' = RemoveAt(ack_chan, j) BY <2>1, Zenon DEF AckMsgDrop
  <2>3. /\ Len(ack_chan') = Len(ack_chan) - 1
        /\ \A k \in 1..Len(ack_chan') :
             ack_chan'[k] = IF k < j THEN ack_chan[k] ELSE ack_chan[k+1]
    BY <1>0, <2>2, ABPRemoveAtFacts, Zenon
  <2> QED BY <1>0, <1>a, <2>3, SMTT("r10") DEF ABPAckStaleLE
<1>8. CASE UNCHANGED vars
  BY <1>8, <1>a, Zenon DEF vars, ABPAckStaleLE
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, Zenon DEF Next

LEMMA ABPRRDinA ==
  ASSUME NEW n \in Nat, ABPInv, ReceiverReceiveData, sender_bit = receiver_bit,
         ABPDataStaleLE(n)
  PROVE  \/ ABPSum' = ABPSum + 1
         \/ n > 0 /\ ABPDataStaleLE(n-1)'
<1>0. /\ sender_i \in Nat /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
      /\ data_chan \in Seq(ABPMsgs)
  BY Zenon DEF ABPInv, ABPTypeOK
<1>1. /\ data_chan # <<>>
      /\ data_chan' = Tail(data_chan)
      /\ sender_bit' = sender_bit
      /\ sender_i' = sender_i
      /\ IF Head(data_chan).bit = receiver_bit
            THEN receiver_i' = receiver_i + 1
            ELSE receiver_i' = receiver_i
  BY Zenon DEF ReceiverReceiveData
<1>2. /\ Len(data_chan) \in Nat \ {0}
      /\ Len(data_chan') = Len(data_chan) - 1
      /\ \A k \in 1..Len(data_chan') : data_chan'[k] = data_chan[k+1]
      /\ Head(data_chan) = data_chan[1]
  BY <1>0, <1>1, ABPTailFacts, Zenon
<1>3. CASE Head(data_chan).bit = receiver_bit
  BY <1>0, <1>1, <1>3, SMTT("r10") DEF ABPSum
<1>4. CASE Head(data_chan).bit # receiver_bit
  <2>1. n > 0 BY <1>0, <1>2, <1>4, SMTT("r10") DEF ABPDataStaleLE
  <2>2. ABPDataStaleLE(n-1)' BY <1>0, <1>1, <1>2, <2>1, SMTT("r10") DEF ABPDataStaleLE
  <2> QED BY <2>1, <2>2, Zenon
<1> QED BY <1>3, <1>4, Zenon

LEMMA ABPRRDinA0 ==
  ASSUME ABPInv, ReceiverReceiveData, sender_bit = receiver_bit, ABPDataStaleLE(0)
  PROVE  ABPSum' = ABPSum + 1
<1>1. \/ ABPSum' = ABPSum + 1
      \/ 0 > 0 /\ ABPDataStaleLE(0-1)'
  BY ABPRRDinA, SMTT("r10")
<1> QED BY <1>1, SMTT("r10")

LEMMA ABPRRDinA1 ==
  ASSUME NEW n \in Nat, ABPInv, ReceiverReceiveData, sender_bit = receiver_bit,
         ABPDataStaleLE(n+1)
  PROVE  ABPSum' = ABPSum + 1 \/ ABPDataStaleLE(n)'
<1>0. n + 1 \in Nat /\ n + 1 - 1 = n BY SMTT("r10")
<1>1. \/ ABPSum' = ABPSum + 1
      \/ n + 1 > 0 /\ ABPDataStaleLE(n + 1 - 1)'
  BY <1>0, ABPRRDinA, SMTT("r10")
<1> QED BY <1>0, <1>1, SMTT("r10")

LEMMA ABPSRAinB ==
  ASSUME NEW n \in Nat, ABPInv, SenderReceiveAck, sender_bit # receiver_bit,
         ABPAckStaleLE(n)
  PROVE  \/ ABPSum' = ABPSum + 1
         \/ n > 0 /\ ABPAckStaleLE(n-1)'
<1>0. /\ sender_i \in Nat /\ receiver_i \in Nat
      /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
      /\ ack_chan \in Seq(BOOLEAN)
  BY Zenon DEF ABPInv, ABPTypeOK
<1>1. /\ ack_chan # <<>>
      /\ ack_chan' = Tail(ack_chan)
      /\ receiver_i' = receiver_i
      /\ IF Head(ack_chan) = sender_bit
            THEN sender_bit' = ~sender_bit /\ sender_i' = sender_i + 1
            ELSE sender_bit' = sender_bit /\ sender_i' = sender_i
  BY Zenon DEF SenderReceiveAck
<1>2. /\ Len(ack_chan) \in Nat \ {0}
      /\ Len(ack_chan') = Len(ack_chan) - 1
      /\ \A k \in 1..Len(ack_chan') : ack_chan'[k] = ack_chan[k+1]
      /\ Head(ack_chan) = ack_chan[1]
  BY <1>0, <1>1, ABPTailFacts, Zenon
<1>3. CASE Head(ack_chan) = sender_bit
  BY <1>0, <1>1, <1>3, SMTT("r10") DEF ABPSum
<1>4. CASE Head(ack_chan) # sender_bit
  <2>1. n > 0 BY <1>0, <1>2, <1>4, SMTT("r10") DEF ABPAckStaleLE
  <2>2. ABPAckStaleLE(n-1)' BY <1>0, <1>1, <1>2, <1>4, <2>1, SMTT("r10") DEF ABPAckStaleLE
  <2> QED BY <2>1, <2>2, Zenon
<1> QED BY <1>3, <1>4, Zenon

LEMMA ABPSRAinB0 ==
  ASSUME ABPInv, SenderReceiveAck, sender_bit # receiver_bit, ABPAckStaleLE(0)
  PROVE  ABPSum' = ABPSum + 1
<1>1. \/ ABPSum' = ABPSum + 1
      \/ 0 > 0 /\ ABPAckStaleLE(0-1)'
  BY ABPSRAinB, SMTT("r10")
<1> QED BY <1>1, SMTT("r10")

LEMMA ABPSRAinB1 ==
  ASSUME NEW n \in Nat, ABPInv, SenderReceiveAck, sender_bit # receiver_bit,
         ABPAckStaleLE(n+1)
  PROVE  ABPSum' = ABPSum + 1 \/ ABPAckStaleLE(n)'
<1>0. n + 1 \in Nat /\ n + 1 - 1 = n BY SMTT("r10")
<1>1. \/ ABPSum' = ABPSum + 1
      \/ n + 1 > 0 /\ ABPAckStaleLE(n + 1 - 1)'
  BY <1>0, ABPSRAinB, SMTT("r10")
<1> QED BY <1>0, <1>1, SMTT("r10")

LEMMA ABPSSDNonEmpty == ASSUME ABPInv, SenderSendData PROVE data_chan' # <<>>
<1>0. data_chan \in Seq(ABPMsgs) /\ sender_array \in [Nat -> Value] /\ sender_i \in Nat
      /\ sender_bit \in BOOLEAN
  BY Zenon DEF ABPInv, ABPTypeOK
<1> DEFINE m == [value |-> sender_array[sender_i], bit |-> sender_bit]
<1>1. data_chan' = Append(data_chan, m) BY Zenon DEF SenderSendData
<1>2. m \in ABPMsgs BY <1>0, Zenon DEF ABPMsgs
<1>3. Len(data_chan') = Len(data_chan) + 1 BY <1>0, <1>1, <1>2, ABPAppendFacts, Zenon
<1> QED BY <1>0, <1>3, SMTT("r10")

LEMMA ABPRSANonEmpty == ASSUME ABPInv, ReceiverSendAck PROVE ack_chan' # <<>>
<1>0. ack_chan \in Seq(BOOLEAN) /\ receiver_bit \in BOOLEAN BY Zenon DEF ABPInv, ABPTypeOK
<1>1. ack_chan' = Append(ack_chan, ~receiver_bit) BY Zenon DEF ReceiverSendAck
<1>3. Len(ack_chan') = Len(ack_chan) + 1 BY <1>0, <1>1, ABPAppendFacts, Zenon
<1> QED BY <1>0, <1>3, SMTT("r10")
LEMMA ABPNatInd ==
  ASSUME NEW P(_), P(0), \A n \in Nat : P(n) => P(n+1)
  PROVE  \A n \in Nat : P(n)
BY IsaM("(intro natInduct, auto)")

ABPFair ==
  /\ [][Next]_vars
  /\ WF_vars(SenderSendData)
  /\ WF_vars(ReceiverSendAck)
  /\ SF_vars(ReceiverReceiveData)
  /\ SF_vars(SenderReceiveAck)

ABPLSpec == []ABPInv /\ ABPFair

ABPAvail(i) == i < sender_gen_i
ABPDone(i) == i < receiver_i
ABPA(i, s) ==
  /\ ABPInv /\ ~ABPDone(i) /\ ABPAvail(i)
  /\ sender_bit = receiver_bit /\ ABPSum = s
ABPB(i, s) ==
  /\ ABPInv /\ ~ABPDone(i) /\ ABPAvail(i)
  /\ sender_bit # receiver_bit /\ ABPSum = s
ABPG(i, s) == ABPDone(i) \/ (ABPAvail(i) /\ ABPSum > s)

LEMMA ABPStayA ==
  ASSUME NEW i \in Nat, NEW s \in Nat, ABPA(i, s), [Next]_vars
  PROVE  \/ ABPA(i, s)' /\ ABPSum' = ABPSum
         \/ ABPG(i, s)'
<1>0. ABPInv BY Zenon DEF ABPA
<1>1. sender_i \in Nat /\ receiver_i \in Nat /\ sender_gen_i \in Nat
  BY <1>0, Zenon DEF ABPInv, ABPTypeOK
<1>2. ABPInv' BY <1>0, ABPInvStep, Zenon
<1>3. /\ sender_gen_i <= sender_gen_i'
      /\ receiver_i <= receiver_i'
      /\ \/ ABPSum' = ABPSum + 1
         \/ /\ ABPSum' = ABPSum
            /\ sender_bit' = sender_bit
            /\ receiver_bit' = receiver_bit
            /\ receiver_i' = receiver_i
            /\ sender_i' = sender_i
  BY <1>0, ABPStepMono, Zenon
<1>4. sender_i' \in Nat /\ receiver_i' \in Nat /\ sender_gen_i' \in Nat
  BY <1>2, Zenon DEF ABPInv, ABPTypeOK
<1> QED BY <1>1, <1>3, <1>4, <1>2, SMTT("r10") DEF ABPA, ABPG, ABPDone, ABPAvail, ABPSum

LEMMA ABPStayB ==
  ASSUME NEW i \in Nat, NEW s \in Nat, ABPB(i, s), [Next]_vars
  PROVE  \/ ABPB(i, s)' /\ ABPSum' = ABPSum
         \/ ABPG(i, s)'
<1>0. ABPInv BY Zenon DEF ABPB
<1>1. sender_i \in Nat /\ receiver_i \in Nat /\ sender_gen_i \in Nat
  BY <1>0, Zenon DEF ABPInv, ABPTypeOK
<1>2. ABPInv' BY <1>0, ABPInvStep, Zenon
<1>3. /\ sender_gen_i <= sender_gen_i'
      /\ receiver_i <= receiver_i'
      /\ \/ ABPSum' = ABPSum + 1
         \/ /\ ABPSum' = ABPSum
            /\ sender_bit' = sender_bit
            /\ receiver_bit' = receiver_bit
            /\ receiver_i' = receiver_i
            /\ sender_i' = sender_i
  BY <1>0, ABPStepMono, Zenon
<1>4. sender_i' \in Nat /\ receiver_i' \in Nat /\ sender_gen_i' \in Nat
  BY <1>2, Zenon DEF ABPInv, ABPTypeOK
<1> QED BY <1>1, <1>3, <1>4, <1>2, SMTT("r10") DEF ABPB, ABPG, ABPDone, ABPAvail, ABPSum

LEMMA ABPAInd ==
  ASSUME NEW i \in Nat, NEW s \in Nat, NEW n \in Nat
  PROVE  ABPLSpec =>
           [](ABPA(i, s) /\ ABPDataStaleLE(n+1) =>
                <>((ABPA(i, s) /\ ABPDataStaleLE(n)) \/ ABPG(i, s)))
<1> DEFINE P == ABPA(i, s) /\ ABPDataStaleLE(n+1) /\ ~ABPDataStaleLE(n)
           Q == (ABPA(i, s) /\ ABPDataStaleLE(n)) \/ ABPG(i, s)
<1>1. P /\ [Next]_vars => P' \/ Q'
  <2> SUFFICES ASSUME P, [Next]_vars PROVE P' \/ Q'
    BY Zenon
  <2>1. CASE ABPA(i, s)' /\ ABPSum' = ABPSum
    <3>1. ABPDataStaleLE(n+1)'
      BY <2>1, ABPStepStaleA, SMTT("r10") DEF ABPA
    <3> QED BY <2>1, <3>1, Zenon
  <2>2. CASE ABPG(i, s)'
    BY <2>2, Zenon
  <2> QED BY <2>1, <2>2, ABPStayA, Zenon
<1>2. P /\ <<ReceiverReceiveData>>_vars => Q'
  <2> SUFFICES ASSUME P, <<ReceiverReceiveData>>_vars PROVE Q'
    BY Zenon
  <2>1. ReceiverReceiveData BY Zenon DEF ReceiverReceiveData
  <2>2. [Next]_vars BY <2>1, Zenon DEF Next
  <2>3. ABPSum' = ABPSum + 1 \/ ABPDataStaleLE(n)'
    BY <2>1, ABPRRDinA1, Zenon DEF ABPA
  <2>4. ABPSum \in Nat BY Zenon DEF ABPA, ABPInv, ABPTypeOK, ABPSum
  <2> QED BY <2>2, <2>3, <2>4, ABPStayA, SMTT("r10")
<1>3. P => ENABLED <<ReceiverReceiveData>>_vars
  <2> SUFFICES ASSUME P PROVE ENABLED <<ReceiverReceiveData>>_vars
    BY Zenon
  <2>1. data_chan # <<>> BY SMTT("r10") DEF ABPDataStaleLE
  <2> QED BY <2>1, ABPEnRRD, Zenon DEF ABPA
<1>4. ABPLSpec => (P ~> Q)
  BY <1>1, <1>2, <1>3, PTL DEF ABPLSpec, ABPFair
<1> QED BY <1>4, PTL
LEMMA ABPABase ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  ABPLSpec => [](ABPA(i, s) /\ ABPDataStaleLE(0) => <>ABPG(i, s))
<1> DEFINE P == ABPA(i, s) /\ ABPDataStaleLE(0)
           Q == ABPG(i, s)
           E == data_chan # <<>>
<1>1. P /\ [Next]_vars => P' \/ Q'
  <2> SUFFICES ASSUME P, [Next]_vars PROVE P' \/ Q'
    BY Zenon
  <2>1. CASE ABPA(i, s)' /\ ABPSum' = ABPSum
    <3>1. ABPDataStaleLE(0)'
      BY <2>1, ABPStepStaleA, Zenon DEF ABPA
    <3> QED BY <2>1, <3>1, Zenon
  <2>2. CASE ABPG(i, s)'
    BY <2>2, Zenon
  <2> QED BY <2>1, <2>2, ABPStayA, Zenon
<1>2. P /\ <<ReceiverReceiveData>>_vars => Q'
  <2> SUFFICES ASSUME P, <<ReceiverReceiveData>>_vars PROVE Q'
    BY Zenon
  <2>1. ReceiverReceiveData BY Zenon
  <2>2. [Next]_vars BY <2>1, Zenon DEF Next
  <2>3. ABPSum' = ABPSum + 1
    BY <2>1, ABPRRDinA0, Zenon DEF ABPA
  <2>4. ABPSum \in Nat BY SMTT("r10") DEF ABPA, ABPInv, ABPTypeOK, ABPSum
  <2>5. \/ ABPA(i, s)' /\ ABPSum' = ABPSum
        \/ ABPG(i, s)'
    BY <2>2, ABPStayA, Zenon
  <2> QED BY <2>3, <2>4, <2>5, SMTT("r10")
<1>3. P /\ <<SenderSendData>>_vars => E'
  BY ABPSSDNonEmpty, Zenon DEF ABPA
<1>4. P => ENABLED <<SenderSendData>>_vars
  <2> SUFFICES ASSUME P PROVE ENABLED <<SenderSendData>>_vars
    BY Zenon
  <2>1. sender_array[sender_i] # Bot
    BY SMTT("r10") DEF ABPA, ABPInv, ABPTypeOK, ABPPhaseA, ABPSenderArr, ABPDone, ABPAvail
  <2> QED BY <2>1, ABPEnSSD, Zenon DEF ABPA
<1>5. P /\ E => ENABLED <<ReceiverReceiveData>>_vars
  BY ABPEnRRD, Zenon DEF ABPA
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF ABPLSpec, ABPFair

LEMMA ABPAAll ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  \A n \in Nat : ABPLSpec => [](ABPA(i, s) /\ ABPDataStaleLE(n) => <>ABPG(i, s))
<1> DEFINE R(n) == ABPLSpec => [](ABPA(i, s) /\ ABPDataStaleLE(n) => <>ABPG(i, s))
<1>1. R(0) BY ABPABase, Zenon
<1>2. \A n \in Nat : R(n) => R(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat PROVE R(n) => R(n+1)
    BY Zenon
  <2>1. ABPLSpec =>
          [](ABPA(i, s) /\ ABPDataStaleLE(n+1) =>
               <>((ABPA(i, s) /\ ABPDataStaleLE(n)) \/ ABPG(i, s)))
    BY ABPAInd, Zenon
  <2> QED BY <2>1, PTL
<1> HIDE DEF R
<1>3. \A n \in Nat : R(n) BY <1>1, <1>2, ABPNatInd, Isa
<1> QED BY <1>3, Zenon DEF R

LEMMA ABPAFull ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  ABPLSpec => [](ABPA(i, s) => <>ABPG(i, s))
<1>1. ABPLSpec => (ABPA(i, s) => <>ABPG(i, s))
  <2>1. ASSUME NEW n \in Nat
        PROVE  ABPLSpec => (ABPA(i, s) /\ ABPDataStaleLE(n) => <>ABPG(i, s))
    <3>1. ABPLSpec => [](ABPA(i, s) /\ ABPDataStaleLE(n) => <>ABPG(i, s))
      BY ABPAAll, Zenon
    <3> QED BY <3>1, PTL
  <2>2. ABPA(i, s) => Len(data_chan) \in Nat /\ ABPDataStaleLE(Len(data_chan))
    BY SMTT("r10") DEF ABPA, ABPInv, ABPTypeOK, ABPDataStaleLE
  <2> QED BY <2>1, <2>2, Zenon
<1> QED BY <1>1, PTL DEF ABPLSpec, ABPFair

LEMMA ABPBInd ==
  ASSUME NEW i \in Nat, NEW s \in Nat, NEW n \in Nat
  PROVE  ABPLSpec =>
           [](ABPB(i, s) /\ ABPAckStaleLE(n+1) =>
                <>((ABPB(i, s) /\ ABPAckStaleLE(n)) \/ ABPG(i, s)))
<1> DEFINE P == ABPB(i, s) /\ ABPAckStaleLE(n+1) /\ ~ABPAckStaleLE(n)
           Q == (ABPB(i, s) /\ ABPAckStaleLE(n)) \/ ABPG(i, s)
<1>1. P /\ [Next]_vars => P' \/ Q'
  <2> SUFFICES ASSUME P, [Next]_vars PROVE P' \/ Q'
    BY Zenon
  <2>1. CASE ABPB(i, s)' /\ ABPSum' = ABPSum
    <3>0. n + 1 \in Nat BY SMTT("r10")
    <3>1. ABPAckStaleLE(n+1)'
      BY <2>1, <3>0, ABPStepStaleB, Zenon DEF ABPB
    <3> QED BY <2>1, <3>1, Zenon
  <2>2. CASE ABPG(i, s)'
    BY <2>2, Zenon
  <2> QED BY <2>1, <2>2, ABPStayB, Zenon
<1>2. P /\ <<SenderReceiveAck>>_vars => Q'
  <2> SUFFICES ASSUME P, <<SenderReceiveAck>>_vars PROVE Q'
    BY Zenon
  <2>1. SenderReceiveAck BY Zenon
  <2>2. [Next]_vars BY <2>1, Zenon DEF Next
  <2>3. ABPSum' = ABPSum + 1 \/ ABPAckStaleLE(n)'
    BY <2>1, ABPSRAinB1, Zenon DEF ABPB
  <2>4. ABPSum \in Nat BY SMTT("r10") DEF ABPB, ABPInv, ABPTypeOK, ABPSum
  <2>5. \/ ABPB(i, s)' /\ ABPSum' = ABPSum
        \/ ABPG(i, s)'
    BY <2>2, ABPStayB, Zenon
  <2> QED BY <2>3, <2>4, <2>5, SMTT("r10")
<1>3. P => ENABLED <<SenderReceiveAck>>_vars
  <2> SUFFICES ASSUME P PROVE ENABLED <<SenderReceiveAck>>_vars
    BY Zenon
  <2>1. ack_chan # <<>> BY SMTT("r10") DEF ABPAckStaleLE
  <2> QED BY <2>1, ABPEnSRA, Zenon DEF ABPB
<1>4. ABPLSpec => (P ~> Q)
  BY <1>1, <1>2, <1>3, PTL DEF ABPLSpec, ABPFair
<1> QED BY <1>4, PTL

LEMMA ABPBBase ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  ABPLSpec => [](ABPB(i, s) /\ ABPAckStaleLE(0) => <>ABPG(i, s))
<1> DEFINE P == ABPB(i, s) /\ ABPAckStaleLE(0)
           Q == ABPG(i, s)
           E == ack_chan # <<>>
<1>1. P /\ [Next]_vars => P' \/ Q'
  <2> SUFFICES ASSUME P, [Next]_vars PROVE P' \/ Q'
    BY Zenon
  <2>1. CASE ABPB(i, s)' /\ ABPSum' = ABPSum
    <3>1. ABPAckStaleLE(0)'
      BY <2>1, ABPStepStaleB, Zenon DEF ABPB
    <3> QED BY <2>1, <3>1, Zenon
  <2>2. CASE ABPG(i, s)'
    BY <2>2, Zenon
  <2> QED BY <2>1, <2>2, ABPStayB, Zenon
<1>2. P /\ <<SenderReceiveAck>>_vars => Q'
  <2> SUFFICES ASSUME P, <<SenderReceiveAck>>_vars PROVE Q'
    BY Zenon
  <2>1. SenderReceiveAck BY Zenon
  <2>2. [Next]_vars BY <2>1, Zenon DEF Next
  <2>3. ABPSum' = ABPSum + 1
    BY <2>1, ABPSRAinB0, Zenon DEF ABPB
  <2>4. ABPSum \in Nat BY SMTT("r10") DEF ABPB, ABPInv, ABPTypeOK, ABPSum
  <2>5. \/ ABPB(i, s)' /\ ABPSum' = ABPSum
        \/ ABPG(i, s)'
    BY <2>2, ABPStayB, Zenon
  <2> QED BY <2>3, <2>4, <2>5, SMTT("r10")
<1>3. P /\ <<ReceiverSendAck>>_vars => E'
  BY ABPRSANonEmpty, Zenon DEF ABPB
<1>4. P => ENABLED <<ReceiverSendAck>>_vars
  BY ABPEnRSA, Zenon DEF ABPB
<1>5. P /\ E => ENABLED <<SenderReceiveAck>>_vars
  BY ABPEnSRA, Zenon DEF ABPB
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF ABPLSpec, ABPFair

LEMMA ABPBAll ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  \A n \in Nat : ABPLSpec => [](ABPB(i, s) /\ ABPAckStaleLE(n) => <>ABPG(i, s))
<1> DEFINE R(n) == ABPLSpec => [](ABPB(i, s) /\ ABPAckStaleLE(n) => <>ABPG(i, s))
<1>1. R(0) BY ABPBBase, Zenon
<1>2. \A n \in Nat : R(n) => R(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat PROVE R(n) => R(n+1)
    BY Zenon
  <2>1. ABPLSpec =>
          [](ABPB(i, s) /\ ABPAckStaleLE(n+1) =>
               <>((ABPB(i, s) /\ ABPAckStaleLE(n)) \/ ABPG(i, s)))
    BY ABPBInd, Zenon
  <2> QED BY <2>1, PTL
<1> HIDE DEF R
<1>3. \A n \in Nat : R(n) BY <1>1, <1>2, ABPNatInd, Isa
<1> QED BY <1>3, Zenon DEF R

LEMMA ABPBFull ==
  ASSUME NEW i \in Nat, NEW s \in Nat
  PROVE  ABPLSpec => [](ABPB(i, s) => <>ABPG(i, s))
<1>1. ABPLSpec => (ABPB(i, s) => <>ABPG(i, s))
  <2>1. ASSUME NEW n \in Nat
        PROVE  ABPLSpec => (ABPB(i, s) /\ ABPAckStaleLE(n) => <>ABPG(i, s))
    <3>1. ABPLSpec => [](ABPB(i, s) /\ ABPAckStaleLE(n) => <>ABPG(i, s))
      BY ABPBAll, Zenon
    <3> QED BY <3>1, PTL
  <2>2. ABPB(i, s) => Len(ack_chan) \in Nat /\ ABPAckStaleLE(Len(ack_chan))
    BY SMTT("r10") DEF ABPB, ABPInv, ABPTypeOK, ABPAckStaleLE
  <2> QED BY <2>1, <2>2, Zenon
<1> QED BY <1>1, PTL DEF ABPLSpec, ABPFair

ABPLow(i, d) == ABPAvail(i) /\ 2 * i + 1 <= ABPSum + d

LEMMA ABPLowFacts ==
  ASSUME NEW i \in Nat, NEW d \in Nat, NEW s \in Nat
  PROVE  /\ ABPInv /\ ABPLow(i, 0) => ABPDone(i)
         /\ s + d = 2 * i =>
              (ABPInv /\ ABPLow(i, d+1) =>
                 \/ ABPLow(i, d)
                 \/ ABPDone(i)
                 \/ ABPA(i, s)
                 \/ ABPB(i, s))
         /\ s + d = 2 * i => (ABPInv /\ ABPG(i, s) => ABPLow(i, d) \/ ABPDone(i))
         /\ d > 2 * i => (ABPInv /\ ABPLow(i, d+1) => ABPLow(i, d))
         /\ d = 2 * i + 1 => (ABPInv /\ ABPAvail(i) => ABPLow(i, d))
<1>0. ABPInv => /\ sender_i \in Nat /\ receiver_i \in Nat /\ sender_gen_i \in Nat
                /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
                /\ (sender_bit = receiver_bit => receiver_i = sender_i)
                /\ (sender_bit # receiver_bit => receiver_i = sender_i + 1)
  BY Zenon DEF ABPInv, ABPTypeOK, ABPPhaseA, ABPPhaseB
<1>1. ABPInv /\ ABPLow(i, 0) => ABPDone(i)
  BY <1>0, SMTT("r10") DEF ABPLow, ABPDone, ABPAvail, ABPSum
<1>2. s + d = 2 * i =>
        (ABPInv /\ ABPLow(i, d+1) =>
           \/ ABPLow(i, d)
           \/ ABPDone(i)
           \/ ABPA(i, s)
           \/ ABPB(i, s))
  <2> SUFFICES ASSUME s + d = 2 * i, ABPInv, ABPLow(i, d+1), ~ABPLow(i, d), ~ABPDone(i)
               PROVE  ABPA(i, s) \/ ABPB(i, s)
    BY Zenon
  <2>1. /\ sender_i \in Nat /\ receiver_i \in Nat /\ sender_gen_i \in Nat
        /\ sender_bit \in BOOLEAN /\ receiver_bit \in BOOLEAN
    BY <1>0, Zenon
  <2>2. ABPAvail(i) BY Zenon DEF ABPLow
  <2>3. ABPSum = s BY <2>1, <2>2, SMTT("r10") DEF ABPLow, ABPSum
  <2> QED BY <2>2, <2>3, Zenon DEF ABPA, ABPB
<1>3. s + d = 2 * i => (ABPInv /\ ABPG(i, s) => ABPLow(i, d) \/ ABPDone(i))
  BY <1>0, SMTT("r10") DEF ABPLow, ABPDone, ABPAvail, ABPSum, ABPG
<1>4. d > 2 * i => (ABPInv /\ ABPLow(i, d+1) => ABPLow(i, d))
  BY <1>0, SMTT("r10") DEF ABPLow, ABPAvail, ABPSum
<1>5. d = 2 * i + 1 => (ABPInv /\ ABPAvail(i) => ABPLow(i, d))
  BY <1>0, SMTT("r10") DEF ABPLow, ABPAvail, ABPSum
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, Zenon

LEMMA ABPOuter ==
  ASSUME NEW i \in Nat
  PROVE  \A d \in Nat : ABPLSpec => [](ABPLow(i, d) => <>ABPDone(i))
<1> DEFINE R(d) == ABPLSpec => [](ABPLow(i, d) => <>ABPDone(i))
<1>1. R(0)
  <2>1. ABPInv /\ ABPLow(i, 0) => ABPDone(i)
    BY ABPLowFacts, Zenon
  <2> QED BY <2>1, PTL DEF ABPLSpec
<1>2. \A d \in Nat : R(d) => R(d+1)
  <2> SUFFICES ASSUME NEW d \in Nat PROVE R(d) => R(d+1)
    BY Zenon
  <2>1. CASE d <= 2 * i
    <3>0. 2 * i - d \in Nat /\ (2 * i - d) + d = 2 * i BY <2>1, SMTT("r10")
    <3>1. PICK s \in Nat : s + d = 2 * i BY <3>0, Zenon
    <3>2. ABPLSpec => [](ABPA(i, s) => <>ABPG(i, s)) BY ABPAFull, Zenon
    <3>3. ABPLSpec => [](ABPB(i, s) => <>ABPG(i, s)) BY ABPBFull, Zenon
    <3>4. ABPInv /\ ABPLow(i, d+1) =>
            \/ ABPLow(i, d)
            \/ ABPDone(i)
            \/ ABPA(i, s)
            \/ ABPB(i, s)
      BY <3>1, ABPLowFacts, Zenon
    <3>5. ABPInv /\ ABPG(i, s) => ABPLow(i, d) \/ ABPDone(i)
      BY <3>1, ABPLowFacts, Zenon
    <3> QED BY <3>2, <3>3, <3>4, <3>5, PTL DEF ABPLSpec
  <2>2. CASE ~(d <= 2 * i)
    <3>1. ABPInv /\ ABPLow(i, d+1) => ABPLow(i, d)
      <4>1. d > 2 * i BY <2>2, SMTT("r10")
      <4> QED BY <4>1, ABPLowFacts, Zenon
    <3> QED BY <3>1, PTL DEF ABPLSpec
  <2> QED BY <2>1, <2>2, Zenon
<1> HIDE DEF R
<1>3. \A d \in Nat : R(d) BY <1>1, <1>2, ABPNatInd, Isa
<1> QED BY <1>3, Zenon DEF R

LEMMA ABPLive ==
  ASSUME NEW i \in Nat
  PROVE  ABPLSpec => [](ABPAvail(i) => <>ABPDone(i))
<1>0. 2 * i + 1 \in Nat BY SMTT("r10")
<1>1. PICK d \in Nat : d = 2 * i + 1 BY <1>0, Zenon
<1>2. ABPLSpec => [](ABPLow(i, d) => <>ABPDone(i))
  BY ABPOuter, Zenon
<1>3. ABPInv /\ ABPAvail(i) => ABPLow(i, d)
  BY <1>1, ABPLowFacts, Zenon
<1> QED BY <1>2, <1>3, PTL DEF ABPLSpec
\* END AGENT HELPERS

THEOREM Safety == SafetySpec => []ReceiverValuesFromSender
\* BEGIN AGENT PROOF ivy_examples_alternating_bit_protocol/ivy_examples_alternating_bit_protocol_Safety.tla
<1>1. ABPInv => ReceiverValuesFromSender BY Zenon DEF ABPInv
<1> QED BY <1>1, ABPSafetyInv, PTL
\* END AGENT PROOF ivy_examples_alternating_bit_protocol/ivy_examples_alternating_bit_protocol_Safety.tla

THEOREM Liveness == Spec => DataDelivery
\* BEGIN AGENT PROOF ivy_examples_alternating_bit_protocol/ivy_examples_alternating_bit_protocol_Liveness.tla
<1>1. Spec => []ABPInv
  BY ABPSafetyInv, PTL DEF Spec
<1>2. Spec => ABPLSpec
  BY <1>1, PTL DEF Spec, SafetySpec, ABPLSpec, ABPFair
<1>3. ASSUME NEW i \in Nat
      PROVE  Spec => ((sender_array[i] # Bot) ~> (receiver_array[i] # Bot))
  <2>1. ABPLSpec => [](ABPAvail(i) => <>ABPDone(i))
    BY ABPLive, Zenon
  <2>2. ABPInv => /\ (sender_array[i] # Bot <=> ABPAvail(i))
                  /\ (receiver_array[i] # Bot <=> ABPDone(i))
    BY Zenon DEF ABPInv, ABPSenderArr, ABPRecvArr, ABPAvail, ABPDone
  <2> QED BY <1>2, <2>1, <2>2, PTL DEF ABPLSpec
<1> QED BY <1>3, Zenon DEF DataDelivery
\* END AGENT PROOF ivy_examples_alternating_bit_protocol/ivy_examples_alternating_bit_protocol_Liveness.tla
====
