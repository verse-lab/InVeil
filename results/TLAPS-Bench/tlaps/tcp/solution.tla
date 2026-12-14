---- MODULE tcp_proof ----
EXTENDS tcp_proofDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Inductive invariant.  For an ordered pair of distinct peers (p, q),     *)
(* network[q] holds the messages sent by p that q has not yet consumed.    *)
(*  - The last such message is determined by p's current state.            *)
(*  - If p is SYN-RECEIVED with only an ACK pending and q has consumed     *)
(*    everything, then q is ESTABLISHED.                                   *)
(*  - The target invariant Inv for the pair.                               *)
(***************************************************************************)
AgMsgs == {"SYN", "SYN,ACK", "ACK", "RST", "FIN", "ACKofFIN"}

AgStates == {"CLOSED", "LISTEN", "SYN-SENT", "SYN-RECEIVED", "ESTABLISHED",
             "FIN-WAIT-1", "FIN-WAIT-2", "CLOSING", "TIME-WAIT",
             "CLOSE-WAIT", "LAST-ACK"}

AgTypeOK ==
  /\ connstate \in [Peers -> AgStates]
  /\ network \in [Peers -> Seq(AgMsgs)]

AgAllowedLast(st) ==
  CASE st = "SYN-SENT"     -> {"SYN"}
    [] st = "SYN-RECEIVED" -> {"SYN,ACK"}
    [] st = "ESTABLISHED"  -> {"ACK", "SYN,ACK"}
    [] st = "FIN-WAIT-1"   -> {"FIN"}
    [] st = "FIN-WAIT-2"   -> {"FIN"}
    [] st = "CLOSING"      -> {"ACKofFIN"}
    [] st = "TIME-WAIT"    -> {"ACKofFIN", "RST"}
    [] st = "CLOSE-WAIT"   -> {"ACKofFIN"}
    [] st = "LAST-ACK"     -> {"FIN"}
    [] OTHER               -> AgMsgs

AgLastOf(s) == s[Len(s)]

AgPI(cp, np, cq, nq) ==
  /\ nq # <<>> => AgLastOf(nq) \in AgAllowedLast(cp)
  /\ (cp = "SYN-RECEIVED" /\ np = <<"ACK">> /\ nq = <<>>) => cq = "ESTABLISHED"
  /\ (np = <<>> /\ nq = <<>> /\ cp = "ESTABLISHED") => cq = "ESTABLISHED"

AgPairInv(p, q) == AgPI(connstate[p], network[p], connstate[q], network[q])

AgIndInv ==
  /\ AgTypeOK
  /\ \A p, q \in Peers : p # q => AgPairInv(p, q)

LEMMA AgTwoPeers ==
  ASSUME NEW p \in Peers, NEW q \in Peers, p # q
  PROVE  Peers = {p, q}
<1>1. IsFiniteSet({p}) /\ Cardinality({p}) = 1
  BY SMTT("r30"), FS_Singleton
<1>2. IsFiniteSet({p} \cup {q}) /\ Cardinality({p} \cup {q}) = 2
  BY SMTT("r30"), <1>1, FS_AddElement
<1>3. {p, q} = {p} \cup {q}
  BY SMTT("r30")
<1>. QED
  BY SMTT("r30"), <1>2, <1>3, FS_Subset, PeersFinite, PeersAssumption

LEMMA AgPrefix1 ==
  ASSUME NEW s \in Seq(AgMsgs), NEW m, IsPrefix(<<m>>, s)
  PROVE  /\ s # <<>>
         /\ s[1] = m
  BY SMTT("r30") DEF IsPrefix

LEMMA AgPrefix2 ==
  ASSUME NEW s \in Seq(AgMsgs), NEW m1, NEW m2, IsPrefix(<<m1, m2>>, s)
  PROVE  /\ Len(s) >= 2
         /\ s[1] = m1
         /\ s[2] = m2
  BY SMTT("r30") DEF IsPrefix

LEMMA AgInit == Init => AgIndInv
<1> SUFFICES ASSUME Init PROVE AgIndInv
  BY SMTT("r30")
<1>1. AgTypeOK
  BY SMTT("r30") DEF Init, AgTypeOK, AgStates
<1>2. ASSUME NEW p \in Peers, NEW q \in Peers, p # q PROVE AgPairInv(p, q)
  BY SMTT("r30") DEF Init, AgPairInv, AgPI
<1>. QED
  BY SMTT("r30"), <1>1, <1>2 DEF AgIndInv

LEMMA AgIndImpliesInv == AgIndInv => Inv
<1> SUFFICES ASSUME AgIndInv,
                    NEW l \in {p \in Peers : network[p] = <<>>},
                    NEW r \in {p \in Peers : network[p] = <<>>}
             PROVE  connstate[l] = "ESTABLISHED" <=> connstate[r] = "ESTABLISHED"
  BY SMTT("r30") DEF Inv
<1>1. CASE l = r
  BY SMTT("r30"), <1>1
<1>2. CASE l # r
  <2>1. AgPairInv(l, r) /\ AgPairInv(r, l)
    BY SMTT("r30"), <1>2 DEF AgIndInv
  <2>. QED
    BY SMTT("r30"), <2>1 DEF AgPairInv, AgPI
<1>. QED
  BY SMTT("r30"), <1>1, <1>2

LEMMA AgStep == AgIndInv /\ [Next]_vars => AgIndInv'
<1> SUFFICES ASSUME AgIndInv, [Next]_vars PROVE AgIndInv'
  BY SMTT("r30")
<1>0. AgTypeOK
  BY SMTT("r30") DEF AgIndInv
<1>1. CASE UNCHANGED vars
  <2>1. connstate' = connstate /\ network' = network
    BY SMTT("r30"), <1>1 DEF vars
  <2>. QED
    BY SMTT("r30"), <2>1 DEF AgIndInv, AgTypeOK, AgPairInv
<1>2. CASE Next
  <2>1. PICK local \in Peers, remote \in Peers :
           \/ SynSent(local, remote)
           \/ SynReceived(local, remote)
           \/ Listen(local, remote)
           \/ Established(local, remote)
           \/ FinWait1(local, remote)
           \/ FinWait2(local, remote)
           \/ Closing(local, remote)
           \/ LastAck(local, remote)
           \/ TimeWait(local, remote)
           \/ Note2(local, remote)
           \/ Note3(local, remote)
           \/ ACTIVE_OPEN(local, remote)
           \/ PASSIVE_OPEN(local, remote)
           \/ CLOSE_SYN_SENT(local, remote)
           \/ CLOSE_SYN_RECEIVED(local, remote)
           \/ CLOSE_LISTEN(local, remote)
           \/ CLOSE_ESTABLISHED(local, remote)
           \/ CLOSE_CLOSE_WAIT(local, remote)
           \/ SEND(local, remote)
    BY SMTT("r30"), <1>2 DEF Next, System, Reset, User
  <2>2. local # remote
    BY SMTT("r30"), <2>1 DEF SynSent, SynReceived, Listen, Established, FinWait1, FinWait2,
                Closing, LastAck, TimeWait, Note2, Note3, ACTIVE_OPEN,
                PASSIVE_OPEN, CLOSE_SYN_SENT, CLOSE_SYN_RECEIVED, CLOSE_LISTEN,
                CLOSE_ESTABLISHED, CLOSE_CLOSE_WAIT, SEND
  <2>3. Peers = {local, remote}
    BY SMTT("r30"), <2>2, AgTwoPeers
  <2>4. /\ AgPairInv(local, remote)
        /\ AgPairInv(remote, local)
    BY SMTT("r30"), <2>2 DEF AgIndInv
  <2>5. /\ network[local] \in Seq(AgMsgs)
        /\ network[remote] \in Seq(AgMsgs)
    BY SMTT("r30"), <1>0 DEF AgTypeOK
  <2>6. SUFFICES /\ AgTypeOK'
                 /\ AgPairInv(local, remote)'
                 /\ AgPairInv(remote, local)'
    BY SMTT("r30"), <2>3 DEF AgIndInv
  \* ---------------------------------------------------------------- User
  <2>7. CASE ACTIVE_OPEN(local, remote)
    <3>1. /\ connstate[local] = "CLOSED"
          /\ connstate'[local] = "SYN-SENT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = Append(network[remote], "SYN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>7 DEF ACTIVE_OPEN, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>8. CASE PASSIVE_OPEN(local, remote)
    <3>1. /\ connstate[local] = "CLOSED"
          /\ connstate'[local] = "LISTEN"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>8 DEF PASSIVE_OPEN, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>9. CASE CLOSE_SYN_SENT(local, remote)
    <3>1. /\ connstate[local] = "SYN-SENT"
          /\ connstate'[local] = "CLOSED"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>9 DEF CLOSE_SYN_SENT, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>10. CASE CLOSE_SYN_RECEIVED(local, remote)
    <3>1. /\ connstate[local] = "SYN-RECEIVED"
          /\ connstate'[local] = "FIN-WAIT-1"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = Append(network[remote], "FIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>10 DEF CLOSE_SYN_RECEIVED, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>11. CASE CLOSE_LISTEN(local, remote)
    <3>1. /\ connstate[local] = "LISTEN"
          /\ connstate'[local] = "CLOSED"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>11 DEF CLOSE_LISTEN, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>12. CASE CLOSE_ESTABLISHED(local, remote)
    <3>1. /\ connstate[local] = "ESTABLISHED"
          /\ connstate'[local] = "FIN-WAIT-1"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = Append(network[remote], "FIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>12 DEF CLOSE_ESTABLISHED, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>13. CASE CLOSE_CLOSE_WAIT(local, remote)
    <3>1. /\ connstate[local] = "CLOSE-WAIT"
          /\ connstate'[local] = "LAST-ACK"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = Append(network[remote], "FIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>13 DEF CLOSE_CLOSE_WAIT, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>14. CASE SEND(local, remote)
    <3>1. /\ connstate[local] = "LISTEN"
          /\ connstate'[local] = "SYN-SENT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = Append(network[remote], "SYN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>14 DEF SEND, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  \* -------------------------------------------------------------- System
  <2>15. CASE SynSent(local, remote)
    <3>0. connstate[local] = "SYN-SENT"
      BY SMTT("r30"), <2>15 DEF SynSent
    <3>1. CASE /\ IsPrefix(<<"SYN">>, network[local])
               /\ network' = [ network EXCEPT ![remote] = Append(@, "SYN,ACK"),
                                              ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "SYN-RECEIVED"]
      <4>1. network[local] # <<>> /\ network[local][1] = "SYN"
        BY SMTT("r30"), <2>5, <3>1, AgPrefix1
      <4>2. /\ connstate'[local] = "SYN-RECEIVED"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = Append(network[remote], "SYN,ACK")
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>1, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>2. CASE /\ IsPrefix(<<"SYN,ACK">>, network[local])
               /\ network' = [ network EXCEPT ![remote] = Append(@, "ACK"),
                                              ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "ESTABLISHED"]
      <4>1. network[local] # <<>> /\ network[local][1] = "SYN,ACK"
        BY SMTT("r30"), <2>5, <3>2, AgPrefix1
      <4>2. /\ connstate'[local] = "ESTABLISHED"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = Append(network[remote], "ACK")
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>2, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>15, <3>1, <3>2 DEF SynSent
  <2>16. CASE SynReceived(local, remote)
    <3>0. connstate[local] = "SYN-RECEIVED"
      BY SMTT("r30"), <2>16 DEF SynReceived
    <3>1. CASE /\ IsPrefix(<<"RST">>, network[local])
               /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "LISTEN"]
      <4>1. network[local] # <<>> /\ network[local][1] = "RST"
        BY SMTT("r30"), <2>5, <3>1, AgPrefix1
      <4>2. /\ connstate'[local] = "LISTEN"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = network[remote]
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>1, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>2. CASE /\ IsPrefix(<<"ACK">>, network[local])
               /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "ESTABLISHED"]
      <4>1. network[local] # <<>> /\ network[local][1] = "ACK"
        BY SMTT("r30"), <2>5, <3>2, AgPrefix1
      <4>2. /\ connstate'[local] = "ESTABLISHED"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = network[remote]
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>2, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>16, <3>1, <3>2 DEF SynReceived
  <2>17. CASE Listen(local, remote)
    <3>0. /\ connstate[local] = "LISTEN"
          /\ IsPrefix(<<"SYN">>, network[local])
          /\ network' = [ network EXCEPT ![remote] = Append(@, "SYN,ACK"),
                                         ![local] = Tail(network[local])]
          /\ connstate' = [connstate EXCEPT ![local] = "SYN-RECEIVED"]
      BY SMTT("r30"), <2>17 DEF Listen
    <3>1. network[local] # <<>> /\ network[local][1] = "SYN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix1
    <3>2. /\ connstate'[local] = "SYN-RECEIVED"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = Tail(network[local])
          /\ network'[remote] = Append(network[remote], "SYN,ACK")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>18. CASE Established(local, remote)
    <3>0. /\ connstate[local] = "ESTABLISHED"
          /\ IsPrefix(<<"FIN">>, network[local])
          /\ network' = [ network EXCEPT ![remote] = Append(@, "ACKofFIN"),
                                         ![local] = Tail(network[local])]
          /\ connstate' = [connstate EXCEPT ![local] = "CLOSE-WAIT"]
      BY SMTT("r30"), <2>18 DEF Established
    <3>1. network[local] # <<>> /\ network[local][1] = "FIN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix1
    <3>2. /\ connstate'[local] = "CLOSE-WAIT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = Tail(network[local])
          /\ network'[remote] = Append(network[remote], "ACKofFIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>19. CASE FinWait1(local, remote)
    <3>0. connstate[local] = "FIN-WAIT-1"
      BY SMTT("r30"), <2>19 DEF FinWait1
    <3>1. CASE /\ IsPrefix(<<"FIN">>, network[local])
               /\ network' = [ network EXCEPT ![remote] = Append(@, "ACKofFIN"),
                                              ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "CLOSING"]
      <4>1. network[local] # <<>> /\ network[local][1] = "FIN"
        BY SMTT("r30"), <2>5, <3>1, AgPrefix1
      <4>2. /\ connstate'[local] = "CLOSING"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = Append(network[remote], "ACKofFIN")
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>1, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>2. CASE /\ IsPrefix(<<"ACKofFIN">>, network[local])
               /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
               /\ connstate' = [connstate EXCEPT ![local] = "FIN-WAIT-2"]
      <4>1. network[local] # <<>> /\ network[local][1] = "ACKofFIN"
        BY SMTT("r30"), <2>5, <3>2, AgPrefix1
      <4>2. /\ connstate'[local] = "FIN-WAIT-2"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = network[remote]
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>2, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <3>0, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>19, <3>1, <3>2 DEF FinWait1
  <2>20. CASE FinWait2(local, remote)
    <3>0. /\ connstate[local] = "FIN-WAIT-2"
          /\ IsPrefix(<<"FIN">>, network[local])
          /\ network' = [ network EXCEPT ![remote] = Append(@, "ACKofFIN"),
                                         ![local] = Tail(network[local])]
          /\ connstate' = [connstate EXCEPT ![local] = "TIME-WAIT"]
      BY SMTT("r30"), <2>20 DEF FinWait2
    <3>1. network[local] # <<>> /\ network[local][1] = "FIN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix1
    <3>2. /\ connstate'[local] = "TIME-WAIT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = Tail(network[local])
          /\ network'[remote] = Append(network[remote], "ACKofFIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>21. CASE Closing(local, remote)
    <3>0. /\ connstate[local] = "CLOSING"
          /\ IsPrefix(<<"ACKofFIN">>, network[local])
          /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
          /\ connstate' = [connstate EXCEPT ![local] = "TIME-WAIT"]
      BY SMTT("r30"), <2>21 DEF Closing
    <3>1. network[local] # <<>> /\ network[local][1] = "ACKofFIN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix1
    <3>2. /\ connstate'[local] = "TIME-WAIT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = Tail(network[local])
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>22. CASE LastAck(local, remote)
    <3>0. /\ connstate[local] = "LAST-ACK"
          /\ IsPrefix(<<"ACKofFIN">>, network[local])
          /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
          /\ connstate' = [connstate EXCEPT ![local] = "CLOSED"]
      BY SMTT("r30"), <2>22 DEF LastAck
    <3>1. network[local] # <<>> /\ network[local][1] = "ACKofFIN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix1
    <3>2. /\ connstate'[local] = "CLOSED"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = Tail(network[local])
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>23. CASE TimeWait(local, remote)
    <3>1. /\ connstate[local] = "TIME-WAIT"
          /\ connstate'[local] = "CLOSED"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = network[local]
          /\ network'[remote] = network[remote]
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <2>23 DEF TimeWait, AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  <2>24. CASE Note2(local, remote)
    <3>0. /\ connstate[local] = "FIN-WAIT-1"
          /\ IsPrefix(<< "FIN", "ACKofFIN" >>, network[local])
          /\ network' = [ network EXCEPT ![remote] = Append(@, "ACKofFIN"),
                                         ![local] = SubSeq(network[local], 3, Len(network[local]))]
          /\ connstate' = [connstate EXCEPT ![local] = "TIME-WAIT"]
      BY SMTT("r30"), <2>24 DEF Note2
    <3>1. /\ Len(network[local]) >= 2
          /\ network[local][1] = "FIN"
          /\ network[local][2] = "ACKofFIN"
      BY SMTT("r30"), <2>5, <3>0, AgPrefix2
    <3>2. /\ connstate'[local] = "TIME-WAIT"
          /\ connstate'[remote] = connstate[remote]
          /\ network'[local] = SubSeq(network[local], 3, Len(network[local]))
          /\ network'[remote] = Append(network[remote], "ACKofFIN")
          /\ AgTypeOK'
      BY SMTT("r30"), <1>0, <2>2, <2>5, <3>0, <3>1 DEF AgTypeOK, AgStates, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>4, <2>5, <3>0, <3>1, <3>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
  \* --------------------------------------------------------------- Reset
  <2>25. CASE Note3(local, remote)
    <3>1. CASE /\ tcb[local]
               /\ network' = [ network EXCEPT ![remote] = Append(@, "RST")]
               /\ connstate' = [connstate EXCEPT ![local] = "TIME-WAIT"]
      <4>1. /\ connstate'[local] = "TIME-WAIT"
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = network[local]
            /\ network'[remote] = Append(network[remote], "RST")
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <4>1 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>2. CASE /\ IsPrefix(<<"RST">>, network[local])
               /\ network' = [ network EXCEPT ![local] = Tail(network[local])]
               /\ \/ connstate' = [connstate EXCEPT ![local] = "LISTEN"]
                  \/ connstate' = [connstate EXCEPT ![local] = "CLOSED"]
      <4>1. network[local] # <<>> /\ network[local][1] = "RST"
        BY SMTT("r30"), <2>5, <3>2, AgPrefix1
      <4>2. /\ connstate'[local] \in {"LISTEN", "CLOSED"}
            /\ connstate'[remote] = connstate[remote]
            /\ network'[local] = Tail(network[local])
            /\ network'[remote] = network[remote]
            /\ AgTypeOK'
        BY SMTT("r30"), <1>0, <2>2, <2>5, <3>2, <4>1 DEF AgTypeOK, AgStates, AgMsgs
      <4>. QED
        BY SMTT("r30"), <2>4, <2>5, <4>1, <4>2 DEF AgPairInv, AgPI, AgAllowedLast, AgLastOf, AgMsgs
    <3>. QED
      BY SMTT("r30"), <2>25, <3>1, <3>2 DEF Note3
  <2>. QED
    BY SMTT("r30"), <2>1, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15,
       <2>16, <2>17, <2>18, <2>19, <2>20, <2>21, <2>22, <2>23, <2>24, <2>25
<1>. QED
  BY SMTT("r30"), <1>1, <1>2
\* END AGENT HELPERS

THEOREM SpecImpliesInv == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_tcp/tcp_proof_SpecImpliesInv.tla
<1>1. Init => AgIndInv
  BY SMTT("r30"), AgInit
<1>2. AgIndInv /\ [Next]_vars => AgIndInv'
  BY SMTT("r30"), AgStep
<1>3. AgIndInv => Inv
  BY SMTT("r30"), AgIndImpliesInv
<1>. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_tcp/tcp_proof_SpecImpliesInv.tla
====
