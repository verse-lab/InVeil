---- MODULE GermanControlBenchmarks ----
EXTENDS GermanControlBenchmarksDefs

\* BEGIN AGENT HELPERS
LOCAL GcbTP == INSTANCE TLAPS

(***************************************************************************)
(* Inductive invariant for the German protocol (control part).            *)
(*   - every node that holds a copy, has a grant in flight, has an Inv    *)
(*     in flight, or has an InvAck in flight is recorded in shrSet;       *)
(*   - an InvAck in flight means the node already invalidated its copy;   *)
(*   - Inv / InvAck traffic only exists while a request that needs        *)
(*     invalidation is being served, and such nodes have left invSet;     *)
(*   - an exclusive copy or exclusive grant implies exGntd, and while     *)
(*     exGntd holds shrSet has at most one element.                       *)
(***************************************************************************)
GcbTypeOK ==
    /\ cache \in [NODE -> {"I", "S", "E"}]
    /\ chan1 \in [NODE -> {"Empty", "ReqS", "ReqE"}]
    /\ chan2 \in [NODE -> {"Empty", "Inv", "GntS", "GntE"}]
    /\ chan3 \in [NODE -> {"Empty", "InvAck"}]
    /\ invSet \in SUBSET NODE
    /\ shrSet \in SUBSET NODE
    /\ exGntd \in BOOLEAN
    /\ curCmd \in {"Empty", "ReqS", "ReqE"}
    /\ curPtr \in NODE \cup {NoNode}

GcbNodeInv(i) ==
    /\ chan2[i] \in {"GntS", "GntE"} => i \in shrSet
    /\ cache[i] # "I" => i \in shrSet
    /\ chan2[i] = "Inv" => i \in shrSet
    /\ chan3[i] = "InvAck" => i \in shrSet
    /\ chan3[i] = "InvAck" => (cache[i] = "I" /\ chan2[i] = "Empty")
    /\ (chan2[i] = "Inv" \/ chan3[i] = "InvAck") =>
           (curCmd = "ReqE" \/ (curCmd = "ReqS" /\ exGntd))
    /\ (chan2[i] = "Inv" \/ chan3[i] = "InvAck") => i \notin invSet
    /\ cache[i] = "E" => exGntd
    /\ chan2[i] = "GntE" => exGntd

GcbInv ==
    /\ GcbTypeOK
    /\ invSet \subseteq shrSet
    /\ \A i \in NODE : GcbNodeInv(i)
    /\ exGntd => \A j, k \in shrSet : j = k

LEMMA GcbInitInv == Init => GcbInv
  BY GcbTP!SMTT("r30") DEF Init, GcbInv, GcbTypeOK, GcbNodeInv

LEMMA GcbInvSafe == GcbInv => Coherence
  BY GcbTP!SMTT("r30") DEF GcbInv, GcbTypeOK, GcbNodeInv, Coherence

LEMMA GcbInvNext == GcbInv /\ [Next]_vars => GcbInv'
<1> SUFFICES ASSUME GcbInv, [Next]_vars PROVE GcbInv'
  BY GcbTP!SMTT("r5")
<1>1. CASE UNCHANGED vars
  BY <1>1, GcbTP!SMTT("r30") DEF vars, GcbInv, GcbTypeOK, GcbNodeInv
<1>2. ASSUME NEW i \in NODE, SendReq(i) PROVE GcbInv'
  BY <1>2, GcbTP!SMTT("r30") DEF SendReq, GcbInv, GcbTypeOK, GcbNodeInv
<1>3. ASSUME NEW i \in NODE, RecvReq(i) PROVE GcbInv'
  BY <1>3, GcbTP!SMTT("r30") DEF RecvReq, GcbInv, GcbTypeOK, GcbNodeInv
<1>4. ASSUME NEW i \in NODE, SendInv(i) PROVE GcbInv'
  BY <1>4, GcbTP!SMTT("r30") DEF SendInv, GcbInv, GcbTypeOK, GcbNodeInv
<1>5. ASSUME NEW i \in NODE, SendInvAck(i) PROVE GcbInv'
  BY <1>5, GcbTP!SMTT("r30") DEF SendInvAck, GcbInv, GcbTypeOK, GcbNodeInv
<1>6. ASSUME NEW i \in NODE, RecvInvAck(i) PROVE GcbInv'
  BY <1>6, GcbTP!SMTT("r30") DEF RecvInvAck, GcbInv, GcbTypeOK, GcbNodeInv
<1>7. ASSUME NEW i \in NODE, SendGnt(i) PROVE GcbInv'
  BY <1>7, GcbTP!SMTT("r30") DEF SendGnt, GcbInv, GcbTypeOK, GcbNodeInv
<1>8. ASSUME NEW i \in NODE, RecvGnt(i) PROVE GcbInv'
  BY <1>8, GcbTP!SMTT("r30") DEF RecvGnt, GcbInv, GcbTypeOK, GcbNodeInv
<1>9. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, GcbTP!SMTT("r30") DEF Next
\* END AGENT HELPERS

THEOREM Spec => []Coherence
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanControlBenchmarks_Coherence.tla
BY GcbInitInv, GcbInvNext, GcbInvSafe, GcbTP!PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanControlBenchmarks_Coherence.tla
====
