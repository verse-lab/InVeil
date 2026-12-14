---- MODULE EWD998PCal_proof ----
EXTENDS EWD998PCal_proofDefs

\* BEGIN AGENT HELPERS
TokAtH(net, n, t) ==
  /\ t \in DOMAIN net[n]
  /\ t.type = "tok"
  /\ net[n][t] = 1
  /\ \A n2 \in Node : \A t2 \in DOMAIN net[n2] : t2.type = "tok" => (n2 = n /\ t2 = t)

NoTokH(net) == \A n2 \in Node : \A t2 \in DOMAIN net[n2] : t2.type # "tok"

LEMMA BagOfIffH ==
  ASSUME NEW S, NEW B
  PROVE  B \in BagOf(S) <=> (DOMAIN B \subseteq S /\ B \in [DOMAIN B -> Nat \ {0}])
BY SMTT("r10") DEF BagOf

LEMMA BagAddH ==
  ASSUME NEW S, NEW B \in BagOf(S), NEW x \in S
  PROVE  /\ BagAdd(B, x) \in BagOf(S)
         /\ DOMAIN BagAdd(B, x) = DOMAIN B \cup {x}
         /\ \A e \in DOMAIN B \ {x} : BagAdd(B, x)[e] = B[e]
         /\ x \notin DOMAIN B => BagAdd(B, x)[x] = 1
<1>1. DOMAIN B \subseteq S /\ B \in [DOMAIN B -> Nat \ {0}]
  BY BagOfIffH, SMTT("r10")
<1>2. CASE x \in DOMAIN B
  <2>1. BagAdd(B, x) = [e \in DOMAIN B |-> IF e=x THEN B[e]+1 ELSE B[e]]
    BY <1>2, SMTT("r10") DEF BagAdd
  <2>2. BagAdd(B, x) \in [DOMAIN BagAdd(B, x) -> Nat \ {0}] /\ DOMAIN BagAdd(B, x) \subseteq S
    BY <1>1, <1>2, <2>1, SMTT("r10")
  <2>3. QED BY <1>1, <1>2, <2>1, <2>2, BagOfIffH, SMTT("r10")
<1>3. CASE x \notin DOMAIN B
  <2>1. BagAdd(B, x) = [e \in DOMAIN B \union {x} |-> IF e=x THEN 1 ELSE B[e]]
    BY <1>3, SMTT("r10") DEF BagAdd
  <2>2. BagAdd(B, x) \in [DOMAIN BagAdd(B, x) -> Nat \ {0}] /\ DOMAIN BagAdd(B, x) \subseteq S
    BY <1>1, <1>3, <2>1, SMTT("r10")
  <2>3. QED BY <1>1, <1>3, <2>1, <2>2, BagOfIffH, SMTT("r10")
<1>4. QED BY <1>2, <1>3, SMTT("r10")

LEMMA BagRemoveH ==
  ASSUME NEW S, NEW B \in BagOf(S), NEW x
  PROVE  /\ BagRemove(B, x) \in BagOf(S)
         /\ DOMAIN BagRemove(B, x) \subseteq DOMAIN B
         /\ DOMAIN B \ {x} \subseteq DOMAIN BagRemove(B, x)
         /\ \A e \in DOMAIN B \ {x} : BagRemove(B, x)[e] = B[e]
         /\ (x \in DOMAIN B /\ B[x] = 1) => DOMAIN BagRemove(B, x) = DOMAIN B \ {x}
<1>1. DOMAIN B \subseteq S /\ B \in [DOMAIN B -> Nat \ {0}]
  BY BagOfIffH, SMTT("r10")
<1>2. CASE x \in DOMAIN B /\ B[x] = 1
  <2>1. BagRemove(B, x) = [e \in DOMAIN B \ {x} |-> B[e]]
    BY <1>2, SMTT("r10") DEF BagRemove
  <2>2. BagRemove(B, x) \in [DOMAIN BagRemove(B, x) -> Nat \ {0}] /\ DOMAIN BagRemove(B, x) \subseteq S
    BY <1>1, <1>2, <2>1, SMTT("r10")
  <2>3. QED BY <1>1, <1>2, <2>1, <2>2, BagOfIffH, SMTT("r10")
<1>3. CASE x \in DOMAIN B /\ B[x] # 1
  <2>1. BagRemove(B, x) = [e \in DOMAIN B |-> IF e=x THEN B[e]-1 ELSE B[e]]
    BY <1>3, SMTT("r10") DEF BagRemove
  <2>2. BagRemove(B, x) \in [DOMAIN BagRemove(B, x) -> Nat \ {0}] /\ DOMAIN BagRemove(B, x) \subseteq S
    BY <1>1, <1>3, <2>1, SMTT("r10")
  <2>3. QED BY <1>1, <1>3, <2>1, <2>2, BagOfIffH, SMTT("r10")
<1>4. CASE x \notin DOMAIN B
  <2>1. BagRemove(B, x) = B
    BY <1>4, SMTT("r10") DEF BagRemove
  <2>2. QED BY <1>4, <2>1, SMTT("r10")
<1>5. QED BY <1>2, <1>3, <1>4, SMTT("r10")

LEMMA NetAddPlH ==
  ASSUME NEW net \in [Node -> BagOf(Msg)], NEW n \in Node, NEW t, TokAtH(net, n, t),
         NEW to \in Node, NEW m \in Msg, m.type # "tok",
         NEW net2, net2 = [net EXCEPT ![to] = BagAdd(@, m)]
  PROVE  net2 \in [Node -> BagOf(Msg)] /\ TokAtH(net2, n, t)
<1>1. /\ BagAdd(net[to], m) \in BagOf(Msg)
      /\ DOMAIN BagAdd(net[to], m) = DOMAIN net[to] \cup {m}
      /\ \A e \in DOMAIN net[to] \ {m} : BagAdd(net[to], m)[e] = net[to][e]
  BY BagAddH, SMTT("r10")
<1>2. net2 \in [Node -> BagOf(Msg)]
  BY <1>1, SMTT("r10")
<1>3. TokAtH(net2, n, t)
  BY <1>1, SMTT("r10") DEF TokAtH
<1>4. QED BY <1>2, <1>3, SMTT("r10")

LEMMA NetRemovePlH ==
  ASSUME NEW net \in [Node -> BagOf(Msg)], NEW n \in Node, NEW t, TokAtH(net, n, t),
         NEW to \in Node, NEW m, m.type # "tok",
         NEW net2, net2 = [net EXCEPT ![to] = BagRemove(@, m)]
  PROVE  net2 \in [Node -> BagOf(Msg)] /\ TokAtH(net2, n, t)
<1>1. /\ BagRemove(net[to], m) \in BagOf(Msg)
      /\ DOMAIN BagRemove(net[to], m) \subseteq DOMAIN net[to]
      /\ DOMAIN net[to] \ {m} \subseteq DOMAIN BagRemove(net[to], m)
      /\ \A e \in DOMAIN net[to] \ {m} : BagRemove(net[to], m)[e] = net[to][e]
  BY BagRemoveH, SMTT("r10")
<1>2. net2 \in [Node -> BagOf(Msg)]
  BY <1>1, SMTT("r10")
<1>3. TokAtH(net2, n, t)
  BY <1>1, SMTT("r10") DEF TokAtH
<1>4. QED BY <1>2, <1>3, SMTT("r10")

LEMMA NetRemoveTokH ==
  ASSUME NEW net \in [Node -> BagOf(Msg)], NEW n \in Node, NEW t, TokAtH(net, n, t),
         NEW net1, net1 = [net EXCEPT ![n] = BagRemove(@, t)]
  PROVE  net1 \in [Node -> BagOf(Msg)] /\ NoTokH(net1)
<1>1. /\ BagRemove(net[n], t) \in BagOf(Msg)
      /\ DOMAIN BagRemove(net[n], t) = DOMAIN net[n] \ {t}
  BY BagRemoveH, SMTT("r10") DEF TokAtH
<1>2. net1 \in [Node -> BagOf(Msg)]
  BY <1>1, SMTT("r10")
<1>3. NoTokH(net1)
  BY <1>1, SMTT("r10") DEF NoTokH, TokAtH
<1>4. QED BY <1>2, <1>3, SMTT("r10")

LEMMA NetAddTokH ==
  ASSUME NEW net \in [Node -> BagOf(Msg)], NoTokH(net), NEW to \in Node, NEW m \in TMsg,
         NEW net2, net2 = [net EXCEPT ![to] = BagAdd(@, m)]
  PROVE  net2 \in [Node -> BagOf(Msg)] /\ TokAtH(net2, to, m)
<1>1. m \in Msg /\ m.type = "tok"
  BY SMTT("r10") DEF Msg, TMsg
<1>2. m \notin DOMAIN net[to]
  BY <1>1, SMTT("r10") DEF NoTokH
<1>3. /\ BagAdd(net[to], m) \in BagOf(Msg)
      /\ DOMAIN BagAdd(net[to], m) = DOMAIN net[to] \cup {m}
      /\ BagAdd(net[to], m)[m] = 1
  BY <1>1, <1>2, BagAddH, SMTT("r10")
<1>4. net2 \in [Node -> BagOf(Msg)]
  BY <1>3, SMTT("r10")
<1>5. TokAtH(net2, to, m)
  BY <1>1, <1>3, SMTT("r10") DEF TokAtH, NoTokH
<1>6. QED BY <1>4, <1>5, SMTT("r10")

LEMMA NetPassH ==
  ASSUME NEW net \in [Node -> BagOf(Msg)], NEW n \in Node, NEW t, TokAtH(net, n, t),
         NEW to \in Node, NEW m \in TMsg,
         NEW net2, net2 = passMsg(net, n, t, to, m)
  PROVE  net2 \in [Node -> BagOf(Msg)] /\ TokAtH(net2, to, m)
<1> DEFINE net1 == [net EXCEPT ![n] = BagRemove(@, t)]
<1>1. net1 \in [Node -> BagOf(Msg)] /\ NoTokH(net1)
  BY NetRemoveTokH, SMTT("r10")
<1>2. net2 = [net1 EXCEPT ![to] = BagAdd(@, m)]
  BY SMTT("r10") DEF passMsg
<1>3. QED BY <1>1, <1>2, NetAddTokH, SMTT("r10")
\* END AGENT HELPERS

THEOREM InitRefinement == Init => EWD998!Init
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/EWD998PCal_proof_InitRefinement.tla
<1> SUFFICES ASSUME Init PROVE EWD998!Init
  BY SMTT("r10")
<1> USE NAssumption
<1> DEFINE tokM == [type|-> "tok", q |-> 0, color |-> "black"]
<1>0. 0 \in Node
  BY SMTT("r10") DEF Node
<1>1. network = [n \in Node |-> IF n = Initiator THEN SetToBag({tokM}) ELSE EmptyBag]
  BY SMTT("r10") DEF Init
<1>2. \A n \in Node : DOMAIN network[n] = IF n = 0 THEN {tokM} ELSE {}
  BY <1>1, SMTT("r10") DEF SetToBag, EmptyBag, Initiator
<1>3. pending = [i \in Node |-> 0]
  <2>1. \A n \in Node : [type |-> "pl"] \notin DOMAIN network[n]
    BY <1>2, SMTT("r10")
  <2>2. QED BY <2>1, SMTT("r10") DEF pending
<1>4. token = [pos |-> 0, q |-> 0, color |-> "black"]
  <2> DEFINE tpos == CHOOSE i \in Node : \E m \in DOMAIN network[i]: m.type = "tok"
  <2> DEFINE tk == CHOOSE m \in DOMAIN network[tpos] : m.type = "tok"
  <2>1. tpos = 0
    <3>1. \E m \in DOMAIN network[0]: m.type = "tok"
      BY <1>0, <1>2, SMTT("r10")
    <3>2. \A i \in Node : (\E m \in DOMAIN network[i]: m.type = "tok") => i = 0
      BY <1>2, SMTT("r10")
    <3>3. QED BY <1>0, <3>1, <3>2, SMTT("r10")
  <2>2. token = [pos |-> tpos, q |-> tk.q, color |-> tk.color]
    BY ZenonT(60) DEF token
  <2> HIDE DEF tpos
  <2>3. DOMAIN network[tpos] = {tokM}
    BY <2>1, <1>0, <1>2, SMTT("r10")
  <2>4. tk = tokM
    BY <2>3, SMTT("r10")
  <2> HIDE DEF tk
  <2>5. QED BY <2>1, <2>2, <2>4, SMTT("r10")
<1>5. EWD998!Node = Node
  BY SMTT("r10") DEF EWD998!Node, Node
<1>6. QED
  BY <1>0, <1>3, <1>4, <1>5, SMTT("r10") DEF Init, EWD998!Init, EWD998!Color
\* END AGENT PROOF tlaplus_examples_ewd998/EWD998PCal_proof_InitRefinement.tla

THEOREM TypeCorrect == Spec => []PCalTypeOK
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/EWD998PCal_proof_TypeCorrect.tla
<1> USE NAssumption
<1>1. Init => PCalTypeOK
  <2> SUFFICES ASSUME Init PROVE PCalTypeOK
    BY SMTT("r10")
  <2> DEFINE tokM == [type|-> "tok", q |-> 0, color |-> "black"]
  <2>1. tokM \in Msg /\ tokM.type = "tok"
    BY SMTT("r10") DEF Msg, TMsg, ColorSet
  <2>2. 0 \in Node
    BY SMTT("r10") DEF Node
  <2>3. network = [n \in Node |-> IF n = Initiator THEN SetToBag({tokM}) ELSE EmptyBag]
    BY SMTT("r10") DEF Init
  <2>4. \A n \in Node : network[n] = IF n = 0 THEN [e \in {tokM} |-> 1] ELSE [e \in {} |-> 1]
    BY <2>3, SMTT("r10") DEF SetToBag, EmptyBag, Initiator
  <2>5. \A n \in Node : network[n] \in BagOf(Msg)
    <3> SUFFICES ASSUME NEW n \in Node PROVE network[n] \in BagOf(Msg)
      BY SMTT("r10")
    <3>1. DOMAIN network[n] \subseteq Msg /\ network[n] \in [DOMAIN network[n] -> Nat \ {0}]
      BY <2>1, <2>4, SMTT("r10")
    <3>2. QED BY <3>1, BagOfIffH, SMTT("r10")
  <2>6. network \in [Node -> BagOf(Msg)]
    BY <2>3, <2>5, SMTT("r10")
  <2>7. TokAtH(network, 0, tokM)
    BY <2>1, <2>2, <2>4, SMTT("r10") DEF TokAtH
  <2>8. QED BY <2>2, <2>6, <2>7, SMTT("r10") DEF Init, PCalTypeOK, NetworkOK, TokAtH, ColorSet
<1>2. PCalTypeOK /\ [Next]_vars => PCalTypeOK'
  <2> SUFFICES ASSUME PCalTypeOK, [Next]_vars PROVE PCalTypeOK'
    BY SMTT("r10")
  <2>0. /\ network \in [Node -> BagOf(Msg)]
        /\ \E n \in Node : \E t : TokAtH(network, n, t)
    BY SMTT("r10") DEF PCalTypeOK, NetworkOK, TokAtH
  <2> PICK n0 \in Node : \E t : TokAtH(network, n0, t)
    BY <2>0, SMTT("r10")
  <2> PICK t0 : TokAtH(network, n0, t0)
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF PCalTypeOK, NetworkOK, vars
  <2>2. ASSUME NEW self \in Node, node(self) PROVE PCalTypeOK'
    <3>1. CASE /\ active[self]
               /\ \E to \in Node \ {self}:
                    network' = sendMsg(network, to, [type|-> "pl"])
               /\ counter' = [counter EXCEPT ![self] = counter[self] + 1]
               /\ UNCHANGED <<active, color>>
      <4>1. PICK to \in Node \ {self} : network' = sendMsg(network, to, [type|-> "pl"])
        BY <3>1, SMTT("r10")
      <4>2. [type |-> "pl"] \in Msg /\ [type |-> "pl"].type # "tok"
        BY SMTT("r10") DEF Msg, PMsg
      <4>3. network' \in [Node -> BagOf(Msg)] /\ TokAtH(network', n0, t0)
        BY <4>1, <4>2, <2>0, NetAddPlH, SMTT("r10") DEF sendMsg
      <4>4. counter' \in [Node -> Int]
        BY <3>1, SMTT("r10") DEF PCalTypeOK
      <4>5. QED BY <3>1, <4>3, <4>4, SMTT("r10") DEF PCalTypeOK, NetworkOK, TokAtH
    <3>2. CASE \E msg \in pendingMsgs(network, self):
                 /\ msg.type = "pl"
                 /\ counter' = [counter EXCEPT ![self] = counter[self] - 1]
                 /\ active' = [active EXCEPT ![self] = TRUE]
                 /\ color' = [color EXCEPT ![self] = "black"]
                 /\ network' = dropMsg(network, self, msg)
      <4>1. PICK msg \in pendingMsgs(network, self):
                 /\ msg.type = "pl"
                 /\ counter' = [counter EXCEPT ![self] = counter[self] - 1]
                 /\ active' = [active EXCEPT ![self] = TRUE]
                 /\ color' = [color EXCEPT ![self] = "black"]
                 /\ network' = dropMsg(network, self, msg)
        BY <3>2, SMTT("r10")
      <4>2. network' \in [Node -> BagOf(Msg)] /\ TokAtH(network', n0, t0)
        BY <4>1, <2>0, NetRemovePlH, SMTT("r10") DEF dropMsg
      <4>3. /\ counter' \in [Node -> Int]
            /\ active' \in [Node -> BOOLEAN]
            /\ color' \in [Node -> ColorSet]
        BY <4>1, SMTT("r10") DEF PCalTypeOK, ColorSet
      <4>4. QED BY <4>2, <4>3, SMTT("r10") DEF PCalTypeOK, NetworkOK, TokAtH
    <3>3. CASE /\ active' = [active EXCEPT ![self] = FALSE]
               /\ UNCHANGED <<network, color, counter>>
      <4>1. active' \in [Node -> BOOLEAN]
        BY <3>3, SMTT("r10") DEF PCalTypeOK
      <4>2. QED BY <3>3, <4>1, SMTT("r10") DEF PCalTypeOK, NetworkOK
    <3>4. CASE /\ self # Initiator
               /\ \E tok \in pendingMsgs(network, self):
                    /\ tok.type = "tok" /\ ~active[self]
                    /\ network' = passMsg(network, self, tok, self-1, [type|-> "tok", q |-> tok.q + counter[self], color |-> (IF color[self] = "black" THEN "black" ELSE tok.color)])
                    /\ color' = [color EXCEPT ![self] = "white"]
               /\ UNCHANGED <<active, counter>>
      <4>1. PICK tok \in pendingMsgs(network, self):
                    /\ tok.type = "tok" /\ ~active[self]
                    /\ network' = passMsg(network, self, tok, self-1, [type|-> "tok", q |-> tok.q + counter[self], color |-> (IF color[self] = "black" THEN "black" ELSE tok.color)])
                    /\ color' = [color EXCEPT ![self] = "white"]
        BY <3>4, SMTT("r10")
      <4>2. self = n0 /\ tok = t0
        BY <4>1, SMTT("r10") DEF TokAtH, pendingMsgs
      <4>3. tok \in TMsg
        BY <4>1, <2>0, BagOfIffH, SMTT("r10") DEF pendingMsgs, Msg, PMsg
      <4>4. [type|-> "tok", q |-> tok.q + counter[self], color |-> (IF color[self] = "black" THEN "black" ELSE tok.color)] \in TMsg
        BY <4>3, SMTT("r10") DEF TMsg, PCalTypeOK, ColorSet
      <4>5. self - 1 \in Node
        BY <3>4, SMTT("r10") DEF Node, Initiator
      <4>6. network' \in [Node -> BagOf(Msg)] /\ TokAtH(network', self - 1, [type|-> "tok", q |-> tok.q + counter[self], color |-> (IF color[self] = "black" THEN "black" ELSE tok.color)])
        BY <4>1, <4>2, <4>4, <4>5, <2>0, NetPassH, SMTT("r10")
      <4>7. color' \in [Node -> ColorSet]
        BY <4>1, SMTT("r10") DEF PCalTypeOK, ColorSet
      <4>8. QED BY <3>4, <4>5, <4>6, <4>7, SMTT("r10") DEF PCalTypeOK, NetworkOK, TokAtH
    <3>5. CASE /\ self = Initiator
               /\ \E tok \in pendingMsgs(network, self):
                    /\ tok.type = "tok" /\ (color[self] = "black" \/ tok.q + counter[self] # 0 \/ tok.color = "black")
                    /\ network' = passMsg(network, self, tok, N-1, [type|-> "tok", q |-> 0, color |-> "white"])
                    /\ color' = [color EXCEPT ![self] = "white"]
               /\ UNCHANGED <<active, counter>>
      <4>1. PICK tok \in pendingMsgs(network, self):
                    /\ tok.type = "tok" /\ (color[self] = "black" \/ tok.q + counter[self] # 0 \/ tok.color = "black")
                    /\ network' = passMsg(network, self, tok, N-1, [type|-> "tok", q |-> 0, color |-> "white"])
                    /\ color' = [color EXCEPT ![self] = "white"]
        BY <3>5, SMTT("r10")
      <4>2. self = n0 /\ tok = t0
        BY <4>1, SMTT("r10") DEF TokAtH, pendingMsgs
      <4>4. [type|-> "tok", q |-> 0, color |-> "white"] \in TMsg
        BY SMTT("r10") DEF TMsg, ColorSet
      <4>5. N - 1 \in Node
        BY SMTT("r10") DEF Node
      <4>6. network' \in [Node -> BagOf(Msg)] /\ TokAtH(network', N - 1, [type|-> "tok", q |-> 0, color |-> "white"])
        BY <4>1, <4>2, <4>4, <4>5, <2>0, NetPassH, SMTT("r10")
      <4>7. color' \in [Node -> ColorSet]
        BY <4>1, SMTT("r10") DEF PCalTypeOK, ColorSet
      <4>8. QED BY <3>5, <4>5, <4>6, <4>7, SMTT("r10") DEF PCalTypeOK, NetworkOK, TokAtH
    <3>6. QED BY <2>2, <3>1, <3>2, <3>3, <3>4, <3>5, SMTT("r10") DEF node
  <2>3. QED BY <2>1, <2>2, SMTT("r10") DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_ewd998/EWD998PCal_proof_TypeCorrect.tla
====
