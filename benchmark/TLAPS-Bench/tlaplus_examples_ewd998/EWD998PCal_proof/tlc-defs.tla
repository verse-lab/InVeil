InVeilInitNext == UNCHANGED vars
InVeilInitProjection == EWD998!Init

\* Check BagOf by inspecting the function's own domain instead of enumerating Msg.
InVeilPCalTypeOK ==
  /\ active \in [Node -> BOOLEAN]
  /\ color \in [Node -> ColorSet]
  /\ counter \in [Node -> Int]
  /\ DOMAIN network = Node
  /\ \A n \in Node:
       /\ IsABag(network[n])
       /\ \A msg \in DOMAIN network[n]: msg \in Msg
  /\ \E n \in Node: \E t \in DOMAIN network[n]:
       /\ t.type = "tok"
       /\ network[n][t] = 1
       /\ \A n2 \in Node: \A t2 \in DOMAIN network[n2]:
            t2.type = "tok" => (n2 = n /\ t2 = t)
