---- MODULE Registry ----
EXTENDS Naturals, Sequences
VARIABLES registered, journal, lastPosition
Init == /\ registered = {} /\ journal = <<>> /\ lastPosition = 0
Register(x) ==
  /\ x \notin registered
  /\ registered' = registered \cup {x}
  /\ journal' = Append(journal, x)
  /\ lastPosition' = Len(journal')
Next == \E x \in BOOLEAN : Register(x)
Seen(s, x) == \E i \in 1..2 : i \in DOMAIN s /\ s[i] = x
Position(s, x) == CHOOSE i \in 1..2 : i \in DOMAIN s /\ s[i] = x
Inv == /\ registered \subseteq BOOLEAN
       /\ journal \in Seq(BOOLEAN)
       /\ lastPosition \in Nat
       /\ \A x \in registered : Seen(journal, x)
       /\ \A x \in registered :
            Seen(journal, x) => Position(journal, x) \in DOMAIN journal
====
