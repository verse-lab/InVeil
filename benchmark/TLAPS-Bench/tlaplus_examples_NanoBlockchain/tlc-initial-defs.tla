Stutter == UNCHANGED <<lastHash, distributedLedger, received>>
FiniteKeyPair == [k \in PrivateKey |-> CHOOSE p \in PublicKey : TRUE]
FiniteOwnership == [n \in Node |-> CHOOSE k \in PrivateKey : TRUE]
FiniteCalculateHash(data, old, new) == FALSE
FiniteNoHash == "no-hash"
FiniteNoBlock == "no-block"
