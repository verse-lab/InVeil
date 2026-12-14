---- MODULE BufferedSmt ----
EXTENDS BufferedRandomAccessFileDefs, Integers
PortStateTypes ==
  /\ dirty \in BOOLEAN
  /\ length \in Int
  /\ curr \in Int
  /\ lo \in Int
  /\ diskPos \in Int
  /\ file_pointer \in Int
  /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
  /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
====
