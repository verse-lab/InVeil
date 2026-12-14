---- MODULE MC_parity ----
EXTENDS MC_safety

ParityHash(val) == 0

\* Fail if the search reaches a choice on which the two runtimes can differ.
SingletonPick(s) ==
    CHOOSE x \in s : Assert(Cardinality(s) = 1, <<"Non-singleton Pick", s>>)

====
