---- MODULE Nano ----
EXTENDS NanoDefs

\* BEGIN AGENT HELPERS
LOCAL NanoTLAPS == INSTANCE TLAPS
\* END AGENT HELPERS

THEOREM Safety == Spec => TypeInvariant /\ SafetyInvariant
\* BEGIN AGENT PROOF tlaplus_examples_NanoBlockchain/Nano_Safety.tla
PROOF
  <1>1. Init => TypeInvariant
    BY NanoTLAPS!SMTT("r10") DEF Init, TypeInvariant, Ledger
  <1>2. Init => SafetyInvariant
    BY NanoTLAPS!SMTT("r10") DEF Init, SafetyInvariant, CryptographicInvariant
  <1>. QED
    BY <1>1, <1>2, NanoTLAPS!SMTT("r10") DEF Spec
\* END AGENT PROOF tlaplus_examples_NanoBlockchain/Nano_Safety.tla
====
