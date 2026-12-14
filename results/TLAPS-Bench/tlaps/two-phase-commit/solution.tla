---- MODULE TwoPhase_proof ----
EXTENDS TwoPhase_proofDefs

\* BEGIN AGENT HELPERS
TPAgentVars == <<rmState, tmState, tmPrepared, msgs>>

TPAgentCommitMsg == [type |-> "Commit"]
TPAgentAbortMsg == [type |-> "Abort"]
TPAgentPrepMsg(r) == [type |-> "Prepared", rm |-> r]

TPAgentTypeOK ==
  /\ rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
  /\ tmState \in {"init", "committed", "aborted"}
  /\ tmPrepared \subseteq RM

TPAgentInv ==
  /\ TPAgentTypeOK
  /\ \A r \in RM : rmState[r] = "committed" => TPAgentCommitMsg \in msgs
  /\ TPAgentCommitMsg \in msgs => tmState = "committed"
  /\ TPAgentAbortMsg \in msgs => tmState = "aborted"
  /\ TPAgentCommitMsg \in msgs =>
        \A r \in RM : rmState[r] \in {"prepared", "committed"}
  /\ \A r \in tmPrepared : TPAgentPrepMsg(r) \in msgs
  /\ \A r \in RM : TPAgentPrepMsg(r) \in msgs => rmState[r] # "working"
  /\ \A r \in RM : rmState[r] = "aborted" =>
        (TPAgentAbortMsg \in msgs \/ TPAgentPrepMsg(r) \notin msgs)
\* END AGENT HELPERS

THEOREM Consistency == TPSpec => []TC!TCConsistent
\* BEGIN AGENT PROOF tlaplus_examples_transaction_commit/TwoPhase_proof_Consistency.tla
<1>1. TPInit => TPAgentInv
  BY SMTT("r30") DEF TPInit, TPAgentInv, TPAgentTypeOK, TPAgentCommitMsg,
                     TPAgentAbortMsg, TPAgentPrepMsg
<1>2. TPAgentInv /\ [TPNext]_TPAgentVars => TPAgentInv'
  <2> SUFFICES ASSUME TPAgentInv, [TPNext]_TPAgentVars
               PROVE  TPAgentInv'
    OBVIOUS
  <2> USE DEF TPAgentInv, TPAgentTypeOK, TPAgentCommitMsg, TPAgentAbortMsg,
              TPAgentPrepMsg
  <2>1. CASE TMCommit
    BY <2>1, SMTT("r30") DEF TMCommit
  <2>2. CASE TMAbort
    BY <2>2, SMTT("r30") DEF TMAbort
  <2>3. ASSUME NEW r \in RM, TMRcvPrepared(r)
        PROVE  TPAgentInv'
    BY <2>3, SMTT("r30") DEF TMRcvPrepared
  <2>4. ASSUME NEW r \in RM, RMPrepare(r)
        PROVE  TPAgentInv'
    BY <2>4, SMTT("r30") DEF RMPrepare
  <2>5. ASSUME NEW r \in RM, RMChooseToAbort(r)
        PROVE  TPAgentInv'
    BY <2>5, SMTT("r30") DEF RMChooseToAbort
  <2>6. ASSUME NEW r \in RM, RMRcvCommitMsg(r)
        PROVE  TPAgentInv'
    BY <2>6, SMTT("r30") DEF RMRcvCommitMsg
  <2>7. ASSUME NEW r \in RM, RMRcvAbortMsg(r)
        PROVE  TPAgentInv'
    BY <2>7, SMTT("r30") DEF RMRcvAbortMsg
  <2>8. CASE UNCHANGED TPAgentVars
    BY <2>8, SMTT("r30") DEF TPAgentVars
  <2>9. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, Zenon DEF TPNext
<1>3. TPAgentInv => TC!TCConsistent
  BY SMTT("r30") DEF TPAgentInv, TPAgentTypeOK, TPAgentCommitMsg,
                     TC!TCConsistent
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF TPSpec, TPAgentVars
\* END AGENT PROOF tlaplus_examples_transaction_commit/TwoPhase_proof_Consistency.tla
====
