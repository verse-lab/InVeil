---- MODULE Termination_proof ----
EXTENDS Termination_proofDefs

\* BEGIN AGENT HELPERS
TrmTypeOK ==
  /\ s \in [P \X P -> Int]
  /\ r \in [P \X P -> Int]
  /\ ds \in [P \X P -> Int]
  /\ dr \in [P \X P -> Int]
  /\ visited \subseteq P
  /\ terminated \in BOOLEAN

TrmRleS == \A p, q \in P : r[<<p,q>>] <= s[<<p,q>>]
TrmDRleR == \A p, q \in P : dr[<<p,q>>] <= r[<<p,q>>]
TrmClean(p) == \A q \in P : r[<<q,p>>] = dr[<<q,p>>]
TrmDirty(p) == p \in visited /\ ~TrmClean(p)
TrmCleanS == \A p \in visited : TrmClean(p) => \A q \in P : s[<<p,q>>] = ds[<<p,q>>]
TrmTerm == terminated => (visited = P /\ Consistent(P))
TrmWit(q, p, S) == /\ r[<<q,p>>] > dr[<<q,p>>]
                   /\ (ds[<<q,p>>] # dr[<<q,p>>] \/ q \notin visited \/ q \notin S)
TrmSub == \A S \in SUBSET P : (S # {} /\ \A p \in S : TrmDirty(p)) =>
             \E p \in S : \E q \in P : TrmWit(q, p, S)
TrmInv == TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub

LEMMA TrmInitL == Init => TrmInv
<1>. SUFFICES ASSUME Init PROVE TrmInv
  BY Zenon
<1>1. TrmTypeOK
  BY SMTT("r30") DEF Init, TrmTypeOK
<1>2. TrmRleS
  <2>. SUFFICES ASSUME NEW p \in P, NEW q \in P PROVE r[<<p,q>>] <= s[<<p,q>>]
    BY Zenon DEF TrmRleS
  <2>1. <<p,q>> \in P \X P
    BY Zenon
  <2>2. r[<<p,q>>] = 0
    BY <2>1, SMTT("r30") DEF Init
  <2>3. PICK pq \in P \X P : /\ s[pq] = 1
                             /\ \A rs \in P \X P : rs # pq => s[rs] = 0
    BY Zenon DEF Init
  <2>4. s[<<p,q>>] \in {0, 1}
    BY <2>1, <2>3, SMTT("r30")
  <2>. QED
    BY <2>2, <2>4, SMTT("r30")
<1>3. TrmDRleR
  BY SMTT("r30") DEF Init, TrmDRleR
<1>4. TrmCleanS
  BY SMTT("r30") DEF Init, TrmCleanS
<1>5. TrmTerm
  BY SMTT("r30") DEF Init, TrmTerm
<1>6. TrmSub
  BY SMTT("r30") DEF Init, TrmSub, TrmDirty
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, Zenon DEF TrmInv

LEMMA TrmVisitL ==
  ASSUME TrmInv,
         visited # P \/ ~Consistent(P),
         NEW x \in P,
         ds' = [t \in P \X P |-> IF t[1] = x THEN s[t] ELSE ds[t]],
         dr' = [t \in P \X P |-> IF t[2] = x THEN r[t] ELSE dr[t]],
         visited' = (visited \union {x}),
         terminated' = terminated,
         s' = s,
         r' = r
  PROVE  TrmInv'
<1>0. TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub
  BY Zenon DEF TrmInv
<1>1. \A a, b \in P : ds'[<<a,b>>] = IF a = x THEN s[<<a,b>>] ELSE ds[<<a,b>>]
  BY SMTT("r30")
<1>2. \A a, b \in P : dr'[<<a,b>>] = IF b = x THEN r[<<a,b>>] ELSE dr[<<a,b>>]
  BY SMTT("r30")
<1>3. TrmTypeOK'
  BY <1>0, SMTT("r30") DEF TrmTypeOK
<1>4. TrmRleS'
  BY <1>0, SMTT("r30") DEF TrmRleS
<1>5. TrmDRleR'
  BY <1>0, <1>2, SMTT("r30") DEF TrmDRleR, TrmTypeOK
<1>6. \A p \in P : TrmClean(p)' <=> (p = x \/ TrmClean(p))
  BY <1>0, <1>2, SMTT("r30") DEF TrmClean, TrmTypeOK
<1>7. TrmCleanS'
  BY <1>0, <1>1, <1>6, SMTT("r30") DEF TrmCleanS, TrmTypeOK
<1>8. TrmTerm'
  BY <1>0, SMTT("r30") DEF TrmTerm
<1>9. TrmSub'
  <2>. SUFFICES ASSUME NEW S \in SUBSET P, S # {}, \A p \in S : TrmDirty(p)'
                PROVE \E p \in S : \E q \in P : TrmWit(q, p, S)'
    BY Zenon DEF TrmSub
  <2>1. \A p \in S : p # x /\ TrmDirty(p)
    BY <1>6, SMTT("r30") DEF TrmDirty
  <2>2. PICK p \in S, q \in P : TrmWit(q, p, S)
    BY <1>0, <2>1, Zenon DEF TrmSub
  <2>3. p # x
    BY <2>1, SMTT("r30")
  <2>4. TrmWit(q, p, S)'
    <3>1. r[<<q,p>>] > dr[<<q,p>>]
      BY <2>2, SMTT("r30") DEF TrmWit
    <3>2. dr'[<<q,p>>] = dr[<<q,p>>]
      BY <1>2, <2>3, SMTT("r30")
    <3>3. CASE q = x
      <4>1. ds'[<<q,p>>] = s[<<q,p>>]
        BY <1>1, <3>3, SMTT("r30")
      <4>2. s[<<q,p>>] >= r[<<q,p>>]
        BY <1>0, SMTT("r30") DEF TrmRleS
      <4>. QED
        BY <1>0, <3>1, <3>2, <4>1, <4>2, SMTT("r30") DEF TrmWit, TrmTypeOK
    <3>4. CASE q # x
      <4>1. ds'[<<q,p>>] = ds[<<q,p>>]
        BY <1>1, <3>4, SMTT("r30")
      <4>. QED
        BY <2>2, <3>1, <3>2, <4>1, <3>4, SMTT("r30") DEF TrmWit
    <3>. QED
      BY <3>3, <3>4, SMTT("r30")
  <2>. QED
    BY <2>4, SMTT("r30")
<1>. QED
  BY <1>3, <1>4, <1>5, <1>7, <1>8, <1>9, Zenon DEF TrmInv

LEMMA TrmFinishL ==
  ASSUME TrmInv,
         visited = P,
         Consistent(P),
         terminated' = TRUE,
         ds' = ds,
         dr' = dr,
         visited' = visited,
         s' = s,
         r' = r
  PROVE  TrmInv'
<1>0. TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub
  BY Zenon DEF TrmInv
<1>1. TrmTypeOK'
  BY <1>0, SMTT("r30") DEF TrmTypeOK
<1>2. TrmRleS' /\ TrmDRleR' /\ TrmCleanS'
  BY <1>0, SMTT("r30") DEF TrmRleS, TrmDRleR, TrmCleanS, TrmClean
<1>3. TrmTerm'
  BY SMTT("r30") DEF TrmTerm, Consistent
<1>4. TrmSub'
  BY <1>0, SMTT("r30") DEF TrmSub, TrmWit, TrmDirty, TrmClean
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, Zenon DEF TrmInv

LEMMA TrmStutterL ==
  ASSUME TrmInv, UNCHANGED vars
  PROVE  TrmInv'
<1>0. TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub
  BY Zenon DEF TrmInv
<1>1. /\ s' = s /\ r' = r /\ ds' = ds /\ dr' = dr
      /\ visited' = visited /\ terminated' = terminated
  BY Zenon DEF vars
<1>2. TrmTypeOK' /\ TrmRleS' /\ TrmDRleR' /\ TrmCleanS'
  BY <1>0, <1>1, SMTT("r30") DEF TrmTypeOK, TrmRleS, TrmDRleR, TrmCleanS, TrmClean
<1>3. TrmTerm'
  BY <1>0, <1>1, SMTT("r30") DEF TrmTerm, Consistent
<1>4. TrmSub'
  BY <1>0, <1>1, SMTT("r30") DEF TrmSub, TrmWit, TrmDirty, TrmClean
<1>. QED
  BY <1>2, <1>3, <1>4, Zenon DEF TrmInv

LEMMA TrmProcL ==
  ASSUME TrmInv,
         NEW x \in P,
         NEW y \in P \ {x},
         NumPending(y, x) > 0,
         r' = [r EXCEPT ![<<y,x>>] = @ + 1],
         NEW Q \in SUBSET (P \ {x}),
         s' = [t \in P \X P |-> IF t[1] = x /\ t[2] \in Q THEN s[t]+1 ELSE s[t]],
         ds' = ds,
         dr' = dr,
         visited' = visited,
         terminated' = terminated
  PROVE  TrmInv'
<1>0. TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub
  BY Zenon DEF TrmInv
<1>1. \A a, b \in P : r'[<<a,b>>] = IF a = y /\ b = x THEN r[<<a,b>>] + 1 ELSE r[<<a,b>>]
  BY <1>0, SMTT("r30") DEF TrmTypeOK
<1>2. \A a, b \in P : s'[<<a,b>>] = IF a = x /\ b \in Q THEN s[<<a,b>>] + 1 ELSE s[<<a,b>>]
  BY SMTT("r30")
<1>3. TrmTypeOK'
  BY <1>0, SMTT("r30") DEF TrmTypeOK
<1>4. TrmRleS'
  BY <1>0, <1>1, <1>2, SMTT("r30") DEF TrmRleS, TrmTypeOK, NumPending
<1>5. \A a, b \in P : r[<<a,b>>] <= r'[<<a,b>>]
  BY <1>0, <1>1, SMTT("r30") DEF TrmTypeOK
<1>6. TrmDRleR'
  BY <1>0, <1>5, SMTT("r30") DEF TrmDRleR, TrmTypeOK
<1>7. \A p \in P \ {x} : TrmClean(p)' <=> TrmClean(p)
  BY <1>1, SMTT("r30") DEF TrmClean
<1>8. ~TrmClean(x)'
  BY <1>0, <1>1, SMTT("r30") DEF TrmClean, TrmDRleR, TrmTypeOK
<1>9. TrmCleanS'
  <2>. SUFFICES ASSUME NEW p \in visited', TrmClean(p)', NEW q \in P
                PROVE s'[<<p,q>>] = ds'[<<p,q>>]
    BY Zenon DEF TrmCleanS
  <2>1. p \in P /\ p # x
    BY <1>0, <1>8, SMTT("r30") DEF TrmTypeOK
  <2>2. TrmClean(p)
    BY <1>7, <2>1, SMTT("r30")
  <2>3. s[<<p,q>>] = ds[<<p,q>>]
    BY <1>0, <2>2, SMTT("r30") DEF TrmCleanS
  <2>4. s'[<<p,q>>] = s[<<p,q>>]
    BY <1>2, <2>1, SMTT("r30")
  <2>. QED
    BY <2>3, <2>4, SMTT("r30")
<1>10. TrmTerm'
  BY <1>0, SMTT("r30") DEF TrmTerm, Consistent
<1>11. TrmSub'
  <2>. SUFFICES ASSUME NEW S \in SUBSET P, S # {}, \A p \in S : TrmDirty(p)'
                PROVE \E p \in S : \E q \in P : TrmWit(q, p, S)'
    BY Zenon DEF TrmSub
  <2>1. ASSUME NEW S0 \in SUBSET P, NEW p \in S0, NEW q \in P, TrmWit(q, p, S0)
        PROVE  /\ r'[<<q,p>>] > dr'[<<q,p>>]
               /\ ds'[<<q,p>>] = ds[<<q,p>>]
               /\ (q \notin visited) = (q \notin visited')
    BY <2>1, <1>0, <1>5, SMTT("r30") DEF TrmWit, TrmTypeOK
  <2>2. CASE \A p \in S : TrmDirty(p)
    <3>1. PICK p \in S, q \in P : TrmWit(q, p, S)
      BY <1>0, <2>2, Zenon DEF TrmSub
    <3>2. TrmWit(q, p, S)'
      BY <3>1, <2>1, Zenon DEF TrmWit
    <3>. QED
      BY <3>2, SMTT("r30")
  <2>3. CASE ~\A p \in S : TrmDirty(p)
    <3>1. PICK z \in S : ~TrmDirty(z)
      BY <2>3, SMTT("r30")
    <3>2. z = x
      BY <3>1, <1>7, SMTT("r30") DEF TrmDirty
    <3>3. x \in S /\ x \in visited /\ TrmClean(x)
      BY <3>1, <3>2, Zenon DEF TrmDirty
    <3>4. CASE S = {x}
      <4>1. r'[<<y,x>>] = r[<<y,x>>] + 1
        BY <1>1, SMTT("r30")
      <4>2. r[<<y,x>>] = dr[<<y,x>>]
        BY <3>3, SMTT("r30") DEF TrmClean
      <4>3. TrmWit(y, x, S)'
        BY <4>1, <4>2, <3>4, <1>0, SMTT("r30") DEF TrmWit, TrmTypeOK
      <4>. QED
        BY <4>3, <3>3, SMTT("r30")
    <3>5. CASE S # {x}
      <4>. DEFINE S0 == S \ {x}
      <4>1. S0 \in SUBSET P /\ S0 # {}
        BY <3>5, SMTT("r30")
      <4>2. \A p \in S0 : TrmDirty(p)
        BY <1>7, SMTT("r30") DEF TrmDirty
      <4>3. PICK p \in S0, q \in P : TrmWit(q, p, S0)
        BY <1>0, <4>1, <4>2, Zenon DEF TrmSub
      <4>4. r'[<<q,p>>] > dr'[<<q,p>>] /\ ds'[<<q,p>>] = ds[<<q,p>>]
            /\ (q \notin visited) = (q \notin visited')
        BY <4>1, <4>3, <2>1, SMTT("r30")
      <4>5. CASE q = x
        <5>1. s[<<x,p>>] = ds[<<x,p>>]
          BY <3>3, <1>0, SMTT("r30") DEF TrmCleanS
        <5>2. r[<<x,p>>] <= s[<<x,p>>]
          BY <1>0, SMTT("r30") DEF TrmRleS
        <5>3. r[<<x,p>>] > dr[<<x,p>>]
          BY <4>3, <4>5, SMTT("r30") DEF TrmWit
        <5>4. ds'[<<q,p>>] # dr'[<<q,p>>]
          BY <5>1, <5>2, <5>3, <4>5, <1>0, SMTT("r30") DEF TrmTypeOK
        <5>. QED
          BY <4>4, <5>4, SMTT("r30") DEF TrmWit
      <4>6. CASE q # x
        BY <4>3, <4>4, <4>6, SMTT("r30") DEF TrmWit
      <4>. QED
        BY <4>5, <4>6, SMTT("r30")
    <3>. QED
      BY <3>4, <3>5, SMTT("r30")
  <2>. QED
    BY <2>2, <2>3, SMTT("r30")
<1>. QED
  BY <1>3, <1>4, <1>6, <1>9, <1>10, <1>11, Zenon DEF TrmInv

LEMMA TrmNextL == TrmInv /\ [Next]_vars => TrmInv'
<1>. SUFFICES ASSUME TrmInv, [Next]_vars PROVE TrmInv'
  BY Zenon
<1>1. CASE daemon
  <2>1. CASE visited # P \/ ~Consistent(P)
    <3>1. PICK x \in P :
            /\ ds' = [t \in P \X P |-> IF t[1] = x THEN s[t] ELSE ds[t]]
            /\ dr' = [t \in P \X P |-> IF t[2] = x THEN r[t] ELSE dr[t]]
            /\ visited' = (visited \union {x})
            /\ UNCHANGED terminated
      BY <1>1, <2>1, Zenon DEF daemon
    <3>2. s' = s /\ r' = r
      BY <1>1, Zenon DEF daemon
    <3>. QED
      BY <2>1, <3>1, <3>2, TrmVisitL, SMTT("r30")
  <2>2. CASE ~(visited # P \/ ~Consistent(P))
    <3>1. /\ terminated' = TRUE
          /\ UNCHANGED << ds, dr, visited >>
          /\ UNCHANGED << s, r >>
      BY <1>1, <2>2, Zenon DEF daemon
    <3>. QED
      BY <2>2, <3>1, TrmFinishL, SMTT("r30")
  <2>. QED
    BY <2>1, <2>2, SMTT("r30")
<1>2. ASSUME NEW x \in P, process(x) PROVE TrmInv'
  <2>1. PICK y \in P \ {x} : /\ NumPending(y, x) > 0
                             /\ r' = [r EXCEPT ![<<y,x>>] = @ + 1]
    BY <1>2, Zenon DEF process
  <2>2. PICK Q \in SUBSET (P \ {x}) :
          s' = [t \in P \X P |-> IF t[1] = x /\ t[2] \in Q THEN s[t]+1 ELSE s[t]]
    BY <1>2, Zenon DEF process
  <2>3. UNCHANGED << ds, dr, visited, terminated >>
    BY <1>2, Zenon DEF process
  <2>. QED
    BY <2>1, <2>2, <2>3, TrmProcL, SMTT("r30")
<1>3. CASE UNCHANGED vars
  BY <1>3, TrmStutterL, SMTT("r30")
<1>. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Next

LEMMA TrmSafeL == TrmInv => Safety
<1>. SUFFICES ASSUME TrmInv, terminated, NEW p \in P, NEW q \in P
              PROVE NumPending(p, q) = 0
  BY Zenon DEF Safety
<1>0. TrmTypeOK /\ TrmRleS /\ TrmDRleR /\ TrmCleanS /\ TrmTerm /\ TrmSub
  BY Zenon DEF TrmInv
<1>1. visited = P /\ Consistent(P)
  BY <1>0, SMTT("r30") DEF TrmTerm
<1>2. \A z \in P : TrmClean(z)
  <2>. DEFINE D == {z \in P : TrmDirty(z)}
  <2>. SUFFICES D = {}
    BY <1>1, Zenon DEF TrmDirty
  <2>. SUFFICES ASSUME D # {} PROVE FALSE
    BY Zenon
  <2>1. D \in SUBSET P /\ \A z \in D : TrmDirty(z)
    BY Zenon
  <2>2. PICK a \in D, b \in P : TrmWit(b, a, D)
    BY <1>0, <2>1, Zenon DEF TrmSub
  <2>3. ds[<<b,a>>] = dr[<<b,a>>]
    BY <1>1, SMTT("r30") DEF Consistent
  <2>4. b \notin D
    BY <1>1, <2>2, <2>3, Zenon DEF TrmWit
  <2>5. TrmClean(b)
    BY <2>4, <1>1, Zenon DEF TrmDirty
  <2>6. s[<<b,a>>] = ds[<<b,a>>]
    BY <2>5, <1>1, <1>0, SMTT("r30") DEF TrmCleanS
  <2>7. r[<<b,a>>] <= s[<<b,a>>]
    BY <1>0, SMTT("r30") DEF TrmRleS
  <2>. QED
    BY <2>2, <2>3, <2>6, <2>7, <1>0, SMTT("r30") DEF TrmWit, TrmTypeOK
<1>3. s[<<p,q>>] = ds[<<p,q>>]
  BY <1>1, <1>2, <1>0, SMTT("r30") DEF TrmCleanS
<1>4. ds[<<p,q>>] = dr[<<p,q>>]
  BY <1>1, SMTT("r30") DEF Consistent
<1>5. dr[<<p,q>>] = r[<<p,q>>]
  BY <1>2, SMTT("r30") DEF TrmClean
<1>. QED
  BY <1>3, <1>4, <1>5, <1>0, SMTT("r30") DEF NumPending, TrmTypeOK
\* END AGENT HELPERS

THEOREM Spec => []Safety
\* BEGIN AGENT PROOF tlaplus_examples_Termination/Termination_proof_Safety.tla
<1>1. Init => TrmInv
  BY TrmInitL, SMTT("r30")
<1>2. TrmInv /\ [Next]_vars => TrmInv'
  BY TrmNextL, SMTT("r30")
<1>3. TrmInv => Safety
  BY TrmSafeL, SMTT("r30")
<1>. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_Termination/Termination_proof_Safety.tla
====
