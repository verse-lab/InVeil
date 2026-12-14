---- MODULE OpenAddressing ----
EXTENDS OpenAddressingDefs

OAFF == (K - 1) \div (max(fps) - min(fps))

OARegB == OAFF >= 1 /\ L >= 1

OARegC == OAFF = 0 \/ L = 0

OARng(s) == {s[i] : i \in DOMAIN s}

OAInc(s) == \A i, j \in 1..Len(s) : i < j => s[i] < s[j]

OAEvPcs == {"strIns", "nestedIns", "set", "flush", "rtrn"}

OAPcSet == {"pick", "put", "waitEv", "endWEv", "chkSnc", "cntns", "onSnc", "insrt",
            "isMth", "cas", "tryEv", "waitIns", "endEv", "strIns", "nestedIns",
            "set", "flush", "rtrn", "Done"}

OASaved == [procedure |-> "Evict", pc |-> "endEv", ei |-> 1, ej |-> 1, lo |-> 0]

OAT_tab == table \in [1..K -> Int \cup {empty}]

OAT_ext == external \in Seq(Int)

OAT_nx == newexternal \in Seq(Int)

OAT_hist == history \subseteq fps

OAT_pc == pc \in [Writer -> OAPcSet]

OAT_fp == fp \in [Writer -> fps \cup {0}]

OAT_ei == ei \in [Writer -> Int]

OAT_ej == ej \in [Writer -> Int]

OAT_lo == lo \in [Writer -> Int \cup {empty}]

OAT_res == result \in [Writer -> BOOLEAN]

OAC_fp == \A w \in Writer : pc[w] \notin {"pick", "Done"} => fp[w] \in fps

OAC_done == \A w \in Writer : pc[w] = "Done" => fps \subseteq history

OAC_stack == stack = [w \in Writer |-> IF pc[w] \in OAEvPcs THEN <<OASaved>> ELSE << >>]

OAC_reset == \A w \in Writer : pc[w] \notin OAEvPcs => (ei[w] = 1 /\ ej[w] = 1 /\ lo[w] = 0)

OAS_ext == OAInc(external)

OAS_nx == OAInc(newexternal)

OAInvA == OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx

OABPcs == {"pick", "put", "chkSnc", "insrt", "isMth", "cas", "Done"}

B_ev == evict = FALSE

B_ext == external = << >>

B_nx == newexternal = << >>

B_wc == waitCnt = 0

B_idx == index \in [Writer -> Int]

B_exp == expected \in [Writer -> Int \cup {empty}]

B_pc == \A w \in Writer : pc[w] \in OABPcs

B_i0 == \A w \in Writer : pc[w] \in {"chkSnc", "insrt", "isMth", "cas"} => index[w] = 0

B_tab == \A q \in 1..K : table[q] = empty \/ (table[q] \in history /\ idx(table[q], 0) = q)

B_hist == \A g \in history : table[idx(g, 0)] = g

B_mth == \A w \in Writer : pc[w] = "isMth" => table[idx(fp[w], 0)] = fp[w]

B_cas == \A w \in Writer : pc[w] = "cas" => expected[w] = empty

OAInvB == /\ B_ev /\ B_ext /\ B_nx /\ B_wc /\ B_idx /\ B_exp /\ B_pc
          /\ B_i0 /\ B_tab /\ B_hist /\ B_mth /\ B_cas

OAHoldPcs == OAEvPcs \cup {"waitIns", "endEv"}

OAWaitPcs == {"waitEv", "endWEv"}

OAEvEnd == OAEvPcs \cup {"endEv"}

OAWaitPut == OAWaitPcs \cup {"put"}

OAInsPcs == {"insrt", "isMth", "cas"}

OAScanPcs == {"cntns", "onSnc"}

OANeg == {-g : g \in fps}

OAVals == fps \cup OANeg \cup {empty}

OASl(k) == mod(k, K)

OATabOK(T, H, E, N) ==
  /\ T \in [1..K -> OAVals]
  /\ \A q \in 1..K : T[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  /\ \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] # empty
  /\ \A q1, q2 \in 1..K : (q1 # q2 /\ T[q1] # empty /\ T[q2] # empty) => abs(T[q1]) # abs(T[q2])
  /\ \A q \in 1..K : T[q] \in fps => (T[q] \notin OARng(E) /\ T[q] \notin OARng(N))
  /\ \A q \in 1..K : T[q] \in OANeg => (-T[q] \in OARng(E) \cup OARng(N))
  /\ \A f \in H : (\E q \in 1..K : T[q] # empty /\ abs(T[q]) = f) \/ f \in OARng(E)
  /\ \A q \in 1..K : T[q] # empty => abs(T[q]) \in H

OAScanOK(T, f, i, x, pcv) ==
  /\ i \in 0..L
  /\ x \in 0..L
  /\ pcv = "onSnc" => x <= i
  /\ \A k \in 0..(i-1) : T[OASl(k)] # empty
  /\ \A k \in 0..(i-1) : k < x => (T[OASl(k)] \in fps /\ T[OASl(k)] # f)
  /\ \A j \in 0..(L-1) : T[OASl(j)] = f =>
        \/ (pcv = "cntns" /\ j >= i)
        \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)

OAInsOK(T, E, f, i, x, pcv) ==
  /\ i \in 0..L
  /\ \A k \in 0..(i-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f
  /\ \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps
  /\ f \notin OARng(E)
  /\ pcv = "isMth" => (i < L /\ T[OASl(i)] \in fps)
  /\ pcv = "cas" => (i < L /\ x \in OAVals /\ x \notin fps)

OATStar(e) == [table EXCEPT ![OASl(ej[e] + 1)] = lo[e]]

OAMerge(E, N) == \A x \in OARng(E) : x <= largestElem(N) => x \in OARng(N)

C_tab == table \in [1..K -> OAVals]

C_idx == index \in [Writer -> Int]

C_exp == expected \in [Writer -> Int \cup {empty}]

C_ev == evict \in BOOLEAN

C_lo == lo \in [Writer -> OAVals \cup {0}]

C_th == \A q \in 1..K : table[q] # empty => abs(table[q]) \in history

C_eh == OARng(external) \subseteq history

C_nh == OARng(newexternal) \subseteq history

C_loh == \A w \in Writer : lo[w] \in {0, empty} \cup history \cup {-g : g \in history}

C_mg == OAMerge(external, newexternal)

C_evh == evict = (\E w \in Writer : pc[w] \in OAHoldPcs)

C_uh == \A w1, w2 \in Writer : (pc[w1] \in OAHoldPcs /\ pc[w2] \in OAHoldPcs) => w1 = w2

C_wc == waitCnt = Cardinality({w \in Writer : pc[w] \in OAWaitPcs})

C_mx == \A e \in Writer : pc[e] \in OAEvEnd => \A w \in Writer \ {e} : pc[w] \in OAWaitPut

C_nx == (\A w \in Writer : pc[w] # "flush") => newexternal = << >>

OAEvOK(e) ==
  /\ pc[e] = "strIns" => ej[e] = ei[e]
  /\ pc[e] \in {"nestedIns", "set"} =>
        /\ (lo[e] \in fps \/ table[OASl(ej[e] + 1)] = lo[e])
        /\ OATabOK(OATStar(e), history, external, newexternal)

OAWrOK(w) ==
  /\ pc[w] = "chkSnc" => (index[w] = 0 /\ expected[w] = L)
  /\ pc[w] \in OAScanPcs => OAScanOK(table, fp[w], index[w], expected[w], pc[w])
  /\ pc[w] \in OAInsPcs => OAInsOK(table, external, fp[w], index[w], expected[w], pc[w])

C_e == \A e \in Writer : OAEvOK(e)

C_t1 == (\A w \in Writer : pc[w] \notin {"nestedIns", "set"}) => OATabOK(table, history, external, newexternal)

C_w == \A w \in Writer : OAWrOK(w)

OAInvC == /\ C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo
          /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg
          /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx
          /\ C_e /\ C_t1 /\ C_w

GivenInvariant == OAInvA /\ (OARegB => OAInvB) /\ (OARegC => OAInvC)

\* BEGIN AGENT HELPERS
LOCAL OATP == INSTANCE TLAPS
LOCAL OAFST == INSTANCE FiniteSetTheorems
LEMMA OABrCard == \A S : OAFST!Cardinality(S) = Cardinality(S)
  BY DEF OAFST!Cardinality, Cardinality
LEMMA OABrFin == \A S : OAFST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF OAFST!IsFiniteSet, IsFiniteSet
LEMMA OAFinMinMax == ASSUME NEW S, IsFiniteSet(S), S \subseteq Int, S # {}
  PROVE /\ \E m \in S : \A y \in S : m <= y
        /\ \E m \in S : \A y \in S : m >= y
<1>. DEFINE P(T) == T = {} \/ ((\E m \in T : \A y \in T : m <= y) /\ (\E m \in T : \A y \in T : m >= y))
<1>1. P({}) OBVIOUS
<1>2. ASSUME NEW T \in SUBSET S, OAFST!IsFiniteSet(T), P(T), NEW x \in S \ T PROVE P(T \cup {x})
  <2>0. x \in Int /\ T \subseteq Int OBVIOUS
  <2>1. CASE T = {} BY <2>1, <2>0
  <2>2. CASE T # {}
    <3>1. PICK m1 \in T : \A y \in T : m1 <= y BY <1>2, <2>2
    <3>2. PICK m2 \in T : \A y \in T : m2 >= y BY <1>2, <2>2
    <3>3. \E m \in T \cup {x} : \A y \in T \cup {x} : m <= y
      <4>1. CASE x < m1 BY <4>1, <3>1, <2>0
      <4>2. CASE ~(x < m1) BY <4>2, <3>1, <2>0
      <4>. QED BY <4>1, <4>2
    <3>4. \E m \in T \cup {x} : \A y \in T \cup {x} : m >= y
      <4>1. CASE x > m2 BY <4>1, <3>2, <2>0
      <4>2. CASE ~(x > m2) BY <4>2, <3>2, <2>0
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>3, <3>4
  <2>. QED BY <2>1, <2>2
<1>. HIDE DEF P
<1>3. OAFST!IsFiniteSet(S) BY OABrFin
<1>4. P(S) BY <1>1, <1>2, <1>3, OAFST!FS_Induction, OATP!IsaM("blast")
<1>. QED BY <1>4 DEF P

LEMMA OAMinMax ==
  /\ max(fps) \in fps /\ min(fps) \in fps
  /\ \A f \in fps : min(fps) <= f /\ f <= max(fps)
  /\ min(fps) < max(fps)
<1>1. fps \subseteq Int /\ fps # {} /\ IsFiniteSet(fps)
  <2>1. Cardinality(fps) > 1 BY OAAssumption
  <2>2. Cardinality({}) = 0 BY OAFST!FS_EmptySet, OABrCard
  <2>. QED BY <2>1, <2>2, OAAssumption
<1>0. (\E m \in fps : \A y \in fps : m <= y) /\ (\E m \in fps : \A y \in fps : m >= y)
  BY <1>1, OAFinMinMax
<1>2. max(fps) \in fps /\ \A y \in fps : max(fps) >= y
  BY <1>0 DEF max
<1>3. min(fps) \in fps /\ \A y \in fps : min(fps) <= y
  BY <1>0 DEF min
<1>4. min(fps) < max(fps)
  <2>. SUFFICES ASSUME min(fps) >= max(fps) PROVE FALSE  
    BY <1>1, <1>2, <1>3
  <2>1. fps \subseteq {min(fps)} BY <1>1, <1>2, <1>3
  <2>2. IsFiniteSet({min(fps)}) /\ Cardinality({min(fps)}) = 1
     BY OAFST!FS_Singleton, OABrCard, OABrFin
  <2>3. Cardinality(fps) <= Cardinality({min(fps)})
     BY <2>1, <2>2, OAFST!FS_Subset, OABrCard, OABrFin
  <2>4. Cardinality(fps) \in Nat BY <1>1, OAFST!FS_CardinalityType, OABrCard, OABrFin
  <2>. QED BY <2>2, <2>3, <2>4, OAAssumption
<1>. QED BY <1>2, <1>3, <1>4

LEMMA OAFFNat == /\ OAFF \in Nat 
                 /\ OAFF * (max(fps) - min(fps)) <= K - 1
<1>1. max(fps) \in Nat /\ min(fps) \in Nat /\ max(fps) - min(fps) \in Nat \ {0}
  BY OAMinMax, OAAssumption
<1>2. K - 1 \in Nat BY OAAssumption
<1>. QED BY <1>1, <1>2 DEF OAFF

LEMMA OARegs == OARegB \/ OARegC
  BY OAFFNat, OAAssumption DEF OARegB, OARegC

LEMMA OAMulMono == \A x \in Nat, y, z \in Int : y <= z => x * y <= x * z
  BY OATP!SMTT("r10")

LEMMA OAModBasic == \A a \in Int : (a % K) \in 0..(K-1) /\ a = K * (a \div K) + (a % K)
  BY OAAssumption, OATP!SMTT("r10")

LEMMA OAModUniq == \A y, q, r \in Int : 0 <= r /\ r < K /\ y = K * q + r => (y % K) = r
<1>. SUFFICES ASSUME NEW y \in Int, NEW q \in Int, NEW r \in Int, 0 <= r, r < K, y = K * q + r
     PROVE (y % K) = r
  OBVIOUS
<1>0. K \in Nat \ {0} BY OAAssumption
<1>1. \E dd \in Int, mm \in 0..(K-1) : y = K * dd + mm /\ mm = (y % K) BY <1>0, OAModBasic
<1>2. PICK dd \in Int, mm \in 0..(K-1) : y = K * dd + mm /\ mm = (y % K) BY <1>1
<1>3. K * (q - dd) = mm - r BY <1>0, <1>2, OATP!SMTT("r20")
<1>4. q - dd = 0
  <2>1. CASE q - dd >= 1
    <3>1. K * (q - dd) >= K BY <1>0, <2>1, OATP!SMTT("r10")
    <3>. QED BY <1>0, <3>1, <1>3
  <2>2. CASE q - dd <= -1
    <3>1. K * (q - dd) <= -K BY <1>0, <2>2, OATP!SMTT("r10")
    <3>. QED BY <1>0, <3>1, <1>3
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>0, <1>2, <1>3, <1>4

LEMMA OAModDiff == \A a, b \in Int : (a % K) = (b % K) /\ b < a => a - b >= K
<1>. SUFFICES ASSUME NEW a \in Int, NEW b \in Int, (a % K) = (b % K), b < a PROVE a - b >= K
  OBVIOUS
<1>0. K \in Nat \ {0} BY OAAssumption
<1>1. PICK qa \in Int, ra \in 0..(K-1) : a = K * qa + ra /\ ra = (a % K) BY <1>0, OAModBasic
<1>2. PICK qb \in Int, rb \in 0..(K-1) : b = K * qb + rb /\ rb = (b % K) BY <1>0, OAModBasic
<1>3. a - b = K * (qa - qb) BY <1>0, <1>1, <1>2, OATP!SMTT("r20")
<1>4. qa - qb >= 1
  <2>. SUFFICES ASSUME qa - qb <= 0 PROVE FALSE BY <1>0
  <2>1. K * (qa - qb) <= 0 BY <1>0, OATP!SMTT("r10")
  <2>. QED BY <2>1, <1>3, <1>0
<1>5. K * (qa - qb) >= K BY <1>4, <1>0, OATP!SMTT("r10")
<1>. QED BY <1>3, <1>5, <1>0

LEMMA OAModSucc == \A x \in Int : ((x+1) % K) = IF (x % K) = K - 1 THEN 0 ELSE (x % K) + 1
<1>. SUFFICES ASSUME NEW x \in Int PROVE ((x+1) % K) = IF (x % K) = K - 1 THEN 0 ELSE (x % K) + 1
  OBVIOUS
<1>0. K \in Nat \ {0} BY OAAssumption
<1>1. PICK q \in Int, r \in 0..(K-1) : x = K * q + r /\ r = (x % K) BY <1>0, OAModBasic
<1>2. CASE r = K - 1
  <2>1. x + 1 = K * (q + 1) + 0 BY <1>0, <1>1, <1>2, OATP!SMTT("r10")
  <2>. QED BY <2>1, <1>1, <1>2, OAModUniq, <1>0
<1>3. CASE r # K - 1
  <2>1. x + 1 = K * q + (r + 1) BY <1>0, <1>1
  <2>. QED BY <2>1, <1>1, <1>3, OAModUniq, <1>0
<1>. QED BY <1>2, <1>3

LEMMA OASlType == \A k \in Int : OASl(k) \in 1..K
  BY OAAssumption DEF OASl, mod

LEMMA OASlVal == \A j \in 0..(K-1) : OASl(j) = IF j = 0 THEN K ELSE j
  BY OAAssumption DEF OASl, mod

LEMMA OASlSucc == K >= 2 => \A x \in Int : OASl(x) # OASl(x+1)
<1>. SUFFICES ASSUME K >= 2, NEW x \in Int PROVE OASl(x) # OASl(x+1) OBVIOUS
<1>1. (x % K) \in 0..(K-1) BY OAModBasic
<1>. QED BY <1>1, OAModSucc, OAAssumption DEF OASl, mod

LEMMA OAIdxC == OARegC /\ L >= 1 => \A f \in fps, pp \in Int : idx(f, pp) = OASl(pp)
<1>. SUFFICES ASSUME OARegC, L >= 1, NEW f \in fps, NEW pp \in Int PROVE idx(f, pp) = OASl(pp) 
  OBVIOUS
<1>1. OAFF = 0 BY OAAssumption DEF OARegC
<1>2. min(fps) \in Int BY OAMinMax, OAAssumption
<1>3. f \in Int BY OAAssumption
<1>. QED BY <1>1, <1>2, <1>3, OAAssumption DEF idx, rescale, OAFF, OASl

LEMMA OAIdxB == OARegB => \A f, g \in fps : idx(f, 0) = idx(g, 0) => f = g
<1>. SUFFICES ASSUME OARegB, NEW f \in fps, NEW g \in fps, idx(f, 0) = idx(g, 0), f # g PROVE FALSE
  OBVIOUS
<1>0. K \in Nat \ {0} BY OAAssumption
<1>1. PICK F \in Nat : F = OAFF BY OAFFNat
<1>2. PICK m \in Nat : m = min(fps) BY OAMinMax, OAAssumption
<1>3. PICK d \in Nat : d = max(fps) - min(fps) BY OAMinMax, OAAssumption
<1>4. F >= 1 /\ F * d <= K - 1 BY <1>1, <1>3, OAFFNat DEF OARegB
<1>5. f \in Nat /\ g \in Nat /\ f - m <= d /\ g - m <= d /\ f >= m /\ g >= m
  BY <1>2, <1>3, OAMinMax, OAAssumption
<1>6. idx(f, 0) = mod(F * (f - m + 1) + 0, K) /\ idx(g, 0) = mod(F * (g - m + 1) + 0, K)
  BY <1>1, <1>2 DEF idx, rescale, OAFF
<1>7. PICK a \in Int : a = F * (f - m + 1) BY <1>5
<1>8. PICK b \in Int : b = F * (g - m + 1) BY <1>5
<1>9. mod(a, K) = mod(b, K) BY <1>6, <1>7, <1>8
<1>10. (a % K) = (b % K) 
  <2>1. (a % K) \in 0..(K-1) /\ (b % K) \in 0..(K-1) BY OAModBasic
  <2>. QED BY <1>9, <2>1, <1>0 DEF mod
<1>11. CASE f > g
  <2>1. a - b = F * (f - g) BY <1>7, <1>8, <1>5, OATP!SMTT("r10")
  <2>2. F * (f - g) <= F * d BY <1>5, <1>11, <1>1, OAMulMono
  <2>3. F * (f - g) >= F BY <1>5, <1>11, OATP!SMTT("r10")
  <2>4. a - b \in 1..(K-1) BY <2>1, <2>2, <2>3, <1>4, <1>0, <1>1, <1>7, <1>8, <1>3, <1>5
  <2>5. a - b >= K BY <1>10, <2>4, OAModDiff, <1>7, <1>8
  <2>. QED BY <2>4, <2>5, <1>0, <1>7, <1>8
<1>12. CASE f < g
  <2>1. b - a = F * (g - f) BY <1>7, <1>8, <1>5, OATP!SMTT("r10")
  <2>2. F * (g - f) <= F * d BY <1>5, <1>12, <1>1, OAMulMono
  <2>3. F * (g - f) >= F BY <1>5, <1>12, OATP!SMTT("r10")
  <2>4. b - a \in 1..(K-1) BY <2>1, <2>2, <2>3, <1>4, <1>0, <1>1, <1>7, <1>8, <1>3, <1>5
  <2>5. b - a >= K BY <1>10, <2>4, OAModDiff, <1>7, <1>8
  <2>. QED BY <2>4, <2>5, <1>0, <1>7, <1>8
<1>. QED BY <1>11, <1>12, <1>5

LEMMA OANatInd == ASSUME NEW P(_), P(0), \A n \in Nat : P(n) => P(n+1) PROVE \A n \in Nat : P(n)
  BY OATP!IsaM("(intro natInduct, auto)")

LEMMA OASeqInd == ASSUME NEW P(_), P(<< >>), \A s \in Seq(Int), e \in Int : P(s) => P(Append(s, e))
  PROVE \A s \in Seq(Int) : P(s)
<1>. DEFINE Q(n) == \A s \in Seq(Int) : Len(s) = n => P(s)
<1>1. Q(0) 
  <2>. SUFFICES ASSUME NEW s \in Seq(Int), Len(s) = 0 PROVE P(s) BY DEF Q
  <2>1. s = << >> OBVIOUS
  <2>. QED BY <2>1
<1>2. \A n \in Nat : Q(n) => Q(n+1)
  <2>. SUFFICES ASSUME NEW n \in Nat, Q(n), NEW s \in Seq(Int), Len(s) = n+1 PROVE P(s) BY DEF Q
  <2>1. SubSeq(s, 1, n) \in Seq(Int) /\ Len(SubSeq(s, 1, n)) = n OBVIOUS
  <2>2. s = Append(SubSeq(s, 1, n), s[n+1]) OBVIOUS
  <2>3. s[n+1] \in Int OBVIOUS
  <2>4. P(SubSeq(s, 1, n)) BY <2>1 DEF Q
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>. HIDE DEF Q
<1>3. \A n \in Nat : Q(n) BY <1>1, <1>2, OANatInd
<1>. QED BY <1>3 DEF Q

LEMMA OASlInj == \A j, k \in 0..(L-1) : OASl(j) = OASl(k) => j = k
  BY OASlVal, OAAssumption

LEMMA OARngAppend == ASSUME NEW s \in Seq(Int), NEW e \in Int
  PROVE OARng(Append(s, e)) = OARng(s) \cup {e}
  BY DEF OARng

LEMMA OARngConcat == ASSUME NEW s \in Seq(Int), NEW t \in Seq(Int)
  PROVE OARng(s \o t) = OARng(s) \cup OARng(t)
<1>1. ASSUME NEW x \in OARng(s \o t) PROVE x \in OARng(s) \cup OARng(t)
  <2>1. PICK i \in 1..(Len(s) + Len(t)) : (s \o t)[i] = x BY DEF OARng
  <2>2. CASE i <= Len(s) BY <2>1, <2>2 DEF OARng
  <2>3. CASE i > Len(s) 
    <3>1. i - Len(s) \in 1..Len(t) BY <2>3
    <3>. QED BY <2>1, <2>3, <3>1 DEF OARng
  <2>. QED BY <2>2, <2>3
<1>2. ASSUME NEW x \in OARng(s) PROVE x \in OARng(s \o t)
  <2>1. PICK i \in 1..Len(s) : s[i] = x BY DEF OARng
  <2>. QED BY <2>1 DEF OARng
<1>3. ASSUME NEW x \in OARng(t) PROVE x \in OARng(s \o t)
  <2>1. PICK i \in 1..Len(t) : t[i] = x BY DEF OARng
  <2>2. (s \o t)[Len(s) + i] = x BY <2>1
  <2>. QED BY <2>1, <2>2 DEF OARng
<1>. QED BY <1>1, <1>2, <1>3

LEMMA OARngInt == \A s \in Seq(Int) : OARng(s) \subseteq Int
  BY DEF OARng

LEMMA OAIncAppend == ASSUME NEW s \in Seq(Int), NEW e \in Int
  PROVE OAInc(Append(s, e)) <=> (OAInc(s) /\ \A x \in OARng(s) : x < e)
<1>1. ASSUME OAInc(Append(s, e)) PROVE OAInc(s) /\ \A x \in OARng(s) : x < e
  <2>1. OAInc(s) BY <1>1 DEF OAInc
  <2>2. ASSUME NEW x \in OARng(s) PROVE x < e
    <3>1. PICK i \in 1..Len(s) : s[i] = x BY DEF OARng
    <3>2. Append(s, e)[i] < Append(s, e)[Len(s) + 1] BY <1>1, <3>1 DEF OAInc
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2
<1>2. ASSUME OAInc(s), \A x \in OARng(s) : x < e PROVE OAInc(Append(s, e))
  <2>. SUFFICES ASSUME NEW i \in 1..(Len(s)+1), NEW j \in 1..(Len(s)+1), i < j
       PROVE Append(s, e)[i] < Append(s, e)[j]
    BY DEF OAInc
  <2>1. CASE j <= Len(s) BY <1>2, <2>1 DEF OAInc
  <2>2. CASE j = Len(s) + 1 
    <3>1. s[i] \in OARng(s) BY <2>2 DEF OARng
    <3>. QED BY <1>2, <2>2, <3>1
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2

LEMMA OAIncConcat == ASSUME NEW s \in Seq(Int), NEW t \in Seq(Int), OAInc(s), OAInc(t),
                            \A x \in OARng(s), y \in OARng(t) : x < y
  PROVE OAInc(s \o t)
<1>. SUFFICES ASSUME NEW i \in 1..(Len(s)+Len(t)), NEW j \in 1..(Len(s)+Len(t)), i < j
     PROVE (s \o t)[i] < (s \o t)[j]
  BY DEF OAInc
<1>1. CASE j <= Len(s) BY <1>1 DEF OAInc
<1>2. CASE i > Len(s) 
  <2>1. i - Len(s) \in 1..Len(t) /\ j - Len(s) \in 1..Len(t) /\ i - Len(s) < j - Len(s) BY <1>2
  <2>. QED BY <1>2, <2>1 DEF OAInc
<1>3. CASE i <= Len(s) /\ j > Len(s)
  <2>1. s[i] \in OARng(s) BY <1>3 DEF OARng
  <2>2. j - Len(s) \in 1..Len(t) BY <1>3
  <2>3. t[j - Len(s)] \in OARng(t) BY <2>2 DEF OARng
  <2>. QED BY <1>3, <2>1, <2>3
<1>. QED BY <1>1, <1>2, <1>3

LEMMA OAIncLast == ASSUME NEW s \in Seq(Int), OAInc(s) 
  PROVE \A x \in OARng(s) : x <= largestElem(s)
<1>. SUFFICES ASSUME NEW x \in OARng(s) PROVE x <= largestElem(s) OBVIOUS
<1>1. PICK i \in 1..Len(s) : s[i] = x BY DEF OARng
<1>2. s # << >> /\ largestElem(s) = s[Len(s)] BY <1>1 DEF largestElem, last
<1>. QED BY <1>1, <1>2 DEF OAInc

LEMMA OALargestNat == ASSUME NEW s \in Seq(Int), OARng(s) \subseteq Nat
  PROVE largestElem(s) \in Nat /\ (s # << >> => largestElem(s) \in OARng(s))
<1>1. CASE s = << >> BY <1>1 DEF largestElem
<1>2. CASE s # << >> 
  <2>1. Len(s) \in 1..Len(s) BY <1>2
  <2>2. s[Len(s)] \in OARng(s) BY <2>1 DEF OARng
  <2>. QED BY <1>2, <2>2 DEF largestElem, last
<1>. QED BY <1>1, <1>2

LEMMA OASSSmall == ASSUME NEW t \in Seq(Int), NEW g \in Int 
  PROVE \A s \in Seq(Int) :
     /\ subSeqSmaller(s, t, g) \in Seq(Int)
     /\ OARng(subSeqSmaller(s, t, g)) = {x \in OARng(s) : x < g /\ x > largestElem(t)}
     /\ OAInc(s) => OAInc(subSeqSmaller(s, t, g))
<1>. DEFINE P(s) == /\ subSeqSmaller(s, t, g) \in Seq(Int)
                    /\ OARng(subSeqSmaller(s, t, g)) = {x \in OARng(s) : x < g /\ x > largestElem(t)}
                    /\ OAInc(s) => OAInc(subSeqSmaller(s, t, g))
<1>1. P(<< >>) 
  <2>1. subSeqSmaller(<< >>, t, g) = << >> BY DEF subSeqSmaller
  <2>2. OARng(<< >>) = {} BY DEF OARng
  <2>3. OAInc(<< >>) BY DEF OAInc
  <2>. QED BY <2>1, <2>2, <2>3
<1>2. ASSUME NEW s \in Seq(Int), NEW e \in Int, P(s) PROVE P(Append(s, e))
  <2>. DEFINE S1 == subSeqSmaller(s, t, g)
  <2>1. S1 \in Seq(Int) /\ OARng(S1) = {x \in OARng(s) : x < g /\ x > largestElem(t)}
        /\ (OAInc(s) => OAInc(S1))
    BY <1>2
  <2>2. subSeqSmaller(Append(s, e), t, g) = 
           IF e < g /\ e > largestElem(t) THEN Append(S1, e) ELSE S1
    BY DEF subSeqSmaller
  <2>3. OARng(Append(s, e)) = OARng(s) \cup {e} BY OARngAppend
  <2>4. CASE e < g /\ e > largestElem(t)
    <3>1. subSeqSmaller(Append(s, e), t, g) = Append(S1, e) BY <2>2, <2>4
    <3>2. Append(S1, e) \in Seq(Int) BY <2>1
    <3>3. OARng(Append(S1, e)) = OARng(S1) \cup {e} BY <2>1, OARngAppend
    <3>4. OAInc(Append(s, e)) => OAInc(Append(S1, e))
      <4>. SUFFICES ASSUME OAInc(Append(s, e)) PROVE OAInc(Append(S1, e)) OBVIOUS
      <4>1. OAInc(s) /\ \A x \in OARng(s) : x < e BY OAIncAppend
      <4>2. OAInc(S1) BY <4>1, <2>1
      <4>3. \A x \in OARng(S1) : x < e BY <4>1, <2>1
      <4>. QED BY <4>2, <4>3, <2>1, OAIncAppend
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <2>1, <2>3, <2>4
  <2>5. CASE ~(e < g /\ e > largestElem(t))
    <3>1. subSeqSmaller(Append(s, e), t, g) = S1 BY <2>2, <2>5
    <3>2. OAInc(Append(s, e)) => OAInc(S1) BY <2>1, OAIncAppend
    <3>. QED BY <3>1, <3>2, <2>1, <2>3, <2>5
  <2>. QED BY <2>4, <2>5
<1>. HIDE DEF P
<1>3. \A s \in Seq(Int) : P(s) BY <1>1, <1>2, OASeqInd
<1>. QED BY <1>3 DEF P

LEMMA OASSLarge == ASSUME NEW t \in Seq(Int)
  PROVE \A s \in Seq(Int) :
     /\ subSeqLarger(s, t) \in Seq(Int)
     /\ OARng(subSeqLarger(s, t)) = IF t = << >> THEN OARng(s) ELSE {x \in OARng(s) : x > largestElem(t)}
     /\ OAInc(s) => OAInc(subSeqLarger(s, t))
<1>1. CASE t = << >> BY <1>1 DEF subSeqLarger
<1>2. CASE t # << >>
  <2>. DEFINE P(s) == /\ subSeqLarger(s, t) \in Seq(Int)
                      /\ OARng(subSeqLarger(s, t)) = {x \in OARng(s) : x > largestElem(t)}
                      /\ OAInc(s) => OAInc(subSeqLarger(s, t))
  <2>1. P(<< >>) 
    <3>1. subSeqLarger(<< >>, t) = << >> BY <1>2 DEF subSeqLarger
    <3>2. OARng(<< >>) = {} BY DEF OARng
    <3>3. OAInc(<< >>) BY DEF OAInc
    <3>. QED BY <3>1, <3>2, <3>3
  <2>2. ASSUME NEW s \in Seq(Int), NEW e \in Int, P(s) PROVE P(Append(s, e))
    <3>. DEFINE S1 == subSeqLarger(s, t)
    <3>1. S1 \in Seq(Int) /\ OARng(S1) = {x \in OARng(s) : x > largestElem(t)}
          /\ (OAInc(s) => OAInc(S1))
      BY <2>2
    <3>2. subSeqLarger(Append(s, e), t) = 
             IF e > largestElem(t) THEN Append(S1, e) ELSE S1
      BY <1>2 DEF subSeqLarger
    <3>3. OARng(Append(s, e)) = OARng(s) \cup {e} BY OARngAppend
    <3>4. CASE e > largestElem(t)
      <4>1. subSeqLarger(Append(s, e), t) = Append(S1, e) BY <3>2, <3>4
      <4>2. Append(S1, e) \in Seq(Int) BY <3>1
      <4>3. OARng(Append(S1, e)) = OARng(S1) \cup {e} BY <3>1, OARngAppend
      <4>4. OAInc(Append(s, e)) => OAInc(Append(S1, e))
        <5>. SUFFICES ASSUME OAInc(Append(s, e)) PROVE OAInc(Append(S1, e)) OBVIOUS
        <5>1. OAInc(s) /\ \A x \in OARng(s) : x < e BY OAIncAppend
        <5>2. OAInc(S1) BY <5>1, <3>1
        <5>3. \A x \in OARng(S1) : x < e BY <5>1, <3>1
        <5>. QED BY <5>2, <5>3, <3>1, OAIncAppend
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <3>1, <3>3, <3>4
    <3>5. CASE ~(e > largestElem(t))
      <4>1. subSeqLarger(Append(s, e), t) = S1 BY <3>2, <3>5
      <4>2. OAInc(Append(s, e)) => OAInc(S1) BY <3>1, OAIncAppend
      <4>. QED BY <4>1, <4>2, <3>1, <3>3, <3>5
    <3>. QED BY <3>4, <3>5
  <2>. HIDE DEF P
  <2>3. \A s \in Seq(Int) : P(s) BY <2>1, <2>2, OASeqInd
  <2>. QED BY <2>3, <1>2 DEF P
<1>. QED BY <1>1, <1>2

LEMMA OASelNE == \A s \in Seq(Int) : SelectSeq(s, LAMBDA e : e # empty) = s
<1>. DEFINE P(s) == SelectSeq(s, LAMBDA e : e # empty) = s
<1>1. P(<< >>) OBVIOUS
<1>2. ASSUME NEW s \in Seq(Int), NEW e \in Int, P(s) PROVE P(Append(s, e))
  <2>1. e # empty BY EmptyNotInt
  <2>. QED BY <1>2, <2>1
<1>. HIDE DEF P
<1>3. \A s \in Seq(Int) : P(s) BY <1>1, <1>2, OASeqInd
<1>. QED BY <1>3 DEF P

LEMMA OAIsSorted == \A s \in Seq(Int) : OAInc(s) => isSorted(s)
<1>. SUFFICES ASSUME NEW s \in Seq(Int), OAInc(s) PROVE isSorted(s) OBVIOUS
<1>1. SelectSeq(s, LAMBDA e : e # empty) = s BY OASelNE
<1>. QED BY <1>1 DEF isSorted, OAInc

LEMMA OAIdxType == \A f \in fps, l \in Int : idx(f, l) \in 1..K
<1>. SUFFICES ASSUME NEW f \in fps, NEW l \in Int PROVE idx(f, l) \in 1..K OBVIOUS
<1>1. OAFF \in Nat /\ min(fps) \in Int /\ f \in Int BY OAFFNat, OAMinMax, OAAssumption
<1>2. idx(f, l) = OASl(OAFF * (f - min(fps) + 1) + l) BY DEF idx, rescale, OAFF, OASl
<1>3. OAFF * (f - min(fps) + 1) + l \in Int BY <1>1
<1>. QED BY <1>2, <1>3, OASlType

LEMMA OAInitInv == Init => GivenInvariant
<1>. SUFFICES ASSUME Init PROVE GivenInvariant OBVIOUS
<1>. USE OAAssumption, EmptyNotInt
<1>1. OAInvA
  <2>1. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res
    BY DEF Init, ProcSet, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAPcSet
  <2>2. OAC_fp /\ OAC_done /\ OAC_reset BY DEF Init, ProcSet, OAC_fp, OAC_done, OAC_reset, OAEvPcs
  <2>3. OAC_stack BY DEF Init, ProcSet, OAC_stack, OAEvPcs
  <2>4. OAS_ext /\ OAS_nx BY DEF Init, OAS_ext, OAS_nx, OAInc
  <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF OAInvA
<1>2. OAInvB
  BY DEF Init, ProcSet, OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs
<1>3. OAInvC
  <2>1. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo BY DEF Init, ProcSet, C_tab, C_idx, C_exp, C_ev, C_lo, OAVals
  <2>2. C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg BY DEF Init, ProcSet, C_th, C_eh, C_nh, C_loh, C_mg, OARng, OAMerge
  <2>3. C_evh /\ C_uh /\ C_mx /\ C_nx BY DEF Init, ProcSet, C_evh, C_uh, C_mx, C_nx, OAHoldPcs, OAEvPcs, OAEvEnd
  <2>4. C_wc
    <3>1. {w \in Writer : pc[w] \in OAWaitPcs} = {} BY DEF Init, ProcSet, OAWaitPcs
    <3>2. Cardinality({}) = 0 BY OAFST!FS_EmptySet, OABrCard
    <3>. QED BY <3>1, <3>2 DEF Init, C_wc
  <2>5. C_e /\ C_w BY DEF Init, ProcSet, C_e, C_w, OAEvOK, OAWrOK, OAScanPcs, OAInsPcs
  <2>6. C_t1 
    <3>0. table = [i \in 1..K |-> empty] /\ history = {} /\ external = << >> /\ newexternal = << >> BY DEF Init
    <3>1. OATabOK(table, history, external, newexternal) 
      <4>1. table \in [1..K -> OAVals] BY <3>0 DEF OAVals
      <4>2. \A q \in 1..K : table[q] = empty BY <3>0
      <4>3. OARng(external) = {} /\ OARng(newexternal) = {} BY <3>0 DEF OARng
      <4>4. \A q \in 1..K : ~(table[q] \in fps) /\ ~(table[q] \in OANeg) BY <4>2 DEF OANeg
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <3>0, OASlType DEF OATabOK
    <3>. QED BY <3>1 DEF C_t1
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF OAInvC
<1>. QED BY <1>1, <1>2, <1>3 DEF GivenInvariant

LEMMA OAInvCAS == GivenInvariant => CompleteAsSafety
  BY DEF GivenInvariant, OAInvA, OAC_done, OAT_hist, CompleteAsSafety, ProcSet

LEMMA OAInvSorted == GivenInvariant => Sorted
<1>. SUFFICES ASSUME GivenInvariant PROVE Sorted OBVIOUS
<1>1. external \in Seq(Int) /\ newexternal \in Seq(Int) /\ OAInc(external) /\ OAInc(newexternal)
  BY DEF GivenInvariant, OAInvA, OAT_ext, OAT_nx, OAS_ext, OAS_nx
<1>. QED BY <1>1, OAIsSorted DEF Sorted

\* In regime C with evict = FALSE, the table satisfies OATabOK and newexternal is empty
LEMMA OAQuietC == ASSUME OAInvA, OAInvC, evict = FALSE
  PROVE /\ OATabOK(table, history, external, newexternal)
        /\ newexternal = << >>
        /\ \A w \in Writer : pc[w] \notin OAHoldPcs
<1>1. \A w \in Writer : pc[w] \notin OAHoldPcs BY DEF OAInvC, C_evh
<1>2. OATabOK(table, history, external, newexternal) BY <1>1 DEF OAInvC, C_t1, OAHoldPcs, OAEvPcs
<1>3. newexternal = << >> BY <1>1 DEF OAInvC, C_nx, OAHoldPcs, OAEvPcs
<1>. QED BY <1>1, <1>2, <1>3

LEMMA OAInvDup == GivenInvariant => Duplicates
<1>. SUFFICES ASSUME GivenInvariant, FindOrPut, NEW i \in 1..K, NEW j \in (i+1)..K,
                     table[i] # empty, table[j] # empty
              PROVE abs(table[i]) # abs(table[j])
  BY DEF Duplicates
<1>. USE OAAssumption, EmptyNotInt
<1>1. CASE OARegB
  <2>1. table[i] \in history /\ idx(table[i], 0) = i /\ table[j] \in history /\ idx(table[j], 0) = j
    BY <1>1 DEF GivenInvariant, OAInvB, B_tab
  <2>2. history \subseteq fps BY DEF GivenInvariant, OAInvA, OAT_hist
  <2>3. abs(table[i]) = table[i] /\ abs(table[j]) = table[j] BY <2>1, <2>2 DEF abs
  <2>. QED BY <2>1, <2>3
<1>2. CASE OARegC
  <2>1. OATabOK(table, history, external, newexternal) 
    BY <1>2, OAQuietC DEF GivenInvariant, FindOrPut
  <2>. QED BY <2>1 DEF OATabOK
<1>. QED BY <1>1, <1>2, OARegs

LEMMA OAInvCons == GivenInvariant => Consistent
<1>. SUFFICES ASSUME GivenInvariant, FindOrPut, NEW seen \in history
              PROVE /\ containedInTable(seen) => ~containsElem(external, seen)
                    /\ containedInTable(seen * (-1)) => containsElem(external, seen)
                    /\ ~containedInTable(seen) => containsElem(external, seen)
  BY DEF Consistent
<1>. USE OAAssumption, EmptyNotInt
<1>0. seen \in fps /\ seen \in Nat \ {0} /\ abs(seen) = seen /\ abs(seen * (-1)) = seen
  BY DEF GivenInvariant, OAInvA, OAT_hist, abs
<1>1. CASE OARegB
  <2>1. external = << >> BY <1>1 DEF GivenInvariant, OAInvB, B_ext
  <2>2. ~containsElem(external, seen) BY <2>1 DEF containsElem
  <2>3. containedInTable(seen) 
    <3>1. table[idx(seen, 0)] = seen BY <1>1 DEF GivenInvariant, OAInvB, B_hist
    <3>2. L >= 1 BY <1>1 DEF OARegB
    <3>. QED BY <3>1, <3>2, <1>0 DEF containedInTable
  <2>4. ~containedInTable(seen * (-1))
    <3>. SUFFICES ASSUME NEW l \in 0..L, table[idx(seen, l)] = seen * (-1) PROVE FALSE 
      BY <1>0 DEF containedInTable
    <3>1. idx(seen, l) \in 1..K BY <1>0, OAIdxType
    <3>2. history \subseteq fps BY DEF GivenInvariant, OAInvA, OAT_hist
    <3>3. table[idx(seen, l)] = empty \/ table[idx(seen, l)] \in history
      BY <3>1, <1>1 DEF GivenInvariant, OAInvB, B_tab
    <3>4. seen * (-1) \in Int /\ seen * (-1) < 0 BY <1>0
    <3>. QED BY <3>2, <3>3, <3>4
  <2>. QED BY <2>2, <2>3, <2>4
<1>2. CASE OARegC
  <2>1. OATabOK(table, history, external, newexternal) /\ newexternal = << >>
    BY <1>2, OAQuietC DEF GivenInvariant, FindOrPut
  <2>2. OARng(newexternal) = {} BY <2>1 DEF OARng
  <2>3. containsElem(external, seen) <=> seen \in OARng(external) BY DEF containsElem, OARng
  <2>4. CASE L = 0
    <3>1. \A q \in 1..K : table[q] = empty BY <2>1, <2>4 DEF OATabOK
    <3>2. ~containedInTable(seen) /\ ~containedInTable(seen * (-1))
      BY <3>1, <1>0, <2>4, OAIdxType DEF containedInTable
    <3>3. seen \in OARng(external) BY <2>1, <3>1, <1>0 DEF OATabOK
    <3>. QED BY <3>2, <3>3, <2>3
  <2>5. CASE L >= 1
    <3>1. \A l \in Int : idx(seen, l) = OASl(l) BY <1>2, <2>5, OAIdxC, <1>0
    <3>2. containedInTable(seen) => ~containsElem(external, seen)
      <4>. SUFFICES ASSUME NEW l \in 0..L, table[OASl(l)] = seen PROVE ~containsElem(external, seen)
        BY <3>1, <1>0 DEF containedInTable
      <4>1. OASl(l) \in 1..K BY OASlType
      <4>. QED BY <4>1, <2>1, <2>3, <1>0 DEF OATabOK
    <3>3. containedInTable(seen * (-1)) => containsElem(external, seen)
      <4>. SUFFICES ASSUME NEW l \in 0..L, table[OASl(l)] = seen * (-1) PROVE containsElem(external, seen)
        BY <3>1, <1>0 DEF containedInTable
      <4>1. OASl(l) \in 1..K BY OASlType
      <4>2. seen * (-1) \in OANeg /\ -(seen * (-1)) = seen BY <1>0 DEF OANeg
      <4>. QED BY <4>1, <4>2, <2>1, <2>2, <2>3 DEF OATabOK
    <3>4. ~containedInTable(seen) => containsElem(external, seen)
      <4>. SUFFICES ASSUME ~containedInTable(seen), ~(seen \in OARng(external)) PROVE FALSE
        BY <2>3
      <4>1. PICK q \in 1..K : table[q] # empty /\ abs(table[q]) = seen BY <2>1, <4>1 DEF OATabOK
      <4>2. PICK k \in 0..(L-1) : q = OASl(k) BY <4>1, <2>1 DEF OATabOK
      <4>3. table[q] \in OAVals BY <2>1 DEF OATabOK
      <4>4. CASE table[q] \in fps
        <5>1. table[q] = seen BY <4>1, <4>4 DEF abs
        <5>. QED BY <5>1, <4>2, <3>1, <1>0 DEF containedInTable
      <4>5. CASE table[q] \in OANeg
        <5>1. table[q] = -seen BY <4>1, <4>5 DEF abs, OANeg
        <5>2. -table[q] \in OARng(external) \cup OARng(newexternal) BY <4>5, <2>1 DEF OATabOK
        <5>3. -table[q] = seen BY <5>1, <1>0
        <5>. QED BY <5>2, <5>3, <2>2
      <4>. QED BY <4>1, <4>3, <4>4, <4>5 DEF OAVals
    <3>. QED BY <3>2, <3>3, <3>4
  <2>. QED BY <2>4, <2>5
<1>. QED BY <1>1, <1>2, OARegs

LEMMA OAInvContains == GivenInvariant => Contains
<1>. SUFFICES ASSUME GivenInvariant
              PROVE /\ \A seen \in history : contains(seen, table, external, L)
                    /\ \A unseen \in (fps \ history) : ~contains(unseen, table, external, L)
  BY DEF Contains
<1>. USE OAAssumption, EmptyNotInt
<1>0. history \subseteq fps /\ lo \in [Writer -> Int \cup {empty}] /\ external \in Seq(Int)
  BY DEF GivenInvariant, OAInvA, OAT_hist, OAT_lo, OAT_ext
<1>1. CASE OARegB
  <2>1. ASSUME NEW seen \in history PROVE contains(seen, table, external, L)
    <3>1. table[idx(seen, 0)] = seen BY <1>1 DEF GivenInvariant, OAInvB, B_hist
    <3>2. L >= 1 BY <1>1 DEF OARegB
    <3>. QED BY <3>1, <3>2 DEF contains, isMatch
  <2>2. ASSUME NEW unseen \in (fps \ history) PROVE ~contains(unseen, table, external, L)
    <3>1. \A i \in 0..L : ~isMatch(unseen, idx(unseen, i), table)
      <4>. SUFFICES ASSUME NEW i \in 0..L PROVE ~isMatch(unseen, idx(unseen, i), table) OBVIOUS
      <4>1. idx(unseen, i) \in 1..K BY OAIdxType
      <4>. QED BY <4>1, <1>1, <1>0 DEF GivenInvariant, OAInvB, B_tab, isMatch
    <3>2. external = << >> BY <1>1 DEF GivenInvariant, OAInvB, B_ext
    <3>3. \A w \in Writer : lo[w] = 0 
      BY <1>1 DEF GivenInvariant, OAInvB, B_pc, OABPcs, OAInvA, OAC_reset, OAEvPcs
    <3>4. ~(unseen \in ({lo[x] : x \in DOMAIN lo} \ {0})) BY <3>3, <1>0
    <3>. QED BY <3>1, <3>2, <3>4 DEF contains
  <2>. QED BY <2>1, <2>2
<1>2. CASE OARegC
  <2>1. ASSUME NEW seen \in history PROVE contains(seen, table, external, L)
    <3>0. seen \in fps /\ seen \in Nat \ {0} BY <1>0
    <3>. SUFFICES ASSUME ~(seen \in OARng(external)), 
                         ~(\E i \in 0..L : isMatch(seen, idx(seen, i), table))
                  PROVE seen \in ({lo[x] : x \in DOMAIN lo} \ {0}) /\ evict = TRUE
      BY <1>0 DEF contains, OARng
    <3>1. CASE \A w \in Writer : pc[w] \notin {"nestedIns", "set"}
      <4>1. OATabOK(table, history, external, newexternal) BY <3>1, <1>2 DEF GivenInvariant, OAInvC, C_t1
      <4>2. PICK q \in 1..K : table[q] # empty /\ abs(table[q]) = seen BY <4>1 DEF OATabOK
      <4>3. PICK k \in 0..(L-1) : q = OASl(k) BY <4>1, <4>2 DEF OATabOK
      <4>4. idx(seen, k) = q BY <4>3, <1>2, OAIdxC, <3>0
      <4>5. table[q] \in OAVals BY <4>1 DEF OATabOK
      <4>6. table[q] = seen \/ table[q] = -1 * seen BY <4>2, <4>5 DEF OAVals, OANeg, abs
      <4>. QED BY <4>4, <4>6, <4>3 DEF isMatch
    <3>2. CASE \E w \in Writer : pc[w] \in {"nestedIns", "set"}
      <4>1. PICK e \in Writer : pc[e] \in {"nestedIns", "set"} BY <3>2
      <4>2. (lo[e] \in fps \/ table[OASl(ej[e] + 1)] = lo[e]) /\ OATabOK(OATStar(e), history, external, newexternal)
        BY <4>1, <1>2 DEF GivenInvariant, OAInvC, C_e, OAEvOK
      <4>3. evict = TRUE BY <4>1, <1>2 DEF GivenInvariant, OAInvC, C_evh, OAHoldPcs, OAEvPcs
      <4>4. ej[e] + 1 \in Int BY DEF GivenInvariant, OAInvA, OAT_ej
      <4>5. OASl(ej[e] + 1) \in 1..K BY <4>4, OASlType
      <4>6. table \in [1..K -> OAVals] BY <1>2 DEF GivenInvariant, OAInvC, C_tab
      <4>7. PICK q \in 1..K : OATStar(e)[q] # empty /\ abs(OATStar(e)[q]) = seen BY <4>2 DEF OATabOK
      <4>8. PICK k \in 0..(L-1) : q = OASl(k) BY <4>2, <4>7 DEF OATabOK
      <4>9. idx(seen, k) = q BY <4>8, <1>2, OAIdxC, <3>0
      <4>10. OATStar(e)[q] \in OAVals BY <4>2 DEF OATabOK
      <4>11. OATStar(e)[q] = seen \/ OATStar(e)[q] = -1 * seen BY <4>7, <4>10 DEF OAVals, OANeg, abs
      <4>12. CASE q # OASl(ej[e] + 1)
        <5>1. OATStar(e)[q] = table[q] BY <4>12, <4>6 DEF OATStar
        <5>. QED BY <5>1, <4>9, <4>11, <4>8 DEF isMatch
      <4>13. CASE q = OASl(ej[e] + 1)
        <5>1. OATStar(e)[q] = lo[e] BY <4>13, <4>6 DEF OATStar
        <5>2. CASE lo[e] \in fps
          <6>1. lo[e] = seen BY <5>1, <5>2, <4>11, <3>0
          <6>. QED BY <6>1, <4>3, <1>0, <3>0
        <5>3. CASE table[q] = lo[e]
          <6>. QED BY <5>1, <5>3, <4>9, <4>11, <4>8 DEF isMatch
        <5>. QED BY <5>2, <5>3, <4>2, <4>13
      <4>. QED BY <4>12, <4>13
    <3>. QED BY <3>1, <3>2
  <2>2. ASSUME NEW unseen \in (fps \ history) PROVE ~contains(unseen, table, external, L)
    <3>0. unseen \in Nat \ {0} /\ unseen \notin history BY OAAssumption
    <3>1. \A i \in 0..L : ~isMatch(unseen, idx(unseen, i), table)
      <4>. SUFFICES ASSUME NEW i \in 0..L PROVE ~isMatch(unseen, idx(unseen, i), table) OBVIOUS
      <4>1. idx(unseen, i) \in 1..K BY OAIdxType
      <4>2. abs(unseen) = unseen /\ abs(-1 * unseen) = unseen BY <3>0 DEF abs
      <4>. QED BY <4>1, <4>2, <3>0, <1>2 DEF GivenInvariant, OAInvC, C_th, isMatch
    <3>2. \A i \in 1..Len(external) : external[i] # unseen
      BY <1>2, <3>0, <1>0 DEF GivenInvariant, OAInvC, C_eh, OARng
    <3>3. ~(unseen \in ({lo[x] : x \in DOMAIN lo} \ {0}))
      <4>1. \A w \in Writer : lo[w] \in {0, empty} \cup history \cup {-g : g \in history}
        BY <1>2 DEF GivenInvariant, OAInvC, C_loh
      <4>2. \A g \in history : -g # unseen BY <3>0, <1>0
      <4>. QED BY <4>1, <4>2, <3>0, <1>0
    <3>. QED BY <3>1, <3>2, <3>3 DEF contains
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, OARegs

LEMMA OAValFacts ==
  /\ \A x \in OANeg : x \in Int /\ x < 0 /\ abs(x) = -x /\ -x \in fps /\ x # empty /\ x \notin fps
  /\ \A x \in fps : x \in Int /\ x > 0 /\ abs(x) = x /\ x \notin OANeg /\ x # empty /\ -x \in OANeg
  /\ empty \notin OANeg /\ empty \notin fps
  /\ fps \subseteq OAVals /\ OANeg \subseteq OAVals /\ empty \in OAVals
  /\ \A x \in OAVals : x = empty \/ x \in fps \/ x \in OANeg
  BY OAAssumption, EmptyNotInt DEF OANeg, OAVals, abs

LEMMA OATabSwap ==
  ASSUME NEW T \in [1..K -> OAVals], NEW lv \in fps, NEW a \in 1..K, NEW b \in 1..K, a # b, T[a] \in fps,
         NEW H, NEW E, NEW N,
         OATabOK([T EXCEPT ![b] = lv], H, E, N)
  PROVE OATabOK([[T EXCEPT ![b] = T[a]] EXCEPT ![a] = lv], H, E, N)
<1>. DEFINE T1 == [T EXCEPT ![b] = lv]
<1>. DEFINE T2 == [[T EXCEPT ![b] = T[a]] EXCEPT ![a] = lv]
<1>. DEFINE sg(q) == IF q = a THEN b ELSE IF q = b THEN a ELSE q
<1>0. fps \subseteq OAVals /\ empty \notin fps BY OAValFacts
<1>1. T1 \in [1..K -> OAVals] /\ T2 \in [1..K -> OAVals] BY <1>0
<1>2. \A q \in 1..K : sg(q) \in 1..K /\ T2[q] = T1[sg(q)] /\ sg(sg(q)) = q 
  OBVIOUS
<1>3. \A q \in 1..K : (T2[q] # empty) <=> (T1[q] # empty) BY <1>0
<1>4. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  BY <1>3 DEF OATabOK
<1>5. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
       PROVE T2[OASl(k)] # empty
    OBVIOUS
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OASlType
  <2>2. T1[OASl(j)] # empty BY <2>1, <1>3
  <2>3. T1[OASl(k)] # empty BY <2>2 DEF OATabOK
  <2>. QED BY <2>1, <2>3, <1>3
<1>6. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  <2>. SUFFICES ASSUME NEW q1 \in 1..K, NEW q2 \in 1..K, q1 # q2, T2[q1] # empty, T2[q2] # empty
       PROVE abs(T2[q1]) # abs(T2[q2])
    OBVIOUS
  <2>1. sg(q1) \in 1..K /\ sg(q2) \in 1..K /\ sg(q1) # sg(q2) BY <1>2
  <2>2. T1[sg(q1)] # empty /\ T1[sg(q2)] # empty BY <1>2
  <2>3. abs(T1[sg(q1)]) # abs(T1[sg(q2)]) BY <2>1, <2>2 DEF OATabOK
  <2>. QED BY <2>3, <1>2
<1>7. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N))
  BY <1>2 DEF OATabOK
<1>8. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(N))
  BY <1>2 DEF OATabOK
<1>9. \A f \in H : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f) \/ f \in OARng(E)
  <2>. SUFFICES ASSUME NEW f \in H, ~(f \in OARng(E)) PROVE \E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f
    OBVIOUS
  <2>1. PICK q \in 1..K : T1[q] # empty /\ abs(T1[q]) = f BY DEF OATabOK
  <2>2. T2[sg(q)] = T1[q] /\ sg(q) \in 1..K BY <1>2
  <2>. QED BY <2>1, <2>2
<1>10. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H
  BY <1>2 DEF OATabOK
<1>. QED BY <1>1, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF OATabOK

LEMMA OATabCas ==
  ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N), OARng(N) = {},
         NEW i \in 0..(L-1), NEW g \in fps,
         ~(T[OASl(i)] \in fps),
         \A k \in 0..(i-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # g,
         \A j \in 0..(L-1) : T[OASl(j)] = g => \A k \in 0..(j-1) : T[OASl(k)] \in fps,
         g \notin OARng(E)
  PROVE OATabOK([T EXCEPT ![OASl(i)] = g], H \cup {g}, E, N)
<1>. DEFINE q0 == OASl(i)
<1>. DEFINE T2 == [T EXCEPT ![q0] = g]
<1>0. /\ T \in [1..K -> OAVals] 
      /\ q0 \in 1..K 
      /\ (T[q0] = empty \/ T[q0] \in OANeg)
      /\ \A q \in 1..K : T2[q] = IF q = q0 THEN g ELSE T[q]
  BY OASlType, OAValFacts DEF OATabOK
<1>1. T2 \in [1..K -> OAVals] BY <1>0, OAValFacts
<1>2. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  BY <1>0 DEF OATabOK
<1>3. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
       PROVE T2[OASl(k)] # empty
    OBVIOUS
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K /\ k \in 0..(L-1) BY OASlType, OAAssumption
  <2>2. CASE OASl(k) = q0 BY <2>1, <2>2, <1>0, OAValFacts
  <2>3. CASE OASl(k) # q0
    <3>1. T[OASl(k)] # empty
      <4>1. CASE OASl(j) = q0
        <5>1. j = i BY <4>1, OASlInj
        <5>. QED BY <5>1, OAValFacts
      <4>2. CASE OASl(j) # q0
        <5>1. T[OASl(j)] # empty BY <4>2, <2>1, <1>0
        <5>. QED BY <5>1 DEF OATabOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <2>3, <2>1, <1>0
  <2>. QED BY <2>2, <2>3
<1>4. \A q \in 1..K : T[q] \in fps /\ q # q0 => T[q] # g
  <2>. SUFFICES ASSUME NEW q \in 1..K, T[q] \in fps, q # q0, T[q] = g PROVE FALSE
    OBVIOUS
  <2>1. PICK j \in 0..(L-1) : q = OASl(j) BY OAValFacts DEF OATabOK
  <2>2. j # i BY <2>1
  <2>3. CASE j < i BY <2>1, <2>3
  <2>4. CASE j > i 
    <3>1. T[OASl(i)] \in fps BY <2>1, <2>4
    <3>. QED BY <3>1
  <2>. QED BY <2>2, <2>3, <2>4
<1>5. \A q \in 1..K : T[q] \in OANeg => abs(T[q]) # g
  <2>. SUFFICES ASSUME NEW q \in 1..K, T[q] \in OANeg, abs(T[q]) = g PROVE FALSE
    OBVIOUS
  <2>1. -T[q] \in OARng(E) \cup OARng(N) BY DEF OATabOK
  <2>2. abs(T[q]) = -T[q] BY OAValFacts
  <2>. QED BY <2>1, <2>2
<1>6. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  <2>. SUFFICES ASSUME NEW q1 \in 1..K, NEW q2 \in 1..K, q1 # q2, T2[q1] # empty, T2[q2] # empty
       PROVE abs(T2[q1]) # abs(T2[q2])
    OBVIOUS
  <2>1. CASE q1 # q0 /\ q2 # q0 BY <2>1, <1>0 DEF OATabOK
  <2>2. CASE q1 = q0
    <3>1. T2[q1] = g /\ abs(g) = g /\ T2[q2] = T[q2] /\ T[q2] # empty BY <2>2, <1>0, OAValFacts
    <3>2. T[q2] \in fps \/ T[q2] \in OANeg BY <3>1, <1>0, OAValFacts
    <3>3. abs(T[q2]) # g BY <3>2, <1>4, <1>5, <2>2, OAValFacts
    <3>. QED BY <3>1, <3>3
  <2>3. CASE q2 = q0
    <3>1. T2[q2] = g /\ abs(g) = g /\ T2[q1] = T[q1] /\ T[q1] # empty BY <2>3, <1>0, OAValFacts
    <3>2. T[q1] \in fps \/ T[q1] \in OANeg BY <3>1, <1>0, OAValFacts
    <3>3. abs(T[q1]) # g BY <3>2, <1>4, <1>5, <2>3, OAValFacts
    <3>. QED BY <3>1, <3>3
  <2>. QED BY <2>1, <2>2, <2>3
<1>7. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N))
  BY <1>0 DEF OATabOK
<1>8. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(N))
  BY <1>0, OAValFacts DEF OATabOK
<1>9. \A f \in H \cup {g} : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f) \/ f \in OARng(E)
  <2>. SUFFICES ASSUME NEW f \in H \cup {g}, ~(f \in OARng(E)) PROVE \E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f
    OBVIOUS
  <2>1. CASE f = g BY <2>1, <1>0, OAValFacts
  <2>2. CASE f \in H
    <3>1. PICK q \in 1..K : T[q] # empty /\ abs(T[q]) = f BY <2>2 DEF OATabOK
    <3>2. CASE q # q0 BY <3>1, <3>2, <1>0
    <3>3. CASE q = q0
      <4>1. T[q] \in OANeg BY <3>1, <3>3, <1>0
      <4>2. -T[q] \in OARng(E) \cup OARng(N) BY <4>1 DEF OATabOK
      <4>3. abs(T[q]) = -T[q] BY <4>1, OAValFacts
      <4>. QED BY <4>2, <4>3, <3>1
    <3>. QED BY <3>2, <3>3
  <2>. QED BY <2>1, <2>2
<1>10. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H \cup {g}
  BY <1>0, OAValFacts DEF OATabOK
<1>. QED BY <1>1, <1>2, <1>3, <1>6, <1>7, <1>8, <1>9, <1>10 DEF OATabOK

LEMMA OATabMark ==
  ASSUME NEW T, NEW H, NEW E, NEW N, NEW N2, OATabOK(T, H, E, N),
         NEW q0 \in 1..K, T[q0] \in fps,
         OARng(N) \subseteq OARng(N2), T[q0] \in OARng(N2), 
         OARng(N2) \subseteq OARng(N) \cup OARng(E) \cup {T[q0]}
  PROVE OATabOK([T EXCEPT ![q0] = -T[q0]], H, E, N2)
<1>. DEFINE T2 == [T EXCEPT ![q0] = -T[q0]]
<1>0. /\ T \in [1..K -> OAVals] 
      /\ -T[q0] \in OANeg /\ abs(-T[q0]) = T[q0] /\ -T[q0] # empty /\ abs(T[q0]) = T[q0]
      /\ \A q \in 1..K : T2[q] = IF q = q0 THEN -T[q0] ELSE T[q]
  <2>1. T \in [1..K -> OAVals] BY DEF OATabOK
  <2>2. -T[q0] \in OANeg /\ abs(-T[q0]) = T[q0] /\ -T[q0] # empty /\ abs(T[q0]) = T[q0]
    <3>1. -T[q0] \in OANeg BY OAValFacts
    <3>2. -(-T[q0]) = T[q0] BY OAValFacts
    <3>. QED BY <3>1, <3>2, OAValFacts
  <2>. QED BY <2>1, <2>2
<1>1. T2 \in [1..K -> OAVals] BY <1>0, OAValFacts
<1>2. \A q \in 1..K : (T2[q] # empty) <=> (T[q] # empty) BY <1>0, OAValFacts
<1>3. \A q \in 1..K : abs(T2[q]) = abs(T[q]) BY <1>0
<1>4. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  BY <1>2 DEF OATabOK
<1>5. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
       PROVE T2[OASl(k)] # empty
    OBVIOUS
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OASlType
  <2>2. T[OASl(k)] # empty BY <2>1, <1>2 DEF OATabOK
  <2>. QED BY <2>1, <2>2, <1>2
<1>6. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  BY <1>2, <1>3 DEF OATabOK
<1>7. \A q \in 1..K : T[q] \in fps /\ q # q0 => T[q] # T[q0]
  <2>. SUFFICES ASSUME NEW q \in 1..K, T[q] \in fps, q # q0 PROVE T[q] # T[q0] OBVIOUS
  <2>1. abs(T[q]) # abs(T[q0]) BY OAValFacts DEF OATabOK
  <2>. QED BY <2>1, OAValFacts
<1>8. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N2))
  <2>. SUFFICES ASSUME NEW q \in 1..K, T2[q] \in fps PROVE T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N2)
    OBVIOUS
  <2>1. q # q0 /\ T2[q] = T[q] BY <1>0, OAValFacts
  <2>2. T[q] \notin OARng(E) /\ T[q] \notin OARng(N) BY <2>1 DEF OATabOK
  <2>3. T[q] # T[q0] BY <2>1, <1>7
  <2>. QED BY <2>1, <2>2, <2>3
<1>9. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(N2))
  <2>. SUFFICES ASSUME NEW q \in 1..K, T2[q] \in OANeg PROVE -T2[q] \in OARng(E) \cup OARng(N2)
    OBVIOUS
  <2>1. CASE q = q0 
    <3>1. -T2[q] = T[q0] BY <2>1, <1>0, OAValFacts
    <3>. QED BY <3>1
  <2>2. CASE q # q0 BY <2>2, <1>0 DEF OATabOK
  <2>. QED BY <2>1, <2>2
<1>10. \A f \in H : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f) \/ f \in OARng(E)
  BY <1>2, <1>3 DEF OATabOK
<1>11. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H
  BY <1>2, <1>3 DEF OATabOK
<1>. QED BY <1>1, <1>4, <1>5, <1>6, <1>8, <1>9, <1>10, <1>11 DEF OATabOK

LEMMA OATabRng ==
  ASSUME NEW T, NEW H, NEW E, NEW N, NEW E2, NEW N2, OATabOK(T, H, E, N),
         OARng(E2) \cup OARng(N2) = OARng(E) \cup OARng(N), OARng(E) \subseteq OARng(E2)
  PROVE OATabOK(T, H, E2, N2)
<1>1. \A q \in 1..K : T[q] \in fps => (T[q] \notin OARng(E2) /\ T[q] \notin OARng(N2))
  BY DEF OATabOK
<1>2. \A q \in 1..K : T[q] \in OANeg => (-T[q] \in OARng(E2) \cup OARng(N2))
  BY DEF OATabOK
<1>3. \A f \in H : (\E q \in 1..K : T[q] # empty /\ abs(T[q]) = f) \/ f \in OARng(E2)
  BY DEF OATabOK
<1>. QED BY <1>1, <1>2, <1>3 DEF OATabOK

LEMMA OAScanCas ==
  ASSUME NEW T \in [1..K -> OAVals], NEW f, NEW ix, NEW x, NEW pcv \in {"cntns", "onSnc"},
         OAScanOK(T, f, ix, x, pcv),
         NEW i \in 0..(L-1), NEW g \in fps, ~(T[OASl(i)] \in fps),
         \A k \in 0..(i-1) : T[OASl(k)] \in fps
  PROVE OAScanOK([T EXCEPT ![OASl(i)] = g], f, ix, x, pcv)
<1>. DEFINE q0 == OASl(i)
<1>. DEFINE T2 == [T EXCEPT ![q0] = g]
<1>0. /\ q0 \in 1..K
      /\ \A q \in 1..K : T2[q] = IF q = q0 THEN g ELSE T[q]
      /\ \A k \in Int : OASl(k) \in 1..K
      /\ ix \in 0..L /\ x \in 0..L
  BY OASlType DEF OAScanOK
<1>1. \A k \in Int : T[OASl(k)] # empty => T2[OASl(k)] # empty BY <1>0, OAValFacts
<1>2. \A k \in Int : T[OASl(k)] \in fps => T2[OASl(k)] = T[OASl(k)] BY <1>0
<1>3. \A k \in Int : T[OASl(k)] \in fps => T2[OASl(k)] \in fps BY <1>2
<1>4. \A k \in 0..(ix-1) : T2[OASl(k)] # empty BY <1>0, <1>1 DEF OAScanOK
<1>5. \A k \in 0..(ix-1) : k < x => (T2[OASl(k)] \in fps /\ T2[OASl(k)] # f) BY <1>0, <1>2 DEF OAScanOK
<1>6. \A j \in 0..(L-1) : T2[OASl(j)] = f =>
        \/ (pcv = "cntns" /\ j >= ix)
        \/ (j >= x /\ \A k \in 0..(j-1) : T2[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] = f
       PROVE \/ (pcv = "cntns" /\ j >= ix)
             \/ (j >= x /\ \A k \in 0..(j-1) : T2[OASl(k)] \in fps)
    OBVIOUS
  <2>1. CASE OASl(j) # q0
    <3>1. T[OASl(j)] = f BY <2>1, <1>0
    <3>2. \/ (pcv = "cntns" /\ j >= ix)
          \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
      BY <3>1 DEF OAScanOK
    <3>. QED BY <3>2, <1>3
  <2>2. CASE OASl(j) = q0
    <3>1. j = i BY <2>2, OASlInj
    <3>2. \A k \in 0..(j-1) : T2[OASl(k)] \in fps BY <3>1, <1>3
    <3>3. (pcv = "cntns" /\ j >= ix) \/ j >= x
      <4>. SUFFICES ASSUME j < x, ~(pcv = "cntns" /\ j >= ix) PROVE FALSE
        BY <1>0
      <4>1. CASE j < ix 
        <5>1. T[OASl(j)] \in fps BY <4>1, <1>0 DEF OAScanOK
        <5>. QED BY <5>1, <3>1
      <4>2. CASE j >= ix
        <5>1. pcv = "onSnc" BY <4>2
        <5>2. x <= ix BY <5>1 DEF OAScanOK
        <5>. QED BY <5>2, <4>2, <1>0
      <4>. QED BY <4>1, <4>2, <1>0
    <3>. QED BY <3>2, <3>3
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5, <1>6 DEF OAScanOK

LEMMA OAInsCas ==
  ASSUME NEW T \in [1..K -> OAVals], NEW E, NEW f, NEW ix, NEW x, NEW pcv,
         OAInsOK(T, E, f, ix, x, pcv),
         NEW i \in 0..(L-1), NEW g \in fps, ~(T[OASl(i)] \in fps),
         \A k \in 0..(i-1) : T[OASl(k)] \in fps
  PROVE OAInsOK([T EXCEPT ![OASl(i)] = g], E, f, ix, x, pcv)
<1>. DEFINE q0 == OASl(i)
<1>. DEFINE T2 == [T EXCEPT ![q0] = g]
<1>0. /\ q0 \in 1..K
      /\ \A q \in 1..K : T2[q] = IF q = q0 THEN g ELSE T[q]
      /\ \A k \in Int : OASl(k) \in 1..K
      /\ ix \in 0..L
  BY OASlType DEF OAInsOK
<1>2. \A k \in Int : T[OASl(k)] \in fps => T2[OASl(k)] = T[OASl(k)] BY <1>0
<1>3. \A k \in Int : T[OASl(k)] \in fps => T2[OASl(k)] \in fps BY <1>2
<1>4. \A k \in 0..(ix-1) : T2[OASl(k)] \in fps /\ T2[OASl(k)] # f BY <1>0, <1>2 DEF OAInsOK
<1>5. \A j \in 0..(L-1) : T2[OASl(j)] = f => \A k \in 0..(j-1) : T2[OASl(k)] \in fps
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] = f, NEW k \in 0..(j-1)
       PROVE T2[OASl(k)] \in fps
    OBVIOUS
  <2>1. CASE OASl(j) # q0
    <3>1. T[OASl(j)] = f BY <2>1, <1>0
    <3>2. T[OASl(k)] \in fps BY <3>1 DEF OAInsOK
    <3>. QED BY <3>2, <1>3
  <2>2. CASE OASl(j) = q0
    <3>1. j = i BY <2>2, OASlInj
    <3>. QED BY <3>1, <1>3
  <2>. QED BY <2>1, <2>2
<1>6. pcv = "isMth" => (ix < L /\ T2[OASl(ix)] \in fps) BY <1>0, <1>3 DEF OAInsOK
<1>. QED BY <1>0, <1>4, <1>5, <1>6 DEF OAInsOK

LEMMA OAA_pick == ASSUME OAInvA, NEW self \in Writer, pick(self) PROVE OAInvA'
<1>. USE OAAssumption
<1>1. CASE (fps \ history) = {}
  BY <1>1 DEF pick, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
<1>2. CASE (fps \ history) # {}
  <2>1. PICK f \in (fps \ history) : fp' = [fp EXCEPT ![self] = f] BY <1>2 DEF pick
  <2>. QED BY <1>2, <2>1 DEF pick, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
<1>. QED BY <1>1, <1>2

LEMMA OAA_put == ASSUME OAInvA, NEW self \in Writer, put(self) PROVE OAInvA'
  BY DEF put, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_waitEv == ASSUME OAInvA, NEW self \in Writer, waitEv(self) PROVE OAInvA'
  BY DEF waitEv, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_endWEv == ASSUME OAInvA, NEW self \in Writer, endWEv(self) PROVE OAInvA'
  BY DEF endWEv, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_chkSnc == ASSUME OAInvA, NEW self \in Writer, chkSnc(self) PROVE OAInvA'
  BY DEF chkSnc, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_cntns == ASSUME OAInvA, NEW self \in Writer, cntns(self) PROVE OAInvA'
  BY DEF cntns, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_onSnc == ASSUME OAInvA, NEW self \in Writer, onSnc(self) PROVE OAInvA'
  BY DEF onSnc, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_insrt == ASSUME OAInvA, NEW self \in Writer, insrt(self) PROVE OAInvA'
  BY DEF insrt, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_isMth == ASSUME OAInvA, NEW self \in Writer, isMth(self) PROVE OAInvA'
  BY DEF isMth, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_cas == ASSUME OAInvA, NEW self \in Writer, cas(self) PROVE OAInvA'
<1>. USE OAAssumption
<1>1. pc[self] = "cas" /\ fp[self] \in fps /\ fp[self] \in Int BY DEF cas, OAInvA, OAC_fp
<1>. DEFINE x == idx(fp[self],index[self])
<1>2. CASE table[x] = expected[self]
  <2>1. table' = [table EXCEPT ![x] = fp[self]] /\ result' = [result EXCEPT ![self] = TRUE] BY <1>2 DEF cas
  <2>2. result'[self] = TRUE BY <2>1 DEF OAInvA, OAT_res
  <2>3. history' = history \cup {fp[self]} /\ pc' = [pc EXCEPT ![self] = "pick"] BY <2>2 DEF cas
  <2>4. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY DEF cas
  <2>5. table' \in [1..K -> Int \cup {empty}] BY <2>1, <1>1 DEF OAInvA, OAT_tab
  <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
<1>3. CASE table[x] # expected[self]
  <2>1. table' = table /\ result' = [result EXCEPT ![self] = FALSE] BY <1>3 DEF cas
  <2>2. result'[self] = FALSE BY <2>1 DEF OAInvA, OAT_res
  <2>3. history' = history /\ pc' = [pc EXCEPT ![self] = "insrt"] BY <2>2 DEF cas
  <2>4. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY DEF cas
  <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
<1>. QED BY <1>2, <1>3

LEMMA OAA_tryEv == ASSUME OAInvA, NEW self \in Writer, tryEv(self) PROVE OAInvA'
  BY DEF tryEv, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_waitIns == ASSUME OAInvA, NEW self \in Writer, waitIns(self) PROVE OAInvA'
<1>1. pc[self] = "waitIns" /\ ei[self] = 1 /\ ej[self] = 1 /\ lo[self] = 0 /\ stack[self] = << >>
  BY DEF waitIns, OAInvA, OAC_reset, OAC_stack, OAEvPcs
<1>2. stack' = [stack EXCEPT ![self] = << OASaved >>]
  <2>1. [ procedure |->  "Evict", pc |->  "endEv", ei |->  ei[self], ej |->  ej[self], lo |->  lo[self] ] = OASaved
    BY <1>1 DEF OASaved
  <2>2. << OASaved >> \o << >> = << OASaved >> OBVIOUS
  <2>. QED BY <2>1, <2>2, <1>1 DEF waitIns
<1>. QED BY <1>1, <1>2 DEF waitIns, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_endEv == ASSUME OAInvA, NEW self \in Writer, endEv(self) PROVE OAInvA'
  BY DEF endEv, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_strIns == ASSUME OAInvA, NEW self \in Writer, strIns(self) PROVE OAInvA'
<1>1. ei[self] + 1 \in Int BY DEF OAInvA, OAT_ei
<1>2. mod(ei[self] + 1, K) \in 1..K BY <1>1, OASlType DEF OASl
<1>. QED BY <1>2 DEF strIns, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_nestedIns == ASSUME OAInvA, NEW self \in Writer, nestedIns(self) PROVE OAInvA'
<1>1. ej[self] \in Int /\ ej[self] + 1 \in Int BY DEF OAInvA, OAT_ej
<1>2. mod(ej[self] + 1, K) \in 1..K /\ mod(ej[self], K) \in 1..K BY <1>1, OASlType DEF OASl
<1>. QED BY <1>1, <1>2 DEF nestedIns, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_set == ASSUME OAInvA, NEW self \in Writer, set(self) PROVE OAInvA'
<1>1. ej[self] + 1 \in Int /\ ei[self] + 1 \in Int BY DEF OAInvA, OAT_ej, OAT_ei
<1>2. mod(ej[self] + 1, K) \in 1..K BY <1>1, OASlType DEF OASl
<1>. QED BY <1>1, <1>2 DEF set, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OAA_rtrn == ASSUME OAInvA, NEW self \in Writer, rtrn(self) PROVE OAInvA'
<1>1. pc[self] = "rtrn" /\ stack[self] = << OASaved >> BY DEF rtrn, OAInvA, OAC_stack, OAEvPcs
<1>2. Head(stack[self]) = OASaved /\ Tail(stack[self]) = << >> BY <1>1
<1>3. OASaved.pc = "endEv" /\ OASaved.ei = 1 /\ OASaved.ej = 1 /\ OASaved.lo = 0 BY DEF OASaved
<1>. QED BY <1>1, <1>2, <1>3 DEF rtrn, OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs

LEMMA OALargestInt == \A s \in Seq(Int) : largestElem(s) \in Int
  BY DEF largestElem, last

LEMMA OAA_flush == ASSUME OAInvA, NEW self \in Writer, flush(self) PROVE OAInvA'
<1>. USE OAAssumption
<1>0. /\ pc[self] = "flush" 
      /\ external \in Seq(Int) /\ newexternal \in Seq(Int) /\ OAInc(external) /\ OAInc(newexternal)
      /\ ei[self] \in Int /\ table \in [1..K -> Int \cup {empty}]
      /\ largestElem(newexternal) \in Int
      /\ UNCHANGED << evict, waitCnt, history, stack, ej, fp, index, result, expected >>
  BY OALargestInt DEF flush, OAInvA, OAT_ext, OAT_nx, OAS_ext, OAS_nx, OAT_ei, OAT_tab
<1>1. CASE ei[self] <= K+L
  <2>. DEFINE q0 == mod(ei[self], K)
  <2>. DEFINE v == table[q0]
  <2>1. q0 \in 1..K /\ v \in Int \cup {empty} BY <1>0, OASlType DEF OASl
  <2>2. /\ lo' = [lo EXCEPT ![self] = v]
        /\ ei' = [ei EXCEPT ![self] = ei[self] + 1]
        /\ pc' = [pc EXCEPT ![self] = "flush"]
        /\ UNCHANGED external
    BY <1>1 DEF flush
  <2>3. lo'[self] = v BY <2>2 DEF OAInvA, OAT_lo
  <2>4. CASE v # empty /\ v > largestElem(newexternal) /\
             ((ei[self] <= K /\ ~wrapped(v,ei[self])) \/ (ei[self] > K /\ wrapped(v,ei[self])))
    <3>. DEFINE S == subSeqSmaller(external, newexternal, v)
    <3>1. newexternal' = Append(newexternal \o S, v) /\ table' = [table EXCEPT ![q0] = v * (-1)]
      BY <1>1, <2>3, <2>4 DEF flush
    <3>2. v \in Int BY <2>1, <2>4
    <3>3. S \in Seq(Int) /\ OARng(S) = {x \in OARng(external) : x < v /\ x > largestElem(newexternal)}
          /\ OAInc(S)
      BY <3>2, <1>0, OASSSmall
    <3>4. newexternal \o S \in Seq(Int) BY <3>3, <1>0
    <3>5. OAInc(newexternal \o S)
      <4>1. \A x \in OARng(newexternal), y \in OARng(S) : x < y
        BY <3>3, <1>0, OAIncLast, OARngInt
      <4>. QED BY <4>1, <3>3, <1>0, OAIncConcat
    <3>6. \A z \in OARng(newexternal \o S) : z < v
      <4>1. OARng(newexternal \o S) = OARng(newexternal) \cup OARng(S) BY <3>3, <1>0, OARngConcat
      <4>2. \A z \in OARng(newexternal) : z < v BY <2>4, <1>0, OAIncLast, OARngInt, <3>2
      <4>. QED BY <4>1, <4>2, <3>3
    <3>7. newexternal' \in Seq(Int) /\ OAInc(newexternal') BY <3>1, <3>2, <3>4, <3>5, <3>6, OAIncAppend
    <3>8. table' \in [1..K -> Int \cup {empty}] BY <3>1, <3>2, <1>0
    <3>. QED BY <1>0, <2>1, <2>2, <2>3, <3>7, <3>8 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
  <2>5. CASE ~(v # empty /\ v > largestElem(newexternal) /\
             ((ei[self] <= K /\ ~wrapped(v,ei[self])) \/ (ei[self] > K /\ wrapped(v,ei[self]))))
    <3>1. UNCHANGED << table, newexternal >> BY <1>1, <2>3, <2>5 DEF flush
    <3>. QED BY <1>0, <2>1, <2>2, <2>3, <3>1 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
  <2>. QED BY <2>4, <2>5
<1>2. CASE ~(ei[self] <= K+L)
  <2>. DEFINE SL == subSeqLarger(external, newexternal)
  <2>1. /\ external' = newexternal \o SL
        /\ newexternal' = << >>
        /\ pc' = [pc EXCEPT ![self] = "rtrn"]
        /\ UNCHANGED << table, ei, lo >>
    BY <1>2 DEF flush
  <2>2. SL \in Seq(Int) /\ OAInc(SL) 
        /\ OARng(SL) = IF newexternal = << >> THEN OARng(external) ELSE {x \in OARng(external) : x > largestElem(newexternal)}
    BY <1>0, OASSLarge
  <2>3. \A x \in OARng(newexternal), y \in OARng(SL) : x < y
    <3>1. CASE newexternal = << >> 
      <4>1. OARng(newexternal) = {} BY <3>1 DEF OARng
      <4>. QED BY <4>1
    <3>2. CASE newexternal # << >>
      BY <3>2, <2>2, <1>0, OAIncLast, OARngInt
    <3>. QED BY <3>1, <3>2
  <2>4. external' \in Seq(Int) /\ OAInc(external') BY <2>1, <2>2, <2>3, <1>0, OAIncConcat
  <2>5. OAInc(<< >>) BY DEF OAInc
  <2>. QED BY <1>0, <2>1, <2>4, <2>5 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx, OAPcSet, OAEvPcs
<1>. QED BY <1>1, <1>2

LEMMA OANextA == ASSUME OAInvA, Next PROVE OAInvA'
<1>1. CASE \E self \in ProcSet : Evict(self)
  <2>1. PICK self \in Writer : Evict(self) BY <1>1 DEF ProcSet
  <2>. QED BY <2>1, OAA_strIns, OAA_nestedIns, OAA_set, OAA_flush, OAA_rtrn DEF Evict
<1>2. CASE \E self \in Writer : p(self)
  <2>1. PICK self \in Writer : p(self) BY <1>2
  <2>. QED BY <2>1, OAA_pick, OAA_put, OAA_waitEv, OAA_endWEv, OAA_chkSnc, OAA_cntns, OAA_onSnc,
              OAA_insrt, OAA_isMth, OAA_cas, OAA_tryEv, OAA_waitIns, OAA_endEv DEF p
<1>3. CASE Terminating
  <2>1. UNCHANGED vars BY <1>3 DEF Terminating
  <2>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, 
           ei, ej, lo, fp, index, result, expected >> BY <2>1 DEF vars
  <2>. QED BY <2>2 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx
<1>. QED BY <1>1, <1>2, <1>3 DEF Next

LEMMA OAB_pick == ASSUME OAInvA, OAInvB, NEW self \in Writer, pick(self) PROVE OAInvB'
<1>1. CASE (fps \ history) = {}
  BY <1>1 DEF pick, OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc
<1>2. CASE (fps \ history) # {}
  <2>1. PICK f \in (fps \ history) : fp' = [fp EXCEPT ![self] = f] BY <1>2 DEF pick
  <2>. QED BY <1>2, <2>1 DEF pick, OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc, OAT_fp
<1>. QED BY <1>1, <1>2

LEMMA OAB_put == ASSUME OAInvA, OAInvB, NEW self \in Writer, put(self) PROVE OAInvB'
  BY OAAssumption DEF put, OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc

LEMMA OAB_chkSnc == ASSUME OAInvA, OAInvB, NEW self \in Writer, chkSnc(self) PROVE OAInvB'
  BY DEF chkSnc, OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc

LEMMA OAB_insrt == ASSUME OARegB, OAInvA, OAInvB, NEW self \in Writer, insrt(self) PROVE OAInvB'
<1>. USE OAAssumption, EmptyNotInt
<1>1. pc[self] = "insrt" /\ index[self] = 0 /\ L >= 1 /\ fp[self] \in fps
  BY DEF insrt, OAInvB, B_i0, OARegB, OAInvA, OAC_fp
<1>. DEFINE q == idx(fp[self], 0)
<1>2. q \in 1..K BY <1>1, OAIdxType
<1>3. table[q] = empty \/ (table[q] \in history /\ idx(table[q], 0) = q) BY <1>2 DEF OAInvB, B_tab
<1>4. history \subseteq fps BY DEF OAInvA, OAT_hist
<1>5. expected' = [expected EXCEPT ![self] = table[q]] /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result >>
  BY <1>1 DEF insrt
<1>6. expected'[self] = table[q] BY <1>5 DEF OAInvB, B_exp
<1>7. CASE table[q] = empty
  <2>1. pc' = [pc EXCEPT ![self] = "cas"] BY <1>1, <1>6, <1>7 DEF insrt
  <2>. QED BY <1>1, <1>5, <1>6, <1>7, <2>1 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc, OAT_tab
<1>8. CASE table[q] # empty
  <2>1. table[q] \in fps /\ idx(table[q], 0) = q BY <1>3, <1>4, <1>8
  <2>2. table[q] = fp[self] BY <2>1, <1>1, OAIdxB
  <2>3. ~(table[q] < 0) BY <2>1
  <2>4. pc' = [pc EXCEPT ![self] = "isMth"] BY <1>1, <1>6, <1>8, <2>3 DEF insrt
  <2>. QED BY <1>1, <1>5, <1>6, <2>2, <2>4 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc, OAT_tab
<1>. QED BY <1>7, <1>8

LEMMA OAB_isMth == ASSUME OAInvA, OAInvB, NEW self \in Writer, isMth(self) PROVE OAInvB'
<1>1. pc[self] = "isMth" /\ index[self] = 0 /\ table[idx(fp[self], 0)] = fp[self]
  BY DEF isMth, OAInvB, B_i0, B_mth
<1>2. isMatch(fp[self], idx(fp[self], index[self]), table) BY <1>1 DEF isMatch
<1>3. pc' = [pc EXCEPT ![self] = "pick"] /\ index' = index 
      /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result, expected >>
  BY <1>1, <1>2 DEF isMth
<1>. QED BY <1>3 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc

LEMMA OAB_cas == ASSUME OAInvA, OAInvB, NEW self \in Writer, cas(self) PROVE OAInvB'
<1>. USE OAAssumption, EmptyNotInt
<1>1. pc[self] = "cas" /\ index[self] = 0 /\ expected[self] = empty /\ fp[self] \in fps
  BY DEF cas, OAInvB, B_i0, B_cas, OAInvA, OAC_fp
<1>. DEFINE q == idx(fp[self], 0)
<1>2. q \in 1..K BY <1>1, OAIdxType
<1>0. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY DEF cas
<1>3. CASE table[q] = empty
  <2>1. table' = [table EXCEPT ![q] = fp[self]] /\ result' = [result EXCEPT ![self] = TRUE] BY <1>1, <1>3 DEF cas
  <2>2. result'[self] = TRUE BY <2>1 DEF OAInvA, OAT_res
  <2>3. history' = history \cup {fp[self]} /\ pc' = [pc EXCEPT ![self] = "pick"] BY <2>2 DEF cas
  <2>4. \A g \in history : idx(g, 0) \in 1..K /\ idx(g, 0) # q 
    BY <1>3, OAIdxType DEF OAInvB, B_hist, OAInvA, OAT_hist
  <2>5. \A w \in Writer : pc[w] = "isMth" => (idx(fp[w], 0) \in 1..K /\ idx(fp[w], 0) # q)
    BY <1>3, OAIdxType DEF OAInvB, B_mth, OAInvA, OAC_fp
  <2>6. B_tab' 
    BY <2>1, <2>3, <1>1, <1>2 DEF B_tab, OAInvB, OAInvA, OAT_tab
  <2>7. B_hist' BY <2>1, <2>3, <2>4, <1>2 DEF B_hist, OAInvB, OAInvA, OAT_tab
  <2>8. B_mth' BY <2>1, <2>3, <2>5, <1>2, <1>0 DEF B_mth, OAInvB, OAInvA, OAT_tab, OAT_pc
  <2>. QED BY <2>1, <2>3, <2>6, <2>7, <2>8, <1>0 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_cas, OABPcs, OAInvA, OAT_pc
<1>4. CASE table[q] # empty
  <2>1. table' = table /\ result' = [result EXCEPT ![self] = FALSE] BY <1>1, <1>4 DEF cas
  <2>2. result'[self] = FALSE BY <2>1 DEF OAInvA, OAT_res
  <2>3. history' = history /\ pc' = [pc EXCEPT ![self] = "insrt"] BY <2>2 DEF cas
  <2>. QED BY <1>1, <2>1, <2>3, <1>0 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas, OABPcs, OAInvA, OAT_pc
<1>. QED BY <1>3, <1>4

LEMMA OANextB == ASSUME OARegB, OAInvA, OAInvB, Next PROVE OAInvB'
<1>1. CASE \E self \in ProcSet : Evict(self)
  <2>1. PICK self \in Writer : Evict(self) BY <1>1 DEF ProcSet
  <2>2. pc[self] \in OABPcs BY DEF OAInvB, B_pc
  <2>. QED BY <2>1, <2>2 DEF Evict, strIns, nestedIns, set, flush, rtrn, OABPcs
<1>2. CASE \E self \in Writer : p(self)
  <2>1. PICK self \in Writer : p(self) BY <1>2
  <2>2. pc[self] \in OABPcs BY DEF OAInvB, B_pc
  <2>3. ~waitEv(self) /\ ~endWEv(self) /\ ~cntns(self) /\ ~onSnc(self) /\ ~tryEv(self) /\ ~waitIns(self) /\ ~endEv(self)
    BY <2>2 DEF waitEv, endWEv, cntns, onSnc, tryEv, waitIns, endEv, OABPcs
  <2>. QED BY <2>1, <2>3, OAB_pick, OAB_put, OAB_chkSnc, OAB_insrt, OAB_isMth, OAB_cas DEF p
<1>3. CASE Terminating
  <2>1. UNCHANGED vars BY <1>3 DEF Terminating
  <2>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, 
           ei, ej, lo, fp, index, result, expected >> BY <2>1 DEF vars
  <2>. QED BY <2>2 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas
<1>. QED BY <1>1, <1>2, <1>3 DEF Next

LEMMA OAStructN ==
  ASSUME OAInvA, OAInvC, NEW self \in Writer, NEW v,
         pc' = [pc EXCEPT ![self] = v],
         pc[self] \notin OAHoldPcs \cup OAWaitPcs, v \notin OAHoldPcs \cup OAWaitPcs,
         pc[self] \in OAWaitPut => evict = FALSE,
         evict' = evict, waitCnt' = waitCnt, newexternal' = newexternal
  PROVE C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. \A w \in Writer : pc'[w] = IF w = self THEN v ELSE pc[w] BY <1>0
<1>2. C_ev' BY DEF OAInvC, C_ev
<1>3. C_evh' BY <1>1 DEF OAInvC, C_evh
<1>4. C_uh' BY <1>1 DEF OAInvC, C_uh
<1>5. C_wc' 
  <2>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1
  <2>. QED BY <2>1 DEF OAInvC, C_wc
<1>6. C_mx' 
  <2>. SUFFICES ASSUME NEW e \in Writer, pc'[e] \in OAEvEnd, NEW w \in Writer \ {e} PROVE pc'[w] \in OAWaitPut
    BY DEF C_mx
  <2>1. e # self /\ pc[e] \in OAEvEnd BY <1>1 DEF OAEvEnd, OAHoldPcs
  <2>2. pc[w] \in OAWaitPut BY <2>1 DEF OAInvC, C_mx
  <2>3. CASE w = self
    <3>1. evict = FALSE BY <2>2, <2>3
    <3>2. \A u \in Writer : pc[u] \notin OAHoldPcs BY <3>1 DEF OAInvC, C_evh
    <3>. QED BY <3>2, <2>1 DEF OAEvEnd, OAHoldPcs
  <2>. QED BY <2>2, <2>3, <1>1
<1>7. C_nx' 
  <2>1. pc[self] # "flush" BY DEF OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <1>1 DEF OAInvC, C_nx, OAHoldPcs, OAEvPcs
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7

LEMMA OAStructE ==
  ASSUME OAInvA, OAInvC, NEW self \in Writer, NEW v,
         pc' = [pc EXCEPT ![self] = v], pc[self] \in OAEvEnd, v \in OAEvEnd,
         evict' = evict, waitCnt' = waitCnt
  PROVE C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. \A w \in Writer : pc'[w] = IF w = self THEN v ELSE pc[w] BY <1>0
<1>2. C_ev' BY DEF OAInvC, C_ev
<1>3. C_evh' BY <1>1 DEF OAInvC, C_evh, OAEvEnd, OAHoldPcs
<1>4. C_uh' BY <1>1 DEF OAInvC, C_uh, OAEvEnd, OAHoldPcs
<1>5. C_wc' 
  <2>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1 DEF OAEvEnd, OAWaitPcs, OAEvPcs
  <2>. QED BY <2>1 DEF OAInvC, C_wc
<1>6. C_mx' 
  <2>. SUFFICES ASSUME NEW e \in Writer, pc'[e] \in OAEvEnd, NEW w \in Writer \ {e} PROVE pc'[w] \in OAWaitPut
    BY DEF C_mx
  <2>1. CASE e = self 
    <3>1. pc[w] \in OAWaitPut BY <2>1 DEF OAInvC, C_mx
    <3>. QED BY <3>1, <2>1, <1>1
  <2>2. CASE e # self
    <3>1. pc[e] \in OAEvEnd BY <2>2, <1>1
    <3>. QED BY <3>1, <2>2 DEF OAInvC, C_uh, OAEvEnd, OAHoldPcs
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA OAFrameW == 
  ASSUME NEW w \in Writer, OAWrOK(w), pc'[w] = pc[w], index'[w] = index[w], expected'[w] = expected[w], 
         fp'[w] = fp[w], table' = table, external' = external 
  PROVE OAWrOK(w)'
  BY DEF OAWrOK

LEMMA OAFrameE == 
  ASSUME NEW e \in Writer, OAEvOK(e), pc'[e] = pc[e], ei'[e] = ei[e], ej'[e] = ej[e], lo'[e] = lo[e], 
         table' = table, history' = history, external' = external, newexternal' = newexternal 
  PROVE OAEvOK(e)'
  BY DEF OAEvOK, OATStar

\* Other writers' eviction state is irrelevant when the acting writer is not waiting:
\* nobody is in an eviction state.
LEMMA OANoEv ==
  ASSUME OAInvC, NEW self \in Writer, pc[self] \notin OAWaitPut \cup OAEvEnd
  PROVE \A e \in Writer : pc[e] \notin OAEvEnd
  BY DEF OAInvC, C_mx

LEMMA OANoEv2 ==
  ASSUME OAInvC, NEW self \in Writer, pc[self] \in OAEvEnd
  PROVE /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
        /\ \A w \in Writer \ {self} : pc[w] \notin OAHoldPcs
  BY DEF OAInvC, C_mx, OAWaitPut, OAHoldPcs, OAWaitPcs, OAEvPcs

\* Frame for the data conjuncts that only depend on unchanged variables
LEMMA OADataFrame ==
  ASSUME OAInvC, UNCHANGED << table, external, newexternal, history, lo >>,
         index' \in [Writer -> Int], expected' \in [Writer -> Int \cup {empty}]
  PROVE C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  BY DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge

LEMMA OAC_pickV == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, NEW v \in {"Done", "put"}, 
                      pc[self] = "pick",
                      UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >>,
                      pc' = [pc EXCEPT ![self] = v], \A w \in Writer \ {self} : fp'[w] = fp[w]
                   PROVE OAInvC'
<1>1. pc[self] = "pick" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >>
  OBVIOUS
<1>2. pc' = [pc EXCEPT ![self] = v] /\ \A w \in Writer \ {self} : fp'[w] = fp[w]
  OBVIOUS
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>3. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  BY <1>1, <1>2, OAStructN DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, OADataFrame DEF OAInvC, C_idx, C_exp
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>0, <1>2, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>0, <1>1, <1>2, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>0, <1>1, <1>2 DEF C_t1, OAInvC
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>0, <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>0, <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7 DEF OAInvC

LEMMA OAC_pick == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, pick(self) PROVE OAInvC'
<1>1. pc[self] = "pick" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >>
  BY DEF pick
<1>2. CASE (fps \ history) = {} 
  <2>1. pc' = [pc EXCEPT ![self] = "Done"] /\ fp' = fp BY <1>2 DEF pick
  <2>. QED BY <1>1, <2>1, OAC_pickV
<1>3. CASE (fps \ history) # {} 
  <2>1. PICK f \in (fps \ history) : fp' = [fp EXCEPT ![self] = f] /\ pc' = [pc EXCEPT ![self] = "put"] BY <1>3 DEF pick
  <2>2. \A w \in Writer \ {self} : fp'[w] = fp[w] BY <2>1 DEF OAInvA, OAT_fp
  <2>. QED BY <1>1, <2>1, <2>2, OAC_pickV
<1>. QED BY <1>2, <1>3

LEMMA OAC_put == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, put(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. /\ pc[self] = "put" 
      /\ index' = [index EXCEPT ![self] = 0] /\ expected' = [expected EXCEPT ![self] = L]
      /\ UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp >>
  BY DEF put
<1>2. index' \in [Writer -> Int] /\ expected' \in [Writer -> Int \cup {empty}] /\ index'[self] = 0 /\ expected'[self] = L
  BY <1>1 DEF OAInvC, C_idx, C_exp
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, <1>2, OADataFrame
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>0, <1>1, <2>1 DEF OAEvOK, put
  <2>2. CASE e # self BY <1>0, <1>1, <2>2, OAFrameE DEF OAInvC, C_e, put
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>0, <1>1 DEF C_t1, OAInvC, put
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>0, <1>1, <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs, put
  <2>2. CASE w # self BY <1>0, <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w, put, OAInvC, C_idx, C_exp
  <2>. QED BY <2>1, <2>2
<1>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  <2>1. CASE evict
    <3>1. waitCnt' = waitCnt + 1 /\ pc' = [pc EXCEPT ![self] = "waitEv"] BY <2>1, <1>1 DEF put
    <3>2. \A w \in Writer : pc'[w] = IF w = self THEN "waitEv" ELSE pc[w] BY <3>1, <1>0
    <3>3. C_ev' /\ C_evh' /\ C_uh' BY <3>2, <1>1 DEF OAInvC, C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
    <3>4. C_wc'
      <4>. DEFINE S == {w \in Writer : pc[w] \in OAWaitPcs}
      <4>1. {w \in Writer : pc'[w] \in OAWaitPcs} = S \cup {self} BY <3>2 DEF OAWaitPcs
      <4>2. self \notin S BY <1>1 DEF OAWaitPcs
      <4>3. IsFiniteSet(S) BY WriterFinite, OAFST!FS_Subset, OABrFin
      <4>4. Cardinality(S \cup {self}) = Cardinality(S) + 1 BY <4>2, <4>3, OAFST!FS_AddElement, OABrFin, OABrCard
      <4>. QED BY <4>1, <4>4, <3>1 DEF OAInvC, C_wc
    <3>5. C_mx' 
      <4>. SUFFICES ASSUME NEW e \in Writer, pc'[e] \in OAEvEnd, NEW w \in Writer \ {e} PROVE pc'[w] \in OAWaitPut
        BY DEF C_mx
      <4>1. e # self /\ pc[e] \in OAEvEnd BY <3>2 DEF OAEvEnd, OAEvPcs
      <4>. QED BY <4>1, <3>2 DEF OAInvC, C_mx, OAWaitPut, OAWaitPcs
    <3>6. C_nx' BY <3>2, <1>1, <1>0 DEF OAInvC, C_nx
    <3>. QED BY <3>3, <3>4, <3>5, <3>6
  <2>2. CASE ~evict
    <3>1. waitCnt' = waitCnt /\ pc' = [pc EXCEPT ![self] = "chkSnc"] BY <2>2, <1>1 DEF put
    <3>2. evict = FALSE BY <2>2 DEF OAInvC, C_ev
    <3>. QED BY <3>1, <3>2, <1>1, OAStructN DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF OAInvC

LEMMA OAC_waitEv == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, waitEv(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. /\ pc[self] = "waitEv" /\ evict = FALSE /\ pc' = [pc EXCEPT ![self] = "endWEv"]
      /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >>
  BY DEF waitEv
<1>2. \A w \in Writer : pc'[w] = IF w = self THEN "endWEv" ELSE pc[w] BY <1>1, <1>0
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, OADataFrame DEF OAInvC, C_idx, C_exp
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>2, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>1, <1>2, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>1, <1>2 DEF C_t1, OAInvC
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  <2>1. C_ev' /\ C_evh' /\ C_uh' BY <1>1, <1>2 DEF OAInvC, C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
  <2>2. C_wc' 
    <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1, <1>2 DEF OAWaitPcs
    <3>. QED BY <3>1, <1>1 DEF OAInvC, C_wc
  <2>3. C_mx' 
    <3>1. \A w \in Writer : pc[w] \notin OAHoldPcs BY <1>1 DEF OAInvC, C_evh
    <3>. QED BY <3>1, <1>2 DEF C_mx, OAEvEnd, OAHoldPcs, OAEvPcs
  <2>4. C_nx' BY <1>1, <1>2 DEF OAInvC, C_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF OAInvC

LEMMA OAC_endWEv == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, endWEv(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. /\ pc[self] = "endWEv" /\ waitCnt' = waitCnt - 1 /\ pc' = [pc EXCEPT ![self] = "put"]
      /\ UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp, index, result, expected >>
  BY DEF endWEv
<1>2. \A w \in Writer : pc'[w] = IF w = self THEN "put" ELSE pc[w] BY <1>1, <1>0
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, OADataFrame DEF OAInvC, C_idx, C_exp
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>2, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>1, <1>2, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>1, <1>2 DEF C_t1, OAInvC
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  <2>1. C_ev' /\ C_evh' /\ C_uh' BY <1>1, <1>2 DEF OAInvC, C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
  <2>2. C_wc' 
    <3>. DEFINE S == {w \in Writer : pc[w] \in OAWaitPcs}
    <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = S \ {self} BY <1>1, <1>2 DEF OAWaitPcs
    <3>2. self \in S BY <1>1 DEF OAWaitPcs
    <3>3. IsFiniteSet(S) BY WriterFinite, OAFST!FS_Subset, OABrFin
    <3>4. Cardinality(S \ {self}) = Cardinality(S) - 1 BY <3>2, <3>3, OAFST!FS_RemoveElement, OABrFin, OABrCard
    <3>. QED BY <3>1, <3>4, <1>1 DEF OAInvC, C_wc
  <2>3. C_mx' 
    <3>. SUFFICES ASSUME NEW e \in Writer, pc'[e] \in OAEvEnd, NEW w \in Writer \ {e} PROVE pc'[w] \in OAWaitPut
      BY DEF C_mx
    <3>1. e # self /\ pc[e] \in OAEvEnd BY <1>2 DEF OAEvEnd, OAEvPcs
    <3>. QED BY <3>1, <1>2 DEF OAInvC, C_mx, OAWaitPut, OAWaitPcs
  <2>4. C_nx' BY <1>1, <1>2 DEF OAInvC, C_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF OAInvC

LEMMA OAC_tryEv == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, tryEv(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. /\ pc[self] = "tryEv" 
      /\ UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >>
  BY DEF tryEv
<1>3. \A e \in Writer : pc[e] \notin OAEvEnd BY <1>1, OANoEv DEF OAWaitPut, OAEvEnd, OAEvPcs, OAWaitPcs
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, OADataFrame DEF OAInvC, C_idx, C_exp
<1>2. PICK v \in {"waitIns", "put"} : pc' = [pc EXCEPT ![self] = v] 
  BY DEF tryEv
<1>9. \A w \in Writer : pc'[w] = IF w = self THEN v ELSE pc[w] BY <1>2, <1>0
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>9, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>1, <1>9, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>1, <1>9 DEF C_t1, OAInvC
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>9, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>1, <1>9, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  <2>1. CASE evict = FALSE
    <3>1. evict' = TRUE /\ v = "waitIns" BY <2>1, <1>1, <1>2, <1>0 DEF tryEv
    <3>2. \A w \in Writer : pc[w] \notin OAHoldPcs BY <2>1 DEF OAInvC, C_evh
    <3>3. C_ev' /\ C_evh' /\ C_uh' BY <3>1, <3>2, <1>9 DEF C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
    <3>4. C_wc' 
      <4>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1, <1>9, <3>1 DEF OAWaitPcs
      <4>. QED BY <4>1, <1>1 DEF OAInvC, C_wc
    <3>5. C_mx' BY <3>1, <3>2, <1>9 DEF C_mx, OAEvEnd, OAHoldPcs, OAEvPcs
    <3>6. C_nx' BY <3>1, <3>2, <1>9, <1>1 DEF OAInvC, C_nx, OAHoldPcs, OAEvPcs
    <3>. QED BY <3>3, <3>4, <3>5, <3>6
  <2>2. CASE evict # FALSE
    <3>1. evict' = evict /\ v = "put" BY <2>2, <1>1, <1>2, <1>0 DEF tryEv
    <3>2. C_ev' /\ C_evh' /\ C_uh' BY <3>1, <1>9, <1>1 DEF OAInvC, C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
    <3>3. C_wc' 
      <4>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1, <1>9, <3>1 DEF OAWaitPcs
      <4>. QED BY <4>1, <1>1 DEF OAInvC, C_wc
    <3>4. C_mx' BY <3>1, <1>3, <1>9 DEF C_mx, OAEvEnd, OAEvPcs
    <3>5. C_nx' BY <3>1, <1>9, <1>1 DEF OAInvC, C_nx
    <3>. QED BY <3>2, <3>3, <3>4, <3>5
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF OAInvC

LEMMA OAC_endEv == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, endEv(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. /\ pc[self] = "endEv" /\ evict' = FALSE /\ pc' = [pc EXCEPT ![self] = "put"]
      /\ UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >>
  BY DEF endEv
<1>2. \A w \in Writer : pc'[w] = IF w = self THEN "put" ELSE pc[w] BY <1>1, <1>0
<1>3. \A w \in Writer \ {self} : pc[w] \in OAWaitPut /\ pc[w] \notin OAHoldPcs BY <1>1, OANoEv2 DEF OAEvEnd, OAEvPcs
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  BY <1>1, OADataFrame DEF OAInvC, C_idx, C_exp
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>2, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>1, <1>2, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' 
  <2>1. \A w \in Writer : pc[w] \notin {"nestedIns", "set"} BY <1>1, <1>3 DEF OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <1>1 DEF C_t1, OAInvC
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
  <2>1. \A w \in Writer : pc'[w] \notin OAHoldPcs BY <1>2, <1>3 DEF OAHoldPcs, OAEvPcs
  <2>2. C_ev' /\ C_evh' /\ C_uh' BY <2>1, <1>1 DEF C_ev, C_evh, C_uh
  <2>3. C_wc' 
    <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1, <1>2 DEF OAWaitPcs
    <3>. QED BY <3>1, <1>1 DEF OAInvC, C_wc
  <2>4. C_mx' BY <2>1 DEF C_mx, OAEvEnd, OAHoldPcs, OAEvPcs
  <2>5. C_nx' BY <2>1, <1>1, <1>3 DEF OAInvC, C_nx, OAHoldPcs, OAEvPcs
  <2>. QED BY <2>2, <2>3, <2>4, <2>5
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF OAInvC

LEMMA OAC_rtrn == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, rtrn(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej
<1>1. pc[self] = "rtrn" /\ stack[self] = << OASaved >> BY DEF rtrn, OAInvA, OAC_stack, OAEvPcs
<1>2. Head(stack[self]) = OASaved BY <1>1
<1>3. OASaved.pc = "endEv" /\ OASaved.ei = 1 /\ OASaved.ej = 1 /\ OASaved.lo = 0 BY DEF OASaved
<1>4. /\ pc' = [pc EXCEPT ![self] = "endEv"] /\ ei' = [ei EXCEPT ![self] = 1]
      /\ ej' = [ej EXCEPT ![self] = 1] /\ lo' = [lo EXCEPT ![self] = 0]
      /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >>
  BY <1>2, <1>3 DEF rtrn
<1>5. \A w \in Writer : pc'[w] = IF w = self THEN "endEv" ELSE pc[w] BY <1>4, <1>0
<1>6. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <1>4, OAStructE DEF OAEvEnd, OAEvPcs
<1>7. C_nx' 
  <2>1. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, OANoEv2 DEF OAEvEnd, OAEvPcs
  <2>2. newexternal = << >> BY <1>1, <2>1 DEF OAInvC, C_nx, OAWaitPut, OAWaitPcs
  <2>. QED BY <2>2, <1>4 DEF C_nx
<1>8. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  <2>1. lo' \in [Writer -> OAVals \cup {0}] BY <1>4 DEF OAInvC, C_lo
  <2>2. \A w \in Writer : lo'[w] \in {0, empty} \cup history \cup {-g : g \in history} BY <1>4, <1>0 DEF OAInvC, C_loh
  <2>. QED BY <1>4, <2>1, <2>2 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>9. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>5, <2>1 DEF OAEvOK
  <2>2. CASE e # self BY <1>4, <1>5, <2>2, OAFrameE, <1>0 DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>10. C_t1' 
  <2>1. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, OANoEv2 DEF OAEvEnd, OAEvPcs
  <2>2. OATabOK(table, history, external, newexternal) BY <1>1, <2>1 DEF OAInvC, C_t1, OAWaitPut, OAWaitPcs
  <2>. QED BY <2>2, <1>4 DEF C_t1
<1>11. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>5, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>4, <1>5, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF OAInvC

LEMMA OAC_waitIns == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, waitIns(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej
<1>1. /\ pc[self] = "waitIns" 
      /\ waitCnt = Cardinality(Writer) - 1 + Cardinality(Reader)
      /\ pc' = [pc EXCEPT ![self] = "strIns"] /\ ei' = [ei EXCEPT ![self] = 1]
      /\ ej' = [ej EXCEPT ![self] = 1] /\ lo' = [lo EXCEPT ![self] = 0]
      /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >>
  BY DEF waitIns
<1>2. \A w \in Writer : pc'[w] = IF w = self THEN "strIns" ELSE pc[w] BY <1>1, <1>0
<1>3. \A w \in Writer \ {self} : pc[w] \notin OAHoldPcs BY <1>1 DEF OAInvC, C_uh, OAHoldPcs, OAEvPcs
<1>4. \A w \in Writer \ {self} : pc[w] \in OAWaitPcs
  <2>. DEFINE S == {w \in Writer : pc[w] \in OAWaitPcs}
  <2>1. S \subseteq Writer \ {self} BY <1>1 DEF OAWaitPcs
  <2>2. IsFiniteSet(Writer \ {self}) /\ Cardinality(Writer \ {self}) = Cardinality(Writer) - 1
    BY WriterFinite, OAFST!FS_RemoveElement, OABrFin, OABrCard
  <2>3. Cardinality(S) = waitCnt BY DEF OAInvC, C_wc
  <2>4. Cardinality(Reader) \in Nat BY ReaderFinite, OAFST!FS_CardinalityType, OABrFin, OABrCard
  <2>5. Cardinality(S) <= Cardinality(Writer \ {self}) /\ (Cardinality(Writer \ {self}) = Cardinality(S) => Writer \ {self} = S)
    BY <2>1, <2>2, OAFST!FS_Subset, OABrFin, OABrCard
  <2>6. Cardinality(Writer) \in Nat BY WriterFinite, OAFST!FS_CardinalityType, OABrFin, OABrCard
  <2>7. Cardinality(S) \in Nat BY <2>1, <2>2, OAFST!FS_Subset, OAFST!FS_CardinalityType, OABrFin, OABrCard
  <2>8. Writer \ {self} = S BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <1>1
  <2>. QED BY <2>8
<1>5. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx'
  <2>1. C_ev' /\ C_evh' /\ C_uh' BY <1>1, <1>2, <1>3 DEF OAInvC, C_ev, C_evh, C_uh, OAHoldPcs, OAEvPcs
  <2>2. C_wc' 
    <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY <1>1, <1>2 DEF OAWaitPcs
    <3>. QED BY <3>1, <1>1 DEF OAInvC, C_wc
  <2>3. C_mx' BY <1>2, <1>4 DEF C_mx, OAEvEnd, OAWaitPut, OAWaitPcs, OAEvPcs
  <2>4. C_nx' 
    <3>1. \A w \in Writer : pc[w] # "flush" BY <1>1, <1>3 DEF OAHoldPcs, OAEvPcs
    <3>. QED BY <3>1, <1>1 DEF OAInvC, C_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>6. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  <2>1. lo' \in [Writer -> OAVals \cup {0}] BY <1>1 DEF OAInvC, C_lo
  <2>2. \A w \in Writer : lo'[w] \in {0, empty} \cup history \cup {-g : g \in history} BY <1>1, <1>0 DEF OAInvC, C_loh
  <2>. QED BY <1>1, <2>1, <2>2 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>7. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>1, <1>2, <2>1, <1>0 DEF OAEvOK
  <2>2. CASE e # self BY <1>1, <1>2, <2>2, OAFrameE, <1>0 DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>8. C_t1' 
  <2>1. \A w \in Writer : pc[w] \notin {"nestedIns", "set"} BY <1>1, <1>3 DEF OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <1>1 DEF C_t1, OAInvC
<1>9. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <1>2, <2>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>2. CASE w # self BY <1>1, <1>2, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>5, <1>6, <1>7, <1>8, <1>9 DEF OAInvC

LEMMA OAActive == 
  ASSUME OAInvC, NEW self \in Writer, pc[self] \notin OAWaitPut \cup OAEvEnd
  PROVE /\ OATabOK(table, history, external, newexternal) 
        /\ newexternal = << >> 
        /\ \A e \in Writer : pc[e] \notin OAEvEnd
<1>1. \A e \in Writer : pc[e] \notin OAEvEnd BY OANoEv
<1>2. OATabOK(table, history, external, newexternal) BY <1>1 DEF OAInvC, C_t1, OAEvEnd, OAEvPcs
<1>3. newexternal = << >> BY <1>1 DEF OAInvC, C_nx, OAEvEnd, OAEvPcs
<1>. QED BY <1>1, <1>2, <1>3

LEMMA OAScanStart == ASSUME NEW T, NEW f PROVE OAScanOK(T, f, 0, L, "cntns")
  BY OAAssumption DEF OAScanOK

LEMMA OAInsStart == ASSUME NEW T, NEW H, NEW f \in fps, OATabOK(T, H, << >>, << >>) 
  PROVE OAInsOK(T, << >>, f, 0, L, "insrt")
<1>1. OARng(<< >>) = {} BY DEF OARng
<1>2. \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f, NEW k \in 0..(j-1) PROVE T[OASl(k)] \in fps
    OBVIOUS
  <2>0. T \in [1..K -> OAVals] BY DEF OATabOK
  <2>1. OASl(k) \in 1..K /\ OASl(j) \in 1..K BY OASlType, OAAssumption
  <2>2. f # empty BY OAValFacts
  <2>3. T[OASl(k)] # empty BY <2>2 DEF OATabOK
  <2>4. ~(T[OASl(k)] \in OANeg) BY <2>1, <1>1 DEF OATabOK
  <2>. QED BY <2>3, <2>4, <2>0, <2>1, OAValFacts
<1>. QED BY <1>1, <1>2, OAAssumption DEF OAInsOK

\* prefix property of a table
LEMMA OATabPrefix == ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N)
  PROVE \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] # empty
  BY DEF OATabOK

LEMMA OAScanEmpty == 
  ASSUME NEW T \in [1..K -> OAVals], NEW f \in fps, NEW i, NEW x, OAScanOK(T, f, i, x, "cntns"), i < L, 
         T[OASl(i)] = empty,
         \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] # empty
  PROVE OAScanOK(T, f, i, minimum(x, i), "onSnc")
<1>0. i \in 0..L /\ x \in 0..L /\ i \in 0..(L-1) /\ L \in Nat BY OAAssumption DEF OAScanOK
<1>1. minimum(x, i) \in 0..L /\ minimum(x, i) <= i /\ minimum(x, i) <= x BY <1>0 DEF minimum
<1>2. \A k \in 0..(i-1) : T[OASl(k)] # empty BY DEF OAScanOK
<1>3. \A k \in 0..(i-1) : k < minimum(x, i) => (T[OASl(k)] \in fps /\ T[OASl(k)] # f) BY <1>1 DEF OAScanOK
<1>4. \A j \in 0..(L-1) : T[OASl(j)] = f => (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f 
       PROVE j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps
    OBVIOUS
  <2>1. \/ (j >= i)
        \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
    BY DEF OAScanOK
  <2>2. f # empty BY OAValFacts
  <2>3. ~(j >= i)
    <3>. SUFFICES ASSUME j >= i PROVE FALSE OBVIOUS
    <3>1. j # i BY <2>2
    <3>2. i \in 0..(j-1) BY <3>1, <1>0
    <3>. QED BY <3>2, <2>2
  <2>. QED BY <2>1, <2>3, <1>1, <1>0
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>0 DEF OAScanOK

LEMMA OAScanMarked == 
  ASSUME NEW T \in [1..K -> OAVals], NEW f \in fps, NEW i, NEW x, OAScanOK(T, f, i, x, "cntns"), i < L, 
         T[OASl(i)] \in OANeg
  PROVE OAScanOK(T, f, i+1, minimum(x, i), "cntns")
<1>0. i \in 0..L /\ x \in 0..L /\ i \in 0..(L-1) /\ L \in Nat BY OAAssumption DEF OAScanOK
<1>1. minimum(x, i) \in 0..L /\ minimum(x, i) <= i /\ minimum(x, i) <= x BY <1>0 DEF minimum
<1>2. \A k \in 0..(i+1-1) : T[OASl(k)] # empty BY <1>0, OAValFacts DEF OAScanOK
<1>3. \A k \in 0..(i+1-1) : k < minimum(x, i) => (T[OASl(k)] \in fps /\ T[OASl(k)] # f) BY <1>1, <1>0 DEF OAScanOK
<1>4. \A j \in 0..(L-1) : T[OASl(j)] = f => 
          \/ ("cntns" = "cntns" /\ j >= i+1) 
          \/ (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f 
       PROVE \/ j >= i+1
             \/ (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
    OBVIOUS
  <2>1. \/ (j >= i)
        \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
    BY DEF OAScanOK
  <2>2. j # i BY OAValFacts
  <2>. QED BY <2>1, <2>2, <1>1, <1>0
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>0 DEF OAScanOK

LEMMA OAScanPos == 
  ASSUME NEW T \in [1..K -> OAVals], NEW f \in fps, NEW i, NEW x, OAScanOK(T, f, i, x, "cntns"), i < L, 
         T[OASl(i)] \in fps, T[OASl(i)] # f
  PROVE OAScanOK(T, f, i+1, x, "cntns")
<1>0. i \in 0..L /\ x \in 0..L /\ i \in 0..(L-1) /\ L \in Nat BY OAAssumption DEF OAScanOK
<1>2. \A k \in 0..(i+1-1) : T[OASl(k)] # empty BY <1>0, OAValFacts DEF OAScanOK
<1>3. \A k \in 0..(i+1-1) : k < x => (T[OASl(k)] \in fps /\ T[OASl(k)] # f) BY <1>0 DEF OAScanOK
<1>4. \A j \in 0..(L-1) : T[OASl(j)] = f => 
          \/ ("cntns" = "cntns" /\ j >= i+1) 
          \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f 
       PROVE \/ j >= i+1
             \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
    OBVIOUS
  <2>1. \/ (j >= i)
        \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
    BY DEF OAScanOK
  <2>2. j # i OBVIOUS
  <2>. QED BY <2>1, <2>2, <1>0
<1>. QED BY <1>2, <1>3, <1>4, <1>0 DEF OAScanOK

LEMMA OAScanEnd == 
  ASSUME NEW T, NEW f, NEW i, NEW x, OAScanOK(T, f, i, x, "cntns"), ~(i < L)
  PROVE OAScanOK(T, f, i, x, "onSnc")
<1>0. i \in 0..L /\ x \in 0..L /\ i = L BY OAAssumption DEF OAScanOK
<1>. QED BY <1>0 DEF OAScanOK

LEMMA OAScanToIns ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x, OAScanOK(T, f, i, x, "onSnc"), f \notin OARng(E)
  PROVE OAInsOK(T, E, f, x, -1, "insrt")
<1>0. i \in 0..L /\ x \in 0..L /\ x <= i BY DEF OAScanOK
<1>1. \A k \in 0..(x-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f BY <1>0 DEF OAScanOK
<1>2. \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps BY DEF OAScanOK
<1>. QED BY <1>0, <1>1, <1>2 DEF OAInsOK

LEMMA OAInsToCas ==
  ASSUME NEW T \in [1..K -> OAVals], NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "insrt"), i < L,
         T[OASl(i)] = empty \/ T[OASl(i)] \in OANeg
  PROVE OAInsOK(T, E, f, i, T[OASl(i)], "cas")
<1>1. OASl(i) \in 1..K BY OASlType DEF OAInsOK
<1>. QED BY <1>1, OAValFacts DEF OAInsOK

LEMMA OAInsToMth ==
  ASSUME NEW T \in [1..K -> OAVals], NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "insrt"), i < L,
         T[OASl(i)] \in fps
  PROVE OAInsOK(T, E, f, i, T[OASl(i)], "isMth")
  BY DEF OAInsOK

LEMMA OAMthToIns ==
  ASSUME NEW T \in [1..K -> OAVals], NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "isMth"),
         T[OASl(i)] # f
  PROVE OAInsOK(T, E, f, i+1, x, "insrt")
<1>0. i \in 0..(L-1) /\ T[OASl(i)] \in fps /\ L \in Nat BY OAAssumption DEF OAInsOK
<1>1. \A k \in 0..(i+1-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f BY <1>0 DEF OAInsOK
<1>. QED BY <1>0, <1>1 DEF OAInsOK

LEMMA OACasToIns ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "cas")
  PROVE OAInsOK(T, E, f, i, x, "insrt")
  BY DEF OAInsOK

LEMMA OAC_normal ==
  ASSUME OAInvA, OAInvC, NEW self \in Writer, NEW v,
    pc' = [pc EXCEPT ![self] = v],
    pc[self] \notin OAHoldPcs \cup OAWaitPcs \cup OAWaitPut, v \notin OAHoldPcs \cup OAWaitPcs,
    UNCHANGED << table, external, newexternal, evict, waitCnt, history, ei, ej, lo, fp >>,
    \A w \in Writer \ {self} : index'[w] = index[w] /\ expected'[w] = expected[w],
    index' \in [Writer -> Int], expected' \in [Writer -> Int \cup {empty}],
    OAWrOK(self)'
  PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] BY DEF OAInvA, OAT_pc
<1>1. \A w \in Writer : pc'[w] = IF w = self THEN v ELSE pc[w] BY <1>0
<1>3. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' BY OAStructN
<1>4. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY OADataFrame
<1>5. C_e' 
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <1>1, <2>1 DEF OAEvOK, OAHoldPcs, OAEvPcs
  <2>2. CASE e # self BY <1>1, <2>2, OAFrameE DEF OAInvC, C_e
  <2>. QED BY <2>1, <2>2
<1>6. C_t1' BY <1>1 DEF C_t1, OAInvC, OAHoldPcs, OAEvPcs
<1>7. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <2>1
  <2>2. CASE w # self BY <1>1, <2>2, OAFrameW DEF OAInvC, C_w
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7 DEF OAInvC

LEMMA OAC_chkSnc == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, chkSnc(self) PROVE OAInvC'
<1>0. pc \in [Writer -> OAPcSet] /\ fp[self] \in fps BY DEF OAInvA, OAT_pc, OAC_fp, chkSnc
<1>1. pc[self] = "chkSnc" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> 
  BY DEF chkSnc
<1>2. OATabOK(table, history, external, newexternal) /\ newexternal = << >> 
  BY <1>1, OAActive DEF OAWaitPut, OAWaitPcs, OAEvEnd, OAEvPcs
<1>3. index[self] = 0 /\ expected[self] = L BY <1>1 DEF OAInvC, C_w, OAWrOK
<1>9. index' \in [Writer -> Int] /\ expected' \in [Writer -> Int \cup {empty}] BY <1>1 DEF OAInvC, C_idx, C_exp
<1>4. CASE external # << >>
  <2>1. pc' = [pc EXCEPT ![self] = "cntns"] BY <1>4 DEF chkSnc
  <2>2. OAWrOK(self)' 
    <3>1. pc'[self] = "cntns" BY <2>1, <1>0
    <3>2. OAScanOK(table, fp[self], 0, L, "cntns") BY OAScanStart
    <3>. QED BY <3>1, <3>2, <1>1, <1>3 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, <1>1, <1>9, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>5. CASE external = << >>
  <2>1. pc' = [pc EXCEPT ![self] = "insrt"] BY <1>5 DEF chkSnc
  <2>2. OAWrOK(self)' 
    <3>1. pc'[self] = "insrt" BY <2>1, <1>0
    <3>2. OAInsOK(table, external, fp[self], 0, L, "insrt") BY <1>0, <1>2, <1>5, OAInsStart
    <3>. QED BY <3>1, <3>2, <1>1, <1>3 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, <1>1, <1>9, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>4, <1>5

LEMMA OAC_cntns == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, cntns(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ fp[self] \in fps /\ table \in [1..K -> OAVals]
      /\ index \in [Writer -> Int] /\ expected \in [Writer -> Int \cup {empty}]
  BY DEF OAInvA, OAT_pc, OAC_fp, cntns, OAInvC, C_tab, C_idx, C_exp
<1>1. pc[self] = "cntns" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> 
  BY DEF cntns
<1>2. OATabOK(table, history, external, newexternal) /\ newexternal = << >> 
  BY <1>1, OAActive DEF OAWaitPut, OAWaitPcs, OAEvEnd, OAEvPcs
<1>3. OAScanOK(table, fp[self], index[self], expected[self], "cntns") BY <1>1 DEF OAInvC, C_w, OAWrOK, OAScanPcs
<1>4. index[self] \in 0..L /\ expected[self] \in 0..L BY <1>3 DEF OAScanOK
<1>. DEFINE f == fp[self]
<1>. DEFINE i == index[self]
<1>. DEFINE x == expected[self]
<1>5. CASE i < L
  <2>1. idx(f, i) = OASl(i) BY <1>5, <1>4, <1>0, OAIdxC
  <2>. DEFINE q == OASl(i)
  <2>0. q \in 1..K /\ table[q] \in OAVals BY <1>4, <1>0, OASlType
  <2>2. CASE isMatch(f, q, table)
    <3>1. pc' = [pc EXCEPT ![self] = "pick"] /\ UNCHANGED << index, expected >> BY <2>1, <2>2, <1>5 DEF cntns
    <3>2. OAWrOK(self)' BY <3>1, <1>0 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>2, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>3. CASE ~isMatch(f, q, table) /\ table[q] = empty
    <3>1. /\ expected' = [expected EXCEPT ![self] = minimum(x, i)] 
          /\ pc' = [pc EXCEPT ![self] = "onSnc"] /\ index' = index 
      BY <2>1, <2>3, <1>5 DEF cntns, isEmpty
    <3>2. OAScanOK(table, f, i, minimum(x, i), "onSnc") BY <2>3, <1>0, <1>3, <1>5, <1>2, OATabPrefix, OAScanEmpty
    <3>3. minimum(x, i) \in Int BY <1>4 DEF minimum
    <3>4. OAWrOK(self)' BY <3>1, <3>2, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>3, <3>4, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>4. CASE ~isMatch(f, q, table) /\ table[q] # empty /\ table[q] < 0
    <3>1. /\ expected' = [expected EXCEPT ![self] = minimum(x, i)] 
          /\ index' = [index EXCEPT ![self] = i + 1]
          /\ pc' = [pc EXCEPT ![self] = "cntns"]
      BY <2>1, <2>4, <1>5 DEF cntns, isEmpty, isMarked
    <3>2. table[q] \in OANeg BY <2>0, <2>4, OAValFacts
    <3>3. OAScanOK(table, f, i+1, minimum(x, i), "cntns") BY <3>2, <1>0, <1>3, <1>5, OAScanMarked
    <3>4. minimum(x, i) \in Int BY <1>4 DEF minimum
    <3>5. OAWrOK(self)' BY <3>1, <3>3, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>4, <3>5, <1>0, <1>1, <1>4, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>5. CASE ~isMatch(f, q, table) /\ table[q] # empty /\ ~(table[q] < 0)
    <3>1. /\ expected' = expected
          /\ index' = [index EXCEPT ![self] = i + 1]
          /\ pc' = [pc EXCEPT ![self] = "cntns"]
      BY <2>1, <2>5, <1>5 DEF cntns, isEmpty, isMarked
    <3>2. table[q] \in fps /\ table[q] # f BY <2>0, <2>5, OAValFacts DEF isMatch
    <3>3. OAScanOK(table, f, i+1, x, "cntns") BY <3>2, <1>0, <1>3, <1>5, OAScanPos
    <3>5. OAWrOK(self)' BY <3>1, <3>3, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>5, <1>0, <1>1, <1>4, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>. QED BY <2>2, <2>3, <2>4, <2>5
<1>6. CASE ~(i < L)
  <2>1. pc' = [pc EXCEPT ![self] = "onSnc"] /\ UNCHANGED << index, expected >> BY <1>6 DEF cntns
  <2>2. OAScanOK(table, f, i, x, "onSnc") BY <1>3, <1>6, OAScanEnd
  <2>3. OAWrOK(self)' BY <2>1, <2>2, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>3, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>5, <1>6

LEMMA OAC_onSnc == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, onSnc(self) PROVE OAInvC'
<1>0. /\ pc \in [Writer -> OAPcSet] /\ fp[self] \in fps
      /\ index \in [Writer -> Int] /\ expected \in [Writer -> Int \cup {empty}]
  BY DEF OAInvA, OAT_pc, OAC_fp, onSnc, OAInvC, C_idx, C_exp
<1>1. pc[self] = "onSnc" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> 
  BY DEF onSnc
<1>3. OAScanOK(table, fp[self], index[self], expected[self], "onSnc") BY <1>1 DEF OAInvC, C_w, OAWrOK, OAScanPcs
<1>4. index[self] \in 0..L /\ expected[self] \in 0..L BY <1>3 DEF OAScanOK
<1>5. CASE containsElem(external, fp[self])
  <2>1. pc' = [pc EXCEPT ![self] = "pick"] /\ UNCHANGED << index, expected >> BY <1>5 DEF onSnc
  <2>2. OAWrOK(self)' BY <2>1, <1>0 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>6. CASE ~containsElem(external, fp[self])
  <2>1. /\ index' = [index EXCEPT ![self] = expected[self]]
        /\ expected' = [expected EXCEPT ![self] = -1]
        /\ pc' = [pc EXCEPT ![self] = "insrt"]
    BY <1>6 DEF onSnc
  <2>2. fp[self] \notin OARng(external) BY <1>6 DEF containsElem, OARng
  <2>3. OAInsOK(table, external, fp[self], expected[self], -1, "insrt") BY <2>2, <1>3, OAScanToIns
  <2>4. OAWrOK(self)' BY <2>1, <2>3, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>4, <1>0, <1>1, <1>4, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>5, <1>6

LEMMA OAC_insrt == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, insrt(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ fp[self] \in fps /\ table \in [1..K -> OAVals]
      /\ index \in [Writer -> Int] /\ expected \in [Writer -> Int \cup {empty}]
  BY DEF OAInvA, OAT_pc, OAC_fp, insrt, OAInvC, C_tab, C_idx, C_exp
<1>1. pc[self] = "insrt" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result >> 
  BY DEF insrt
<1>2. OATabOK(table, history, external, newexternal) /\ newexternal = << >> 
  BY <1>1, OAActive DEF OAWaitPut, OAWaitPcs, OAEvEnd, OAEvPcs
<1>3. OAInsOK(table, external, fp[self], index[self], expected[self], "insrt") BY <1>1 DEF OAInvC, C_w, OAWrOK, OAInsPcs
<1>4. index[self] \in 0..L /\ fp[self] \notin OARng(external) BY <1>3 DEF OAInsOK
<1>. DEFINE f == fp[self]
<1>. DEFINE i == index[self]
<1>5. CASE i < L
  <2>1. idx(f, i) = OASl(i) BY <1>5, <1>4, <1>0, OAIdxC
  <2>. DEFINE q == OASl(i)
  <2>0. q \in 1..K /\ table[q] \in OAVals BY <1>4, <1>0, OASlType
  <2>2. expected' = [expected EXCEPT ![self] = table[q]] BY <2>1, <1>5 DEF insrt
  <2>3. expected'[self] = table[q] BY <2>2, <1>0
  <2>9. expected' \in [Writer -> Int \cup {empty}] BY <2>2, <2>0, <1>0, OAValFacts
  <2>4. CASE table[q] = empty \/ (table[q] < 0 /\ table[q] # (-1) * f)
    <3>1. pc' = [pc EXCEPT ![self] = "cas"] BY <2>1, <2>3, <2>4, <1>5 DEF insrt
    <3>2. table[q] = empty \/ table[q] \in OANeg BY <2>4, <2>0, OAValFacts
    <3>3. OAInsOK(table, external, f, i, table[q], "cas") BY <3>2, <1>0, <1>3, <1>5, OAInsToCas
    <3>4. OAWrOK(self)' BY <3>1, <3>3, <2>3, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>4, <2>2, <2>9, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>5. CASE ~(table[q] = empty \/ (table[q] < 0 /\ table[q] # (-1) * f))
    <3>1. pc' = [pc EXCEPT ![self] = "isMth"] BY <2>1, <2>3, <2>5, <1>5 DEF insrt
    <3>2. table[q] \in fps
      <4>1. ~(table[q] \in OANeg)
        <5>. SUFFICES ASSUME table[q] \in OANeg PROVE FALSE OBVIOUS
        <5>1. table[q] < 0 BY OAValFacts
        <5>2. table[q] = (-1) * f BY <5>1, <2>5
        <5>3. -table[q] \in OARng(external) \cup OARng(newexternal) BY <1>2, <2>0 DEF OATabOK
        <5>4. -table[q] = f BY <5>2, <1>0, OAValFacts
        <5>5. OARng(newexternal) = {} BY <1>2 DEF OARng
        <5>. QED BY <5>3, <5>4, <5>5, <1>4
      <4>. QED BY <4>1, <2>5, <2>0, OAValFacts
    <3>3. OAInsOK(table, external, f, i, table[q], "isMth") BY <3>2, <1>0, <1>3, <1>5, OAInsToMth
    <3>4. OAWrOK(self)' BY <3>1, <3>3, <2>3, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>4, <2>2, <2>9, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>. QED BY <2>4, <2>5
<1>6. CASE ~(i < L)
  <2>1. pc' = [pc EXCEPT ![self] = "tryEv"] /\ UNCHANGED expected BY <1>6 DEF insrt
  <2>2. OAWrOK(self)' BY <2>1, <1>0 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>5, <1>6

LEMMA OAC_isMth == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, isMth(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ fp[self] \in fps /\ table \in [1..K -> OAVals]
      /\ index \in [Writer -> Int] /\ expected \in [Writer -> Int \cup {empty}]
  BY DEF OAInvA, OAT_pc, OAC_fp, isMth, OAInvC, C_tab, C_idx, C_exp
<1>1. pc[self] = "isMth" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result, expected >> 
  BY DEF isMth
<1>3. OAInsOK(table, external, fp[self], index[self], expected[self], "isMth") BY <1>1 DEF OAInvC, C_w, OAWrOK, OAInsPcs
<1>4. index[self] \in 0..(L-1) /\ table[OASl(index[self])] \in fps BY <1>3 DEF OAInsOK
<1>. DEFINE f == fp[self]
<1>. DEFINE i == index[self]
<1>2. idx(f, i) = OASl(i) BY <1>4, <1>0, OAIdxC
<1>5. CASE isMatch(f, OASl(i), table)
  <2>1. pc' = [pc EXCEPT ![self] = "pick"] /\ index' = index BY <1>2, <1>5 DEF isMth
  <2>2. OAWrOK(self)' BY <2>1, <1>0 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>6. CASE ~isMatch(f, OASl(i), table)
  <2>1. index' = [index EXCEPT ![self] = i + 1] /\ pc' = [pc EXCEPT ![self] = "insrt"] BY <1>2, <1>6 DEF isMth
  <2>2. OAInsOK(table, external, f, i+1, expected[self], "insrt") BY <1>6, <1>0, <1>3, OAMthToIns DEF isMatch
  <2>3. OAWrOK(self)' BY <2>1, <2>2, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>3, <1>0, <1>1, <1>4, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>5, <1>6

LEMMA OAWrCas == 
  ASSUME NEW w \in Writer, OAWrOK(w), table \in [1..K -> OAVals], 
         NEW i \in 0..(L-1), NEW g \in fps, ~(table[OASl(i)] \in fps), 
         \A k \in 0..(i-1) : table[OASl(k)] \in fps, 
         table' = [table EXCEPT ![OASl(i)] = g], 
         pc'[w] = pc[w], index'[w] = index[w], expected'[w] = expected[w], fp'[w] = fp[w], external' = external
  PROVE OAWrOK(w)'
<1>1. pc[w] \in OAScanPcs => OAScanOK(table', fp[w], index[w], expected[w], pc[w])
  <2>. SUFFICES ASSUME pc[w] \in OAScanPcs PROVE OAScanOK(table', fp[w], index[w], expected[w], pc[w])
    OBVIOUS
  <2>1. OAScanOK(table, fp[w], index[w], expected[w], pc[w]) BY DEF OAWrOK
  <2>2. pc[w] \in {"cntns", "onSnc"} BY DEF OAScanPcs
  <2>. QED BY <2>1, <2>2, OAScanCas
<1>2. pc[w] \in OAInsPcs => OAInsOK(table', external, fp[w], index[w], expected[w], pc[w])
  <2>. SUFFICES ASSUME pc[w] \in OAInsPcs PROVE OAInsOK(table', external, fp[w], index[w], expected[w], pc[w])
    OBVIOUS
  <2>1. OAInsOK(table, external, fp[w], index[w], expected[w], pc[w]) BY DEF OAWrOK
  <2>. QED BY <2>1, OAInsCas
<1>. QED BY <1>1, <1>2 DEF OAWrOK

LEMMA OAC_cas == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, cas(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ fp[self] \in fps /\ table \in [1..K -> OAVals]
      /\ index \in [Writer -> Int] /\ expected \in [Writer -> Int \cup {empty}]
      /\ result \in [Writer -> BOOLEAN]
  BY DEF OAInvA, OAT_pc, OAC_fp, cas, OAInvC, C_tab, C_idx, C_exp, OAT_res
<1>1. pc[self] = "cas" /\ UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> 
  BY DEF cas
<1>2. /\ OATabOK(table, history, external, newexternal) /\ newexternal = << >> 
      /\ \A e \in Writer : pc[e] \notin OAEvEnd
  BY <1>1, OAActive DEF OAWaitPut, OAWaitPcs, OAEvEnd, OAEvPcs
<1>3. OAInsOK(table, external, fp[self], index[self], expected[self], "cas") BY <1>1 DEF OAInvC, C_w, OAWrOK, OAInsPcs
<1>. DEFINE f == fp[self]
<1>. DEFINE i == index[self]
<1>. DEFINE x == expected[self]
<1>4. /\ i \in 0..(L-1) /\ x \in OAVals /\ x \notin fps /\ f \notin OARng(external)
      /\ \A k \in 0..(i-1) : table[OASl(k)] \in fps /\ table[OASl(k)] # f
      /\ \A j \in 0..(L-1) : table[OASl(j)] = f => \A k \in 0..(j-1) : table[OASl(k)] \in fps
  BY <1>3 DEF OAInsOK
<1>5. idx(f, i) = OASl(i) BY <1>4, <1>0, OAIdxC
<1>. DEFINE q == OASl(i)
<1>6. q \in 1..K BY <1>4, OASlType
<1>7. CASE table[q] = x
  <2>1. table' = [table EXCEPT ![q] = f] /\ result' = [result EXCEPT ![self] = TRUE] BY <1>5, <1>7 DEF cas
  <2>2. result'[self] = TRUE BY <2>1, <1>0
  <2>3. history' = history \cup {f} /\ pc' = [pc EXCEPT ![self] = "pick"] BY <2>2 DEF cas
  <2>4. \A w \in Writer : pc'[w] = IF w = self THEN "pick" ELSE pc[w] BY <2>3, <1>0
  <2>5. ~(table[q] \in fps) BY <1>7, <1>4
  <2>6. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' 
    BY <1>1, <2>3, OAStructN DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
  <2>7. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
    BY <2>1, <2>3, <1>1, <1>6, <1>0, OAValFacts DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>8. C_th' 
    BY <2>1, <2>3, <1>6, <1>0, OAValFacts DEF OAInvC, C_th
  <2>9. C_t1' 
    <3>1. OARng(newexternal) = {} BY <1>2 DEF OARng
    <3>2. OATabOK([table EXCEPT ![OASl(i)] = f], history \cup {f}, external, newexternal)
      BY <3>1, <1>2, <1>4, <2>5, <1>0, OATabCas
    <3>. QED BY <3>2, <2>1, <2>3, <1>1 DEF C_t1
  <2>10. C_e' 
    <3>1. \A e \in Writer : pc'[e] \notin {"strIns", "nestedIns", "set"} BY <2>4, <1>2 DEF OAEvEnd, OAEvPcs
    <3>. QED BY <3>1 DEF C_e, OAEvOK
  <2>11. C_w'
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
    <3>1. CASE w = self BY <2>4, <3>1 DEF OAWrOK, OAScanPcs, OAInsPcs
    <3>2. CASE w # self 
      <4>1. OAWrOK(w) BY DEF OAInvC, C_w
      <4>2. \A k \in 0..(i-1) : table[OASl(k)] \in fps BY <1>4
      <4>. QED BY <4>1, <4>2, <3>2, <2>1, <2>4, <2>5, <1>0, <1>1, <1>4, OAWrCas
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>6, <2>7, <2>8, <2>9, <2>10, <2>11 DEF OAInvC
<1>8. CASE table[q] # x
  <2>1. table' = table /\ result' = [result EXCEPT ![self] = FALSE] BY <1>5, <1>8 DEF cas
  <2>2. result'[self] = FALSE BY <2>1, <1>0
  <2>3. history' = history /\ pc' = [pc EXCEPT ![self] = "insrt"] BY <2>2 DEF cas
  <2>4. OAInsOK(table, external, f, i, x, "insrt") BY <1>3, OACasToIns
  <2>5. OAWrOK(self)' BY <2>1, <2>3, <2>4, <1>0, <1>1 DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>3, <2>5, <1>0, <1>1, OAC_normal DEF OAHoldPcs, OAWaitPcs, OAWaitPut, OAEvPcs
<1>. QED BY <1>7, <1>8

LEMMA OAWaitVac == ASSUME NEW w \in Writer, pc'[w] \in OAWaitPut PROVE OAWrOK(w)' /\ OAEvOK(w)'
  BY DEF OAWrOK, OAEvOK, OAWaitPut, OAWaitPcs, OAScanPcs, OAInsPcs

LEMMA OAEvVacW == ASSUME NEW w \in Writer, pc'[w] \in OAEvEnd PROVE OAWrOK(w)'
  BY DEF OAWrOK, OAEvEnd, OAEvPcs, OAScanPcs, OAInsPcs

LEMMA OACompare == \A a, i, b, j : compare(a, i, b, j) <= -1 => (a \in fps /\ b \in fps)
  BY DEF compare

\* Common facts while self is evicting
LEMMA OAEvCtx ==
  ASSUME OAInvA, OAInvC, NEW self \in Writer, pc[self] \in OAEvEnd
  PROVE /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
        /\ pc[self] # "flush" => newexternal = << >>
        /\ pc[self] \notin {"nestedIns", "set"} => OATabOK(table, history, external, newexternal)
<1>1. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY OANoEv2
<1>2. pc[self] # "flush" => newexternal = << >> BY <1>1 DEF OAInvC, C_nx, OAWaitPut, OAWaitPcs
<1>3. pc[self] \notin {"nestedIns", "set"} => OATabOK(table, history, external, newexternal) 
  BY <1>1 DEF OAInvC, C_t1, OAWaitPut, OAWaitPcs
<1>. QED BY <1>1, <1>2, <1>3

LEMMA OATabVal == ASSUME OAInvC, NEW q \in 1..K
  PROVE /\ table[q] \in OAVals 
        /\ table[q] \in {empty} \cup history \cup {-g : g \in history}
<1>1. table[q] \in OAVals BY DEF OAInvC, C_tab
<1>2. table[q] # empty => abs(table[q]) \in history BY DEF OAInvC, C_th
<1>3. CASE table[q] \in fps BY <1>2, <1>3, OAValFacts
<1>4. CASE table[q] \in OANeg 
  <2>1. abs(table[q]) = -table[q] /\ table[q] \in Int BY <1>4, OAValFacts
  <2>2. table[q] = -(abs(table[q])) BY <2>1
  <2>. QED BY <1>2, <1>4, <2>2, OAValFacts
<1>. QED BY <1>1, <1>3, <1>4, OAValFacts

LEMMA OAC_strIns == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, strIns(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ table \in [1..K -> OAVals]
      /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej, OAInvC, C_tab
<1>1. pc[self] = "strIns" /\ UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ej, fp, index, result, expected >>
  BY DEF strIns
<1>2. /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
      /\ newexternal = << >>
      /\ OATabOK(table, history, external, newexternal)
  BY <1>1, OAEvCtx DEF OAEvEnd, OAEvPcs
<1>3. ej[self] = ei[self] BY <1>1 DEF OAInvC, C_e, OAEvOK
<1>4. CASE ei[self] <= K+L
  <2>. DEFINE q == mod(ei[self] + 1, K)
  <2>1. q \in 1..K /\ q = OASl(ej[self] + 1) BY <1>0, <1>3, OASlType DEF OASl
  <2>2. lo' = [lo EXCEPT ![self] = table[q]] /\ pc' = [pc EXCEPT ![self] = "nestedIns"] /\ ei' = ei
    BY <1>4 DEF strIns
  <2>3. \A w \in Writer : pc'[w] = IF w = self THEN "nestedIns" ELSE pc[w] BY <2>2, <1>0
  <2>4. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>2, OAStructE DEF OAEvEnd, OAEvPcs
  <2>5. C_nx' BY <1>1, <1>2 DEF C_nx
  <2>6. table[q] \in OAVals /\ table[q] \in {empty} \cup history \cup {-g : g \in history} BY <2>1, OATabVal
  <2>7. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
    BY <1>1, <2>2, <2>6, <1>0 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>8. C_e'
    <3>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
    <3>1. CASE e = self 
      <4>1. lo'[self] = table[q] BY <2>2, <1>0
      <4>2. table'[OASl(ej'[self] + 1)] = lo'[self] BY <4>1, <2>1, <1>1
      <4>3. OATStar(self)' = table 
        <5>1. OATStar(self)' = [table EXCEPT ![q] = table[q]] BY <4>1, <2>1, <1>1 DEF OATStar
        <5>. QED BY <5>1, <1>0, <2>1
      <4>4. OATabOK(OATStar(self)', history', external', newexternal') BY <4>3, <1>1, <1>2
      <4>. QED BY <3>1, <2>3, <4>2, <4>4 DEF OAEvOK
    <3>2. CASE e # self BY <3>2, <2>3, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>9. C_t1' BY <2>3 DEF C_t1
  <2>10. C_w' 
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
    <3>1. CASE w = self BY <3>1, <2>3, OAEvVacW DEF OAEvEnd, OAEvPcs
    <3>2. CASE w # self BY <3>2, <2>3, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>4, <2>5, <2>7, <2>8, <2>9, <2>10 DEF OAInvC
<1>5. CASE ~(ei[self] <= K+L)
  <2>2. ei' = [ei EXCEPT ![self] = 1] /\ pc' = [pc EXCEPT ![self] = "flush"] /\ lo' = lo
    BY <1>5 DEF strIns
  <2>3. \A w \in Writer : pc'[w] = IF w = self THEN "flush" ELSE pc[w] BY <2>2, <1>0
  <2>4. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>2, OAStructE DEF OAEvEnd, OAEvPcs
  <2>5. C_nx' BY <2>3 DEF C_nx
  <2>7. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
    BY <1>1, <2>2, <1>0 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>8. C_e'
    <3>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
    <3>1. CASE e = self BY <3>1, <2>3 DEF OAEvOK
    <3>2. CASE e # self BY <3>2, <2>3, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>9. C_t1' 
    <3>1. \A w \in Writer : pc'[w] \notin {"nestedIns", "set"} BY <2>3, <1>2 DEF OAWaitPut, OAWaitPcs
    <3>. QED BY <3>1, <1>1, <1>2 DEF C_t1
  <2>10. C_w' 
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
    <3>1. CASE w = self BY <3>1, <2>3, OAEvVacW DEF OAEvEnd, OAEvPcs
    <3>2. CASE w # self BY <3>2, <2>3, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>4, <2>5, <2>7, <2>8, <2>9, <2>10 DEF OAInvC
<1>. QED BY <1>4, <1>5

LEMMA OAC_nestedIns == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, nestedIns(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ table \in [1..K -> OAVals]
      /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej, OAInvC, C_tab
<1>1. pc[self] = "nestedIns" /\ UNCHANGED << external, newexternal, evict, waitCnt, history, stack, ei, lo, fp, index, result, expected >>
  BY DEF nestedIns
<1>2. /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
      /\ newexternal = << >>
  BY <1>1, OAEvCtx DEF OAEvEnd, OAEvPcs
<1>3. (lo[self] \in fps \/ table[OASl(ej[self] + 1)] = lo[self]) /\ OATabOK(OATStar(self), history, external, newexternal)
  BY <1>1 DEF OAInvC, C_e, OAEvOK
<1>. DEFINE a == OASl(ej[self])
<1>. DEFINE b == OASl(ej[self] + 1)
<1>4. a \in 1..K /\ b \in 1..K /\ a = mod(ej[self], K) /\ b = mod(ej[self] + 1, K) BY <1>0, OASlType DEF OASl
<1>5. CASE compare(lo[self], mod(ei[self] + 1, K), table[a], a) <= -1
  <2>1. lo[self] \in fps /\ table[a] \in fps BY <1>5, OACompare, <1>4
  <2>2. table' = [table EXCEPT ![b] = table[a]] /\ ej' = [ej EXCEPT ![self] = ej[self] - 1]
    BY <1>5, <1>4 DEF nestedIns
  <2>3. PICK v \in {"set", "nestedIns"} : pc' = [pc EXCEPT ![self] = v]
    BY <1>5, <1>4 DEF nestedIns
  <2>4. \A w \in Writer : pc'[w] = IF w = self THEN v ELSE pc[w] BY <2>3, <1>0
  <2>5. a # b
    <3>1. OATStar(self)[b] = lo[self] BY <1>0, <1>4 DEF OATStar
    <3>2. OATStar(self)[b] # empty BY <3>1, <2>1, OAValFacts
    <3>3. \E k \in 0..(L-1) : b = OASl(k) BY <3>2, <1>3, <1>4 DEF OATabOK
    <3>4. K >= 2 BY <3>3
    <3>. QED BY <3>4, OASlSucc, <1>0
  <2>6. OATStar(self)' = [[table EXCEPT ![b] = table[a]] EXCEPT ![a] = lo[self]]
    <3>1. ej'[self] + 1 = ej[self] BY <2>2, <1>0
    <3>. QED BY <3>1, <2>2, <1>1 DEF OATStar
  <2>7. OATabOK(OATStar(self)', history', external', newexternal')
    <3>1. OATStar(self) = [table EXCEPT ![b] = lo[self]] BY DEF OATStar
    <3>2. OATabOK([[table EXCEPT ![b] = table[a]] EXCEPT ![a] = lo[self]], history, external, newexternal)
      BY <3>1, <1>3, <1>4, <2>1, <2>5, <1>0, OATabSwap
    <3>. QED BY <3>2, <2>6, <1>1
  <2>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>3, OAStructE DEF OAEvEnd, OAEvPcs
  <2>9. C_nx' BY <1>1, <1>2 DEF C_nx
  <2>10. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
    <3>1. table[a] \in OAVals /\ abs(table[a]) \in history BY <1>4, <2>1, OAValFacts DEF OAInvC, C_th, C_tab
    <3>. QED BY <1>1, <2>2, <3>1, <1>0, <1>4 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>11. C_e'
    <3>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
    <3>1. CASE e = self BY <3>1, <2>4, <2>1, <2>7, <1>1 DEF OAEvOK
    <3>2. CASE e # self BY <3>2, <2>4, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>12. C_t1' BY <2>4 DEF C_t1
  <2>13. C_w' 
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
    <3>1. CASE w = self BY <3>1, <2>4, OAEvVacW DEF OAEvEnd, OAEvPcs
    <3>2. CASE w # self BY <3>2, <2>4, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF OAInvC
<1>6. CASE ~(compare(lo[self], mod(ei[self] + 1, K), table[a], a) <= -1)
  <2>2. table' = table /\ ej' = ej /\ pc' = [pc EXCEPT ![self] = "set"]
    BY <1>6, <1>4 DEF nestedIns
  <2>4. \A w \in Writer : pc'[w] = IF w = self THEN "set" ELSE pc[w] BY <2>2, <1>0
  <2>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>2, OAStructE DEF OAEvEnd, OAEvPcs
  <2>9. C_nx' BY <1>1, <1>2, <2>2 DEF C_nx
  <2>10. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
    BY <1>1, <2>2, <1>0 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>11. C_e'
    <3>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
    <3>1. CASE e = self BY <3>1, <2>4, <1>3, <2>2, <1>1 DEF OAEvOK, OATStar
    <3>2. CASE e # self BY <3>2, <2>4, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>12. C_t1' BY <2>4 DEF C_t1
  <2>13. C_w' 
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
    <3>1. CASE w = self BY <3>1, <2>4, OAEvVacW DEF OAEvEnd, OAEvPcs
    <3>2. CASE w # self BY <3>2, <2>4, <1>2, OAWaitVac
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF OAInvC
<1>. QED BY <1>5, <1>6

LEMMA OAC_set == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, set(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ table \in [1..K -> OAVals]
      /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej, OAInvC, C_tab
<1>1. /\ pc[self] = "set" 
      /\ table' = [table EXCEPT ![mod(ej[self] + 1, K)] = lo[self]]
      /\ ej' = [ej EXCEPT ![self] = ei[self] + 1]
      /\ ei' = [ei EXCEPT ![self] = ei[self] + 1]
      /\ pc' = [pc EXCEPT ![self] = "strIns"]
      /\ UNCHANGED << external, newexternal, evict, waitCnt, history, stack, lo, fp, index, result, expected >>
  BY DEF set
<1>2. /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
      /\ newexternal = << >>
  BY <1>1, OAEvCtx DEF OAEvEnd, OAEvPcs
<1>3. OATabOK(OATStar(self), history, external, newexternal)
  BY <1>1 DEF OAInvC, C_e, OAEvOK
<1>4. table' = OATStar(self) BY <1>1 DEF OATStar, OASl
<1>5. \A w \in Writer : pc'[w] = IF w = self THEN "strIns" ELSE pc[w] BY <1>1, <1>0
<1>6. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, OAStructE DEF OAEvEnd, OAEvPcs
<1>7. C_nx' BY <1>1, <1>2 DEF C_nx
<1>8. OATabOK(table', history', external', newexternal') BY <1>3, <1>4, <1>1
<1>9. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
  <2>1. table' \in [1..K -> OAVals] /\ \A q \in 1..K : table'[q] # empty => abs(table'[q]) \in history
    BY <1>8, <1>1 DEF OATabOK
  <2>. QED BY <1>1, <2>1 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
  <2>1. CASE e = self BY <2>1, <1>5, <1>1, <1>0 DEF OAEvOK
  <2>2. CASE e # self BY <2>2, <1>5, <1>2, OAWaitVac
  <2>. QED BY <2>1, <2>2
<1>11. C_t1' BY <1>8 DEF C_t1
<1>12. C_w' 
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
  <2>1. CASE w = self BY <2>1, <1>5, OAEvVacW DEF OAEvEnd, OAEvPcs
  <2>2. CASE w # self BY <2>2, <1>5, <1>2, OAWaitVac
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>6, <1>7, <1>9, <1>10, <1>11, <1>12 DEF OAInvC

LEMMA OAC_flush == ASSUME OARegC, OAInvA, OAInvC, NEW self \in Writer, flush(self) PROVE OAInvC'
<1>. USE OAAssumption
<1>0. /\ pc \in [Writer -> OAPcSet] /\ table \in [1..K -> OAVals]
      /\ lo \in [Writer -> Int \cup {empty}] /\ ei \in [Writer -> Int] /\ ej \in [Writer -> Int]
      /\ external \in Seq(Int) /\ newexternal \in Seq(Int) /\ OAInc(external) /\ OAInc(newexternal)
      /\ history \subseteq fps
      /\ OARng(external) \subseteq history /\ OARng(newexternal) \subseteq history
  BY DEF OAInvA, OAT_pc, OAT_lo, OAT_ei, OAT_ej, OAInvC, C_tab, OAT_ext, OAT_nx, OAS_ext, OAS_nx, OAT_hist, C_eh, C_nh
<1>1. pc[self] = "flush" /\ UNCHANGED << evict, waitCnt, history, stack, ej, fp, index, result, expected >>
  BY DEF flush
<1>2. /\ \A w \in Writer \ {self} : pc[w] \in OAWaitPut
      /\ OATabOK(table, history, external, newexternal)
  BY <1>1, OAEvCtx DEF OAEvEnd, OAEvPcs
<1>3. OAMerge(external, newexternal) BY DEF OAInvC, C_mg
<1>4. largestElem(newexternal) \in Nat BY <1>0, OALargestNat
<1>5. CASE ei[self] <= K+L
  <2>. DEFINE q0 == mod(ei[self], K)
  <2>. DEFINE v == table[q0]
  <2>1. q0 \in 1..K BY <1>0, OASlType DEF OASl
  <2>2. /\ lo' = [lo EXCEPT ![self] = v]
        /\ ei' = [ei EXCEPT ![self] = ei[self] + 1]
        /\ pc' = [pc EXCEPT ![self] = "flush"]
        /\ UNCHANGED external
    BY <1>5 DEF flush
  <2>3. lo'[self] = v BY <2>2, <1>0
  <2>4. \A w \in Writer : pc'[w] = pc[w] BY <2>2, <1>0, <1>1
  <2>5. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>2, OAStructE DEF OAEvEnd, OAEvPcs
  <2>6. C_nx' BY <2>4, <1>1 DEF C_nx
  <2>7. v \in OAVals /\ v \in {empty} \cup history \cup {-g : g \in history} BY <2>1, OATabVal
  <2>8. C_e' /\ C_w'
    <3>1. C_e'
      <4>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
      <4>1. CASE e = self BY <4>1, <2>4, <1>1 DEF OAEvOK
      <4>2. CASE e # self BY <4>2, <2>4, <1>2, OAWaitVac
      <4>. QED BY <4>1, <4>2
    <3>2. C_w' 
      <4>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
      <4>1. CASE w = self BY <4>1, <2>4, <1>1, OAEvVacW DEF OAEvEnd, OAEvPcs
      <4>2. CASE w # self BY <4>2, <2>4, <1>2, OAWaitVac
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <3>2
  <2>9. C_lo' /\ C_loh' /\ C_idx' /\ C_exp' /\ C_eh'
    BY <2>2, <2>3, <2>7, <1>0, <1>1 DEF OAInvC, C_lo, C_loh, C_idx, C_exp, C_eh
  <2>10. CASE v # empty /\ v > largestElem(newexternal) /\
             ((ei[self] <= K /\ ~wrapped(v,ei[self])) \/ (ei[self] > K /\ wrapped(v,ei[self])))
    <3>. DEFINE S == subSeqSmaller(external, newexternal, v)
    <3>. DEFINE N2 == Append(newexternal \o S, v)
    <3>1. newexternal' = N2 /\ table' = [table EXCEPT ![q0] = v * (-1)]
      BY <2>10, <2>3, <1>5 DEF flush
    <3>2. v \in fps 
      <4>1. v > 0 BY <2>10, <1>4, <2>7, OAValFacts
      <4>. QED BY <4>1, <2>7, <2>10, OAValFacts
    <3>3. v \in Int /\ v * (-1) = -v /\ -v \in OANeg /\ abs(-v) = v BY <3>2, OAValFacts
    <3>4. v \notin OARng(external) BY <3>2, <2>1, <1>2 DEF OATabOK
    <3>5. S \in Seq(Int) /\ OARng(S) = {x \in OARng(external) : x < v /\ x > largestElem(newexternal)}
      BY <3>3, <1>0, OASSSmall
    <3>6. OARng(N2) = OARng(newexternal) \cup OARng(S) \cup {v}
      <4>1. newexternal \o S \in Seq(Int) BY <3>5, <1>0
      <4>2. OARng(N2) = OARng(newexternal \o S) \cup {v} BY <4>1, <3>3, OARngAppend
      <4>3. OARng(newexternal \o S) = OARng(newexternal) \cup OARng(S) BY <3>5, <1>0, OARngConcat
      <4>. QED BY <4>2, <4>3
    <3>7. largestElem(N2) = v BY <3>5, <1>0, <3>3 DEF largestElem, last
    <3>8. v \in history BY <3>2, <2>7, <1>0, OAValFacts
    <3>9. C_tab' /\ C_th' /\ C_nh'
      <4>1. C_tab' BY <3>1, <3>3, <1>0, OAValFacts DEF C_tab
      <4>2. C_th' 
        <5>1. \A q \in 1..K : table[q] # empty => abs(table[q]) \in history BY DEF OAInvC, C_th
        <5>. QED BY <5>1, <3>1, <3>3, <3>8, <2>1, <1>0, <1>1 DEF C_th
      <4>3. C_nh' BY <3>1, <3>6, <3>5, <3>8, <1>0, <1>1 DEF C_nh
      <4>. QED BY <4>1, <4>2, <4>3
    <3>10. C_mg'
      <4>. SUFFICES ASSUME NEW x \in OARng(external), x <= v PROVE x \in OARng(N2)
        BY <3>1, <3>7, <2>2 DEF C_mg, OAMerge
      <4>1. x \in Int BY <1>0, OARngInt
      <4>2. x < v BY <3>4, <4>1, <3>3
      <4>3. CASE x <= largestElem(newexternal) BY <4>3, <1>3, <3>6 DEF OAMerge
      <4>4. CASE ~(x <= largestElem(newexternal)) 
        <5>1. x \in OARng(S) BY <4>4, <4>2, <3>5, <4>1, <1>4
        <5>. QED BY <5>1, <3>6
      <4>. QED BY <4>3, <4>4
    <3>11. C_t1'
      <4>1. OARng(newexternal) \subseteq OARng(N2) /\ table[q0] \in OARng(N2) 
            /\ OARng(N2) \subseteq OARng(newexternal) \cup OARng(external) \cup {table[q0]}
        BY <3>6, <3>5
      <4>2. OATabOK([table EXCEPT ![q0] = -table[q0]], history, external, N2)
        BY <4>1, <3>2, <2>1, <1>2, OATabMark
      <4>. QED BY <4>2, <3>1, <3>3, <2>2, <1>1 DEF C_t1
    <3>. QED BY <2>5, <2>6, <2>8, <2>9, <3>9, <3>10, <3>11 DEF OAInvC
  <2>11. CASE ~(v # empty /\ v > largestElem(newexternal) /\
             ((ei[self] <= K /\ ~wrapped(v,ei[self])) \/ (ei[self] > K /\ wrapped(v,ei[self]))))
    <3>1. UNCHANGED << table, newexternal >> BY <2>11, <2>3, <1>5 DEF flush
    <3>2. C_tab' /\ C_th' /\ C_nh' /\ C_mg' BY <3>1, <2>2, <1>1 DEF OAInvC, C_tab, C_th, C_nh, C_mg, OAMerge
    <3>3. C_t1' BY <3>1, <2>2, <2>4, <1>1 DEF OAInvC, C_t1
    <3>. QED BY <2>5, <2>6, <2>8, <2>9, <3>2, <3>3 DEF OAInvC
  <2>. QED BY <2>10, <2>11
<1>6. CASE ~(ei[self] <= K+L)
  <2>. DEFINE SL == subSeqLarger(external, newexternal)
  <2>1. /\ external' = newexternal \o SL
        /\ newexternal' = << >>
        /\ pc' = [pc EXCEPT ![self] = "rtrn"]
        /\ UNCHANGED << table, ei, lo >>
    BY <1>6 DEF flush
  <2>2. \A w \in Writer : pc'[w] = IF w = self THEN "rtrn" ELSE pc[w] BY <2>1, <1>0
  <2>3. SL \in Seq(Int) 
        /\ OARng(SL) = IF newexternal = << >> THEN OARng(external) ELSE {x \in OARng(external) : x > largestElem(newexternal)}
    BY <1>0, OASSLarge
  <2>4. OARng(external') = OARng(newexternal) \cup OARng(SL) BY <2>1, <2>3, <1>0, OARngConcat
  <2>5. OARng(external) \subseteq OARng(external')
    <3>. SUFFICES ASSUME NEW x \in OARng(external) PROVE x \in OARng(external') OBVIOUS
    <3>1. x \in Int BY <1>0, OARngInt
    <3>2. CASE newexternal = << >> BY <3>2, <2>3, <2>4
    <3>3. CASE newexternal # << >> /\ x > largestElem(newexternal) BY <3>3, <2>3, <2>4
    <3>4. CASE newexternal # << >> /\ ~(x > largestElem(newexternal)) 
      <4>1. x <= largestElem(newexternal) BY <3>4, <3>1, <1>4
      <4>. QED BY <4>1, <1>3, <2>4 DEF OAMerge
    <3>. QED BY <3>2, <3>3, <3>4
  <2>6. OARng(external') \subseteq OARng(newexternal) \cup OARng(external) BY <2>3, <2>4
  <2>7. OARng(<< >>) = {} BY DEF OARng
  <2>8. C_ev' /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' BY <1>1, <2>1, OAStructE DEF OAEvEnd, OAEvPcs
  <2>9. C_nx' BY <2>1 DEF C_nx
  <2>10. C_tab' /\ C_idx' /\ C_exp' /\ C_lo' /\ C_th' /\ C_loh' 
    BY <2>1, <1>1 DEF OAInvC, C_tab, C_idx, C_exp, C_lo, C_th, C_loh
  <2>11. C_eh' /\ C_nh' BY <2>1, <2>6, <2>7, <1>0, <1>1 DEF C_eh, C_nh
  <2>12. C_mg'
    <3>1. largestElem(<< >>) = 0 BY DEF largestElem
    <3>2. \A x \in OARng(external') : x \in Nat \ {0} BY <2>6, <1>0, OAValFacts
    <3>. QED BY <3>1, <3>2, <2>1 DEF C_mg, OAMerge
  <2>13. C_t1'
    <3>1. OATabOK(table, history, external', << >>)
      BY <2>5, <2>6, <2>4, <2>7, <1>2, OATabRng
    <3>. QED BY <3>1, <2>1, <1>1 DEF C_t1
  <2>14. C_e' /\ C_w'
    <3>1. C_e'
      <4>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY DEF C_e
      <4>1. CASE e = self BY <4>1, <2>2 DEF OAEvOK
      <4>2. CASE e # self BY <4>2, <2>2, <1>2, OAWaitVac
      <4>. QED BY <4>1, <4>2
    <3>2. C_w' 
      <4>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY DEF C_w
      <4>1. CASE w = self BY <4>1, <2>2, OAEvVacW DEF OAEvEnd, OAEvPcs
      <4>2. CASE w # self BY <4>2, <2>2, <1>2, OAWaitVac
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14 DEF OAInvC
<1>. QED BY <1>5, <1>6

LEMMA OAStutterA == ASSUME OAInvA, UNCHANGED vars PROVE OAInvA'
<1>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, 
         ei, ej, lo, fp, index, result, expected >> BY DEF vars
<1>. QED BY <1>1 DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx

LEMMA OAStutterB == ASSUME OAInvB, UNCHANGED vars PROVE OAInvB'
<1>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, 
         ei, ej, lo, fp, index, result, expected >> BY DEF vars
<1>. QED BY <1>1 DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas

LEMMA OAStutterC == ASSUME OAInvC, UNCHANGED vars PROVE OAInvC'
<1>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, 
         ei, ej, lo, fp, index, result, expected >> BY DEF vars
<1>2. C_tab' /\ C_idx' /\ C_exp' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' 
      /\ C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx'
  BY <1>1 DEF OAInvC, C_tab, C_idx, C_exp, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge, 
              C_evh, C_uh, C_wc, C_mx, C_nx
<1>3. C_e' BY <1>1, OAFrameE DEF OAInvC, C_e
<1>4. C_t1' BY <1>1 DEF OAInvC, C_t1
<1>5. C_w' BY <1>1, OAFrameW DEF OAInvC, C_w
<1>. QED BY <1>2, <1>3, <1>4, <1>5 DEF OAInvC

LEMMA OANextC == ASSUME OARegC, OAInvA, OAInvC, Next PROVE OAInvC'
<1>1. CASE \E self \in ProcSet : Evict(self)
  <2>1. PICK self \in Writer : Evict(self) BY <1>1 DEF ProcSet
  <2>. QED BY <2>1, OAC_strIns, OAC_nestedIns, OAC_set, OAC_flush, OAC_rtrn DEF Evict
<1>2. CASE \E self \in Writer : p(self)
  <2>1. PICK self \in Writer : p(self) BY <1>2
  <2>. QED BY <2>1, OAC_pick, OAC_put, OAC_waitEv, OAC_endWEv, OAC_chkSnc, OAC_cntns, OAC_onSnc,
              OAC_insrt, OAC_isMth, OAC_cas, OAC_tryEv, OAC_waitIns, OAC_endEv DEF p
<1>3. CASE Terminating
  BY <1>3, OAStutterC DEF Terminating
<1>. QED BY <1>1, <1>2, <1>3 DEF Next

LEMMA OANext == GivenInvariant /\ Next => GivenInvariant'
<1>. SUFFICES ASSUME GivenInvariant, Next PROVE GivenInvariant' OBVIOUS
<1>1. OAInvA' BY OANextA DEF GivenInvariant
<1>2. OARegB => OAInvB' BY OANextB DEF GivenInvariant
<1>3. OARegC => OAInvC' BY OANextC DEF GivenInvariant
<1>. QED BY <1>1, <1>2, <1>3 DEF GivenInvariant

LEMMA OAStutter == GivenInvariant /\ UNCHANGED vars => GivenInvariant'
<1>. SUFFICES ASSUME GivenInvariant, UNCHANGED vars PROVE GivenInvariant' OBVIOUS
<1>1. OAInvA' BY OAStutterA DEF GivenInvariant
<1>2. OARegB => OAInvB' BY OAStutterB DEF GivenInvariant
<1>3. OARegC => OAInvC' BY OAStutterC DEF GivenInvariant
<1>. QED BY <1>1, <1>2, <1>3 DEF GivenInvariant

LEMMA OASpecInv == Spec => []GivenInvariant
<1>1. Init => GivenInvariant BY OAInitInv
<1>2. GivenInvariant /\ [Next]_vars => GivenInvariant' BY OANext, OAStutter
<1>. QED BY <1>1, <1>2, OATP!PTL DEF Spec
\* END AGENT HELPERS

THEOREM /\ (Spec => []CompleteAsSafety)
    /\ (GivenInvariant => CompleteAsSafety)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla
<1>1. GivenInvariant => CompleteAsSafety BY OAInvCAS
<1>2. Spec => []CompleteAsSafety BY <1>1, OASpecInv, OATP!PTL
<1>3. Init => GivenInvariant BY OAInitInv
<1>4. [][GivenInvariant /\ Next => GivenInvariant']_vars
  <2>1. GivenInvariant /\ Next => GivenInvariant' BY OANext
  <2>. QED BY <2>1, OATP!PTL
<1>. QED BY <1>1, <1>2, <1>3, <1>4
\* END AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla

THEOREM /\ (Spec => []Consistent)
    /\ (GivenInvariant => Consistent)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla
<1>1. GivenInvariant => Consistent BY OAInvCons
<1>2. Spec => []Consistent BY <1>1, OASpecInv, OATP!PTL
<1>. QED BY <1>1, <1>2
\* END AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla

THEOREM /\ (Spec => []Contains)
    /\ (GivenInvariant => Contains)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla
<1>1. GivenInvariant => Contains BY OAInvContains
<1>2. Spec => []Contains BY <1>1, OASpecInv, OATP!PTL
<1>. QED BY <1>1, <1>2
\* END AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla

THEOREM /\ (Spec => []Duplicates)
    /\ (GivenInvariant => Duplicates)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla
<1>1. GivenInvariant => Duplicates BY OAInvDup
<1>2. Spec => []Duplicates BY <1>1, OASpecInv, OATP!PTL
<1>. QED BY <1>1, <1>2
\* END AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla

THEOREM /\ (Spec => []Sorted)
    /\ (GivenInvariant => Sorted)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
<1>1. GivenInvariant => Sorted BY OAInvSorted
<1>2. Spec => []Sorted BY <1>1, OASpecInv, OATP!PTL
<1>. QED BY <1>1, <1>2
\* END AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
====
