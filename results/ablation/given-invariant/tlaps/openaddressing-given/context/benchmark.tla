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
\* END AGENT HELPERS

THEOREM /\ (Spec => []CompleteAsSafety)
    /\ (GivenInvariant => CompleteAsSafety)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla
PROOF OMITTED
\* END AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla

THEOREM /\ (Spec => []Consistent)
    /\ (GivenInvariant => Consistent)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla
PROOF OMITTED
\* END AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla

THEOREM /\ (Spec => []Contains)
    /\ (GivenInvariant => Contains)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla
PROOF OMITTED
\* END AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla

THEOREM /\ (Spec => []Duplicates)
    /\ (GivenInvariant => Duplicates)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla
PROOF OMITTED
\* END AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla

THEOREM /\ (Spec => []Sorted)
    /\ (GivenInvariant => Sorted)
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
PROOF OMITTED
\* END AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
====
