---- MODULE CigaretteSmokers_proof ----
EXTENDS CigaretteSmokers_proofDefs

\* BEGIN AGENT HELPERS
SmkTypeOK == /\ smokers \in [Ingredients -> [smoking : BOOLEAN]]
             /\ dealer \in Offers \cup {{}}

SmkUnique == \A r1, r2 \in Ingredients :
                smokers[r1].smoking /\ smokers[r2].smoking => r1 = r2

SmkInv == SmkTypeOK /\ SmkUnique

LEMMA SmkOfferMissesOne ==
  ASSUME NEW d \in Offers
  PROVE  \E x \in Ingredients : x \notin d
<1>1. d \subseteq Ingredients
  BY OffersAssumption
<1>2. Cardinality(d) = Cardinality(Ingredients) - 1
  BY OffersAssumption
<1>3. Cardinality(Ingredients) \in Nat
  BY IngredientsFinite, FS_CardinalityType
<1>4. d # Ingredients
  BY <1>2, <1>3
<1>. QED
  BY <1>1, <1>4

LEMMA SmkInitLemma == Init => SmkInv
  BY OffersAssumption DEF Init, SmkInv, SmkTypeOK, SmkUnique

LEMMA SmkNextLemma == SmkInv /\ [Next]_vars => SmkInv'
<1> SUFFICES ASSUME SmkInv, [Next]_vars PROVE SmkInv'
  OBVIOUS
<1>1. CASE startSmoking
  <2>1. dealer \in Offers
    BY <1>1 DEF SmkInv, SmkTypeOK, startSmoking
  <2>2. PICK x \in Ingredients : x \notin dealer
    BY <2>1, SmkOfferMissesOne
  <2>3. SmkTypeOK'
    BY <1>1 DEF startSmoking, SmkTypeOK
  <2>4. SmkUnique'
    BY <1>1, <2>2 DEF startSmoking, SmkUnique
  <2>. QED
    BY <2>3, <2>4 DEF SmkInv
<1>2. CASE stopSmoking
  <2>1. PICK r : smokers' = [smokers EXCEPT ![r].smoking = FALSE]
    BY <1>2 DEF stopSmoking
  <2>2. dealer' \in Offers
    BY <1>2 DEF stopSmoking
  <2>3. smokers' \in [Ingredients -> [smoking : BOOLEAN]]
    BY <2>1 DEF SmkInv, SmkTypeOK
  <2>4. \A x \in Ingredients : smokers'[x].smoking => smokers[x].smoking
    BY <2>1 DEF SmkInv, SmkTypeOK
  <2>. QED
    BY <2>2, <2>3, <2>4 DEF SmkInv, SmkTypeOK, SmkUnique
<1>3. CASE UNCHANGED vars
  BY <1>3 DEF vars, SmkInv, SmkTypeOK, SmkUnique
<1>. QED
  BY <1>1, <1>2, <1>3 DEF Next

LEMMA SmkSafeLemma == SmkInv => AtMostOne
<1> SUFFICES ASSUME SmkInv PROVE AtMostOne
  OBVIOUS
<1> DEFINE SmkSmoking == {r \in Ingredients : smokers[r].smoking}
<1>1. CASE SmkSmoking = {}
  BY <1>1, FS_EmptySet DEF AtMostOne
<1>2. CASE SmkSmoking # {}
  <2>1. PICK x \in SmkSmoking : TRUE
    BY <1>2
  <2>2. SmkSmoking = {x}
    BY <2>1 DEF SmkInv, SmkUnique
  <2>. QED
    BY <2>2, FS_Singleton DEF AtMostOne
<1>. QED
  BY <1>1, <1>2
\* END AGENT HELPERS

THEOREM AtMostOneCorrect == Spec => []AtMostOne
\* BEGIN AGENT PROOF tlaplus_examples_CigaretteSmokers/CigaretteSmokers_proof_AtMostOneCorrect.tla
<1>1. Init => SmkInv
  BY SmkInitLemma
<1>2. SmkInv /\ [Next]_vars => SmkInv'
  BY SmkNextLemma
<1>3. SmkInv => AtMostOne
  BY SmkSafeLemma
<1>. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_CigaretteSmokers/CigaretteSmokers_proof_AtMostOneCorrect.tla
====
