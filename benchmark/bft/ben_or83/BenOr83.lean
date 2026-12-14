import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of Igor Konnov's `Ben_or83.tla` (konnov/apalache-examples
`af360379b7cbcd1e16c1a801ff8ac64eb9aca038`, `ben-or83/`), Ben-Or's
Byzantine consensus (PODC 1983) with the coin abstracted as a
nondeterministic choice: `Init`, `Next == CorrectStep \/ FaultyStep` and
`AgreementInv`. See PORTING_NOTES.md for the mapping and the checks.

* Replicas are the sort `replica`. `CORRECT` and `FAULTY` are constant
  finite sets of replicas (`TLA.FinSet`), `Cardinality` is `FinSet.card`
  and `ALL == CORRECT \union FAULTY` is `setUnion CORRECT FAULTY`.
* `N`, `T`, `F` are `nN`, `tT`, `fF` (a capitalised single letter is an
  implicitly quantified variable in Veil), integers as in the source.
* Values are only compared, so they are the sort `val`: `VALUES == {0, 1}`
  is `{val0, val1}` and `NO_DECISION == -1` is `NO_DECISION`, three distinct
  constants. `value` and `decision` hold `val`s.
* Rounds are integers (`round`). `ROUNDS` is the range of the injective
  `roundOf` on the sort `roundIdx`; the index `i` names the round
  `roundOf i`, and `msgs1`, `msgs2` (functions on `ROUNDS`) are indexed by
  it.
* `msgs1[r]` holds `M1(src, r, v)`: `msgs1 i src v` with `roundOf i = r`.
  `msgs2[r]` holds `D2(src, r, v)` (`msgs2D i src v`) and `Q2(src, r)`
  (`msgs2Q i src`). Every message in `msgs1[r]` or `msgs2[r]` has round
  field `r`, so the field is the index.
* `\E received \in SUBSET msgs1[r]` is the choice of the senders of the
  `val0` and of the `val1` messages in `received`. `Senders1(received)` is
  `ALL \cap` their union, and `Weights[v]` the cardinality of `ALL \cap`
  the senders of the `v` messages. `Step3` chooses the senders of the `D2`
  messages per value and of the `Q2` messages in `received` likewise. -/
veil module BenOr83Concrete

type replica
type replicaSet
type val
type roundIdx
instantiate rs : TLA.FinSet replica replicaSet
open TLA

-- typedefs.tla: S1, S2, S3
enum STEP = {S1, S2, S3}

-- CONSTANTS N, T, F, CORRECT, FAULTY, ROUNDS
immutable individual nN : Int
immutable individual tT : Int
immutable individual fF : Int
immutable individual CORRECT : replicaSet
immutable individual FAULTY : replicaSet
-- ROUNDS == { roundOf(i) : i \in roundIdx }
immutable function roundOf : roundIdx → Int
-- VALUES == { 0, 1 }, NO_DECISION == -1
immutable individual val0 : val
immutable individual val1 : val
immutable individual NO_DECISION : val
-- `\union` on sets of replicas: `TLA.FinSet` has no union operation.
immutable function setUnion : replicaSet → replicaSet → replicaSet

-- VARIABLES value, decision, round, step, msgs1, msgs2
function value : replica → val
function decision : replica → val
function round : replica → Int
function step : replica → STEP
relation msgs1 : roundIdx → replica → val → Bool
relation msgs2D : roundIdx → replica → val → Bool
relation msgs2Q : roundIdx → replica → Bool

#gen_state

prove_on_instantiation { replicaSet := Finset replica }

-- ASSUME N > 5 * T /\ Cardinality(CORRECT) = N - F /\ Cardinality(FAULTY) = F
assumption [NT] nN > 5 * tT
assumption [card_CORRECT] FinSet.card CORRECT = nN - fF
assumption [card_FAULTY] FinSet.card FAULTY = fF
-- ASSUME 1 \in ROUNDS
assumption [one_in_ROUNDS] ∃ i : roundIdx, roundOf i = 1
-- ASSUME NO_DECISION \notin VALUES
assumption [NO_DECISION_not_value] NO_DECISION ≠ val0 ∧ NO_DECISION ≠ val1

-- Not in the source's ASSUME: `T` is, by the source's own description,
-- "an upper bound on the number of faulty replicas". Without it
-- `AgreementInv` fails (N = 3, T = 0, F = 1; see PORTING_NOTES.md).
assumption [F_le_T] fF ≤ tT

-- The encoding: 0 and 1 are distinct values, and each round of `ROUNDS`
-- has one index.
assumption [VALUES_distinct] val0 ≠ val1
assumption [roundOf_injective] ∀ i j : roundIdx, roundOf i = roundOf j → i = j

-- TLA+ finite sets of replicas: extensionality and the members of `\cap`
-- (`TLA.LawfulFinSet`) and of `\union`, and the cardinality laws that
-- `TLA.LawfulTSet` states for TLA+'s finite sets.
assumption [set_extensional] ∀ (a b : replicaSet), (∀ x : replica, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_inter] ∀ (x : replica) (a b : replicaSet), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_union] ∀ (x : replica) (a b : replicaSet), FinSet.mem x (setUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : replicaSet, 0 ≤ FinSet.card s
assumption [set_card_zero] ∀ s : replicaSet, FinSet.card s = 0 ↔ ∀ x : replica, ¬ FinSet.mem x s
assumption [set_card_union] ∀ (a b : replicaSet),
  FinSet.card (setUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_subset] ∀ (a b : replicaSet),
  (∀ x : replica, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

-- Init
after_init {
  -- value \in [CORRECT -> VALUES]: the replicas whose value is 1.
  let ones : replicaSet :| ∀ x : replica, FinSet.mem x ones → FinSet.mem x CORRECT
  value R := if FinSet.mem R ones then val1 else val0
  -- decision = [r \in CORRECT |-> NO_DECISION]
  decision R := NO_DECISION
  -- round = [r \in CORRECT |-> 1]
  round R := 1
  -- step = [r \in CORRECT |-> S1]
  step R := S1
  -- msgs1 = [r \in ROUNDS |-> {}], msgs2 = [r \in ROUNDS |-> {}]
  msgs1 I X V := false
  msgs2D I X V := false
  msgs2Q I X := false
}

-- CorrectStep == \E id \in CORRECT : Step1(id) \/ Step2(id) \/ Step3(id)

-- Step1(id)
action Step1 (id : replica) {
  require FinSet.mem id CORRECT
  -- LET r == round[id]
  let i : roundIdx :| roundOf i = round id
  require step id = S1
  -- msgs1' = [msgs1 EXCEPT ![r] = @ \union { M1(id, r, value[id]) }]
  msgs1 i id (value id) := true
  step id := S2
}

-- Step2(id)
action Step2 (id : replica) {
  require FinSet.mem id CORRECT
  -- LET r == round[id]
  let i : roundIdx :| roundOf i = round id
  require step id = S2
  -- \E received \in SUBSET msgs1[r]: the senders of its val0 and val1
  -- messages.
  let rcv0 : replicaSet :| ∀ x : replica, FinSet.mem x rcv0 → msgs1 i x val0
  let rcv1 : replicaSet :| ∀ x : replica, FinSet.mem x rcv1 → msgs1 i x val1
  let ALL := setUnion CORRECT FAULTY
  -- Cardinality(Senders1(received)) >= N - T
  assume FinSet.card (FinSet.inter ALL (setUnion rcv0 rcv1)) ≥ nN - tT
  -- Weights[v] == Cardinality(Senders1({ m \in received: m.v = v }))
  let weight0 := FinSet.card (FinSet.inter ALL rcv0)
  let weight1 := FinSet.card (FinSet.inter ALL rcv1)
  if 2 * weight0 > nN + tT ∨ 2 * weight1 > nN + tT then
    -- \E v \in VALUES: 2 * Weights[v] > N + T /\ msgs2' = ... D2(id, r, v)
    let v : val :| (v = val0 ∨ v = val1) ∧ 2 * (if v = val0 then weight0 else weight1) > nN + tT
    msgs2D i id v := true
  else
    -- \A v \in VALUES: 2 * Weights[v] <= N + T /\ msgs2' = ... Q2(id, r)
    msgs2Q i id := true
  step id := S3
}

-- Step3(id)
action Step3 (id : replica) {
  require FinSet.mem id CORRECT
  -- LET r == round[id]
  let i : roundIdx :| roundOf i = round id
  require step id = S3
  -- r + 1 \in ROUNDS
  require ∃ j : roundIdx, roundOf j = round id + 1
  -- \E received \in SUBSET msgs2[r]: the senders of its D2 messages per
  -- value and of its Q2 messages.
  let rcvD0 : replicaSet :| ∀ x : replica, FinSet.mem x rcvD0 → msgs2D i x val0
  let rcvD1 : replicaSet :| ∀ x : replica, FinSet.mem x rcvD1 → msgs2D i x val1
  let rcvQ : replicaSet :| ∀ x : replica, FinSet.mem x rcvQ → msgs2Q i x
  let ALL := setUnion CORRECT FAULTY
  -- Cardinality(Senders2(received)) = N - T
  assume FinSet.card (FinSet.inter ALL (setUnion rcvD0 (setUnion rcvD1 rcvQ))) = nN - tT
  -- Weights[v] == Cardinality(Senders2({ m \in received: IsD2(m) /\ AsD2(m).v = v }))
  let weight0 := FinSet.card (FinSet.inter ALL rcvD0)
  let weight1 := FinSet.card (FinSet.inter ALL rcvD1)
  if weight0 ≥ tT + 1 ∨ weight1 ≥ tT + 1 then
    -- \E v \in VALUES: Weights[v] >= T + 1 /\ value' = [value EXCEPT ![id] = v]
    --   /\ IF 2 * Weights[v] > N + T THEN decision' = [decision EXCEPT ![id] = v]
    --      ELSE decision' = decision
    let v : val :| (v = val0 ∨ v = val1) ∧ (if v = val0 then weight0 else weight1) ≥ tT + 1
    value id := v
    if 2 * (if v = val0 then weight0 else weight1) > nN + tT then
      decision id := v
  else
    -- \A v \in VALUES: Weights[v] < T + 1 /\ \E next_v \in VALUES: value' = ...
    let next_v : val :| next_v = val0 ∨ next_v = val1
    value id := next_v
  -- round' = [round EXCEPT ![id] = r + 1], step' = [step EXCEPT ![id] = S1]
  round id := round id + 1
  step id := S1
}

-- FaultyStep: \E r \in ROUNDS (r = roundOf(i)), with
-- F1 \subseteq [src: FAULTY, r: {r}, v: VALUES] given by the senders of its
-- val0 and val1 records, and F2D, F2Q likewise.
action FaultyStep (i : roundIdx) {
  let f1v0 : replicaSet :| ∀ x : replica, FinSet.mem x f1v0 → FinSet.mem x FAULTY
  let f1v1 : replicaSet :| ∀ x : replica, FinSet.mem x f1v1 → FinSet.mem x FAULTY
  let f2d0 : replicaSet :| ∀ x : replica, FinSet.mem x f2d0 → FinSet.mem x FAULTY
  let f2d1 : replicaSet :| ∀ x : replica, FinSet.mem x f2d1 → FinSet.mem x FAULTY
  let f2q : replicaSet :| ∀ x : replica, FinSet.mem x f2q → FinSet.mem x FAULTY
  -- msgs1' = [msgs1 EXCEPT ![r] = @ \union F1]
  msgs1 i X val0 := if msgs1 i X val0 ∨ FinSet.mem X f1v0 then true else false
  msgs1 i X val1 := if msgs1 i X val1 ∨ FinSet.mem X f1v1 then true else false
  -- msgs2' = [msgs2 EXCEPT ![r] = @ \union { D2(mm.src, r, mm.v): mm \in F2D }
  --                                   \union { Q2(mm.src, r): mm \in F2Q }]
  msgs2D i X val0 := if msgs2D i X val0 ∨ FinSet.mem X f2d0 then true else false
  msgs2D i X val1 := if msgs2D i X val1 ∨ FinSet.mem X f2d1 then true else false
  msgs2Q i X := if msgs2Q i X ∨ FinSet.mem X f2q then true else false
}

-- AgreementInv: no two correct replicas decide on different values.
safety [AgreementInv]
  FinSet.mem I CORRECT → FinSet.mem J CORRECT →
    decision I = NO_DECISION ∨ decision J = NO_DECISION ∨ decision I = decision J

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BenOr83Concrete
