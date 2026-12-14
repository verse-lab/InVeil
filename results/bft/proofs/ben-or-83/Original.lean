import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet
import VeilChain
import ShrinkVCPremises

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

veil module BenOr83

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for BenOr83 (version 0).
-- Notation in comments: ALL = setUnion CORRECT FAULTY; a replica X is
-- correct-only (CNF X) when FinSet.mem X CORRECT ∧ ¬ FinSet.mem X FAULTY:
-- only those replicas' messages cannot be forged by FaultyStep.
-- big(A) := 2 * card(ALL ∩ A) > N + T.
-- Blocked(I, V) := some Step3 receive sets of round I (senders of D2 val0,
-- D2 val1, Q2, with card(ALL ∩ union) = N - T) give V weight ≤ T.

-- ===== Theory laws: single-state consequences of the assumptions =====
invariant [law_faulty_small] ∀ (A : replicaSet),
  (∀ Z : replica, FinSet.mem Z A → FinSet.mem Z CORRECT → FinSet.mem Z FAULTY) →
  FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) A) ≤ fF

invariant [law_union_le] ∀ (A B : replicaSet),
  FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (setUnion A B)) ≤
    FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) A) +
    FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) B)

invariant [law_inter_big] ∀ (A B : replicaSet),
  2 * FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) A) > nN + tT →
  2 * FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) B) > nN + tT →
  ∃ Z : replica, FinSet.mem Z A ∧ FinSet.mem Z B ∧ FinSet.mem Z CORRECT ∧ ¬ FinSet.mem Z FAULTY

invariant [law_big_blocked] ∀ (D R Q : replicaSet),
  2 * FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) D) > nN + tT →
  FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) R) ≥ nN - tT →
  FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) Q) ≤ tT →
  ¬ (∀ Z : replica, FinSet.mem Z D → FinSet.mem Z R → FinSet.mem Z CORRECT →
      ¬ FinSet.mem Z FAULTY → FinSet.mem Z Q)

-- ===== Basic facts =====
invariant [round_pos] (1 : Int) ≤ round X
invariant [value_binary] value X = val0 ∨ value X = val1
invariant [d2_values] msgs2D I X V → V = val0 ∨ V = val1

-- ===== What correct-only replicas sent =====
invariant [m1_past] msgs1 I X V → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  roundOf I < round X ∨ (roundOf I = round X ∧ step X ≠ S1)
invariant [m1_cur_value] msgs1 I X V → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  roundOf I = round X → V = value X
invariant [m1_unique] msgs1 I X V1 → msgs1 I X V2 → FinSet.mem X CORRECT →
  ¬ FinSet.mem X FAULTY → V1 = V2
invariant [d2_past] msgs2D I X V → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  roundOf I < round X ∨ (roundOf I = round X ∧ step X = S3)
invariant [q2_past] msgs2Q I X → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  roundOf I < round X ∨ (roundOf I = round X ∧ step X = S3)
invariant [d2_unique] msgs2D I X V1 → msgs2D I X V2 → FinSet.mem X CORRECT →
  ¬ FinSet.mem X FAULTY → V1 = V2
invariant [d2_q2_excl] FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  ¬ (msgs2D I X V ∧ msgs2Q I X)

-- ===== Quorum justifications =====
-- A correct-only D2 of round I is backed by a big set of M1 senders of its value.
invariant [d2_quorum] msgs2D I X V → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  ∃ A : replicaSet, (∀ Y : replica, FinSet.mem Y A → msgs1 I Y V) ∧
    2 * FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) A) > nN + tT
-- Correct-only D2s of one round carry one value.
invariant [d2_agree] msgs2D I X V1 → msgs2D I Y V2 →
  FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  FinSet.mem Y CORRECT → ¬ FinSet.mem Y FAULTY → V1 = V2
-- A decision is backed by a big set of D2 senders of an earlier round.
invariant [decision_quorum] FinSet.mem X CORRECT → decision X = V → V ≠ NO_DECISION →
  ∃ I : roundIdx, 1 ≤ roundOf I ∧ roundOf I < round X ∧
    ∃ A : replicaSet, (∀ Y : replica, FinSet.mem Y A → msgs2D I Y V) ∧
      2 * FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) A) > nN + tT

-- ===== Value locking: unless V is blocked in round I, it is the only value later =====
invariant [lock_value] FinSet.mem X CORRECT → 1 ≤ roundOf I → roundOf I < round X →
  (V = val0 ∨ V = val1) →
  ¬ (∃ R0 R1 RQ : replicaSet,
      (∀ Y : replica, FinSet.mem Y R0 → msgs2D I Y val0) ∧
      (∀ Y : replica, FinSet.mem Y R1 → msgs2D I Y val1) ∧
      (∀ Y : replica, FinSet.mem Y RQ → msgs2Q I Y) ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (setUnion R0 (setUnion R1 RQ))) = nN - tT ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (if V = val0 then R0 else R1)) ≤ tT) →
  value X = V

invariant [lock_m1] msgs1 J X V1 → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  1 ≤ roundOf I → roundOf I < roundOf J → (V = val0 ∨ V = val1) →
  ¬ (∃ R0 R1 RQ : replicaSet,
      (∀ Y : replica, FinSet.mem Y R0 → msgs2D I Y val0) ∧
      (∀ Y : replica, FinSet.mem Y R1 → msgs2D I Y val1) ∧
      (∀ Y : replica, FinSet.mem Y RQ → msgs2Q I Y) ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (setUnion R0 (setUnion R1 RQ))) = nN - tT ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (if V = val0 then R0 else R1)) ≤ tT) →
  V1 = V

invariant [lock_d2] msgs2D J X V1 → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  1 ≤ roundOf I → roundOf I < roundOf J → (V = val0 ∨ V = val1) →
  ¬ (∃ R0 R1 RQ : replicaSet,
      (∀ Y : replica, FinSet.mem Y R0 → msgs2D I Y val0) ∧
      (∀ Y : replica, FinSet.mem Y R1 → msgs2D I Y val1) ∧
      (∀ Y : replica, FinSet.mem Y RQ → msgs2Q I Y) ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (setUnion R0 (setUnion R1 RQ))) = nN - tT ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (if V = val0 then R0 else R1)) ≤ tT) →
  V1 = V

invariant [lock_q2] msgs2Q J X → FinSet.mem X CORRECT → ¬ FinSet.mem X FAULTY →
  1 ≤ roundOf I → roundOf I < roundOf J → (V = val0 ∨ V = val1) →
  (∃ R0 R1 RQ : replicaSet,
      (∀ Y : replica, FinSet.mem Y R0 → msgs2D I Y val0) ∧
      (∀ Y : replica, FinSet.mem Y R1 → msgs2D I Y val1) ∧
      (∀ Y : replica, FinSet.mem Y RQ → msgs2Q I Y) ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (setUnion R0 (setUnion R1 RQ))) = nN - tT ∧
      FinSet.card (FinSet.inter (setUnion CORRECT FAULTY) (if V = val0 then R0 else R1)) ≤ tT)

-- ===== Single-state derivations =====
derive [law_faulty_small] from []
derive [law_union_le] from []
derive [law_inter_big] from []
derive [law_big_blocked] from []
derive [AgreementInv] from [decision_quorum, d2_unique, d2_q2_excl, lock_d2, d2_values, law_inter_big, law_big_blocked]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem law_union_le_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub th) →
        (@law_union_le ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨-, -, -, -, -, -, -, -, -, hmem, -, hcard, hmono⟩ := has
  have h1 := hcard (th.setUnion th.CORRECT th.FAULTY ∩ A) (th.setUnion th.CORRECT th.FAULTY ∩ B)
  have h2 := hmono (th.setUnion th.CORRECT th.FAULTY ∩ th.setUnion A B) (th.setUnion (th.setUnion th.CORRECT th.FAULTY ∩ A) (th.setUnion th.CORRECT th.FAULTY ∩ B)) (by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [hmem, Finset.mem_inter, Finset.mem_inter]
    have := (hmem A B x).1 hx.2
    tauto)
  have h3 : (0:ℤ) ≤ ((th.setUnion th.CORRECT th.FAULTY ∩ A) ∩ (th.setUnion th.CORRECT th.FAULTY ∩ B)).card := Int.natCast_nonneg _
  omega

@[veil]
theorem law_inter_big_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub th) →
        (@law_inter_big ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨h5, hC, hF, -, -, hFT, -, -, -, hmem, -, hcard, hmono⟩ := has
  have hUm := hmem th.CORRECT th.FAULTY
  have hUc := hcard th.CORRECT th.FAULTY
  generalize th.setUnion th.CORRECT th.FAULTY = U at *
  intro h1 h2
  have e1 := hcard (U ∩ A) (U ∩ B)
  have e2 := hmono (th.setUnion (U ∩ A) (U ∩ B)) U (by
    intro x hx
    rw [hmem, Finset.mem_inter, Finset.mem_inter] at hx
    tauto)
  have e3 : (0:ℤ) ≤ (th.CORRECT ∩ th.FAULTY).card := Int.natCast_nonneg _
  have h4 : th.fF < ((U ∩ A) ∩ (U ∩ B)).card := by omega
  by_contra hne
  push_neg at hne
  have e4 := hmono ((U ∩ A) ∩ (U ∩ B)) th.FAULTY (by
    intro x hx
    simp only [Finset.mem_inter] at hx
    by_contra hxF
    have := hUm x
    have := hne x hx.1.2 hx.2.2
    tauto)
  omega

@[veil]
theorem law_big_blocked_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub th) →
        (@law_big_blocked ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨h5, hC, hF, -, -, hFT, -, -, -, hmem, -, hcard, hmono⟩ := has
  have hUm := hmem th.CORRECT th.FAULTY
  have hUc := hcard th.CORRECT th.FAULTY
  generalize th.setUnion th.CORRECT th.FAULTY = U at *
  intro h1 h2 h3
  have e1 := hcard (U ∩ D) (U ∩ R)
  have e2 := hmono (th.setUnion (U ∩ D) (U ∩ R)) U (by
    intro x hx
    rw [hmem, Finset.mem_inter, Finset.mem_inter] at hx
    tauto)
  have e3 : (0:ℤ) ≤ (th.CORRECT ∩ th.FAULTY).card := Int.natCast_nonneg _
  have e5 := hcard th.FAULTY (U ∩ Q)
  have e6 : (0:ℤ) ≤ (th.FAULTY ∩ (U ∩ Q)).card := Int.natCast_nonneg _
  by_contra hne
  push_neg at hne
  have e4 := hmono ((U ∩ D) ∩ (U ∩ R)) (th.setUnion th.FAULTY (U ∩ Q)) (by
    intro x hx
    simp only [Finset.mem_inter] at hx
    rw [hmem, Finset.mem_inter]
    have := hUm x
    by_cases hxF : x ∈ th.FAULTY
    · tauto
    · by_cases hxQ : x ∈ Q
      · tauto
      · exfalso
        have := hne x hx.1.2 hx.2.2
        tauto)
  omega

@[veil]
theorem AgreementInv_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub th) →
        (@decision_quorum ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
            (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
            (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
            roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
            STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@d2_unique ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
              (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
              (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
              roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
              STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@d2_q2_excl ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited
                roundIdx roundIdx_dec_eq roundIdx_inhabited
                (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq STEP_inhabited
                STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@lock_d2 ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                  (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                  (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited
                  roundIdx roundIdx_dec_eq roundIdx_inhabited
                  (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq STEP_inhabited
                  STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@d2_values ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                    (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                    (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited
                    roundIdx roundIdx_dec_eq roundIdx_inhabited
                    (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq STEP_inhabited
                    STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@law_inter_big ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                      (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                      (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited
                      roundIdx roundIdx_dec_eq roundIdx_inhabited
                      (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq STEP_inhabited
                      STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@law_big_blocked ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                        (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                        (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq
                        val_inhabited roundIdx roundIdx_dec_eq roundIdx_inhabited
                        (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq
                        STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@AgreementInv ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
                        (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
                        (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq
                        val_inhabited roundIdx roundIdx_dec_eq roundIdx_inhabited
                        (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP STEP_dec_eq
                        STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hI hJ
  obtain ⟨-, -, -, -, -, -, hne, hrinj, -, hunion, -, hcardu, -⟩ := has
  have key : ∀ (I1 I2 : roundIdx) (A1 : Finset replica) (v w : val) (X : replica),
      1 ≤ th.roundOf I1 → th.roundOf I1 < th.roundOf I2 →
      (∀ Y ∈ A1, st.msgs2D I1 Y v = true) →
      th.nN + th.tT < 2 * ((th.setUnion th.CORRECT th.FAULTY ∩ A1).card : ℤ) →
      st.msgs2D I2 X w = true → X ∈ th.CORRECT → X ∉ th.FAULTY → v = w := by
    intro I1 I2 A1 v w X h1 hlt hA1 hbig hm hXc hXf
    obtain ⟨Z, hZA, -, hZc, hZf⟩ := h_law_inter_big A1 A1 hbig hbig
    have hv : v = th.val0 ∨ v = th.val1 := h_d2_values _ _ _ (hA1 Z hZA)
    symm
    apply h_lock_d2 I2 X w I1 v hm hXc hXf h1 hlt hv
    intro R0 R1 RQ h0 h1' hq hcard
    by_contra hcon
    push Not at hcon
    obtain ⟨Z, hZA, hZR, hZc, hZf, hZQ⟩ := h_law_big_blocked A1 (th.setUnion R0 (th.setUnion R1 RQ)) _ hbig (by omega) hcon
    have hZm := hA1 Z hZA
    rw [hunion] at hZR
    rcases hZR with hZR | hZR
    · have : v = th.val0 := h_d2_unique I1 Z v th.val0 hZm (h0 Z hZR) hZc hZf
      rw [if_pos this] at hZQ; exact hZQ hZR
    · rw [hunion] at hZR
      rcases hZR with hZR | hZR
      · have h1v : v = th.val1 := h_d2_unique I1 Z v th.val1 hZm (h1' Z hZR) hZc hZf
        have hn : ¬ v = th.val0 := fun hh => hne (hh.symm.trans h1v)
        rw [if_neg hn] at hZQ; exact hZQ hZR
      · have e1 := h_d2_q2_excl Z I1 v hZc hZf hZm
        have e2 := hq Z hZR
        rw [e2] at e1
        exact absurd e1 (by simp)
  by_cases d1 : st.decision I = th.NO_DECISION
  · exact Or.inl d1
  by_cases d2 : st.decision J = th.NO_DECISION
  · exact Or.inr (Or.inl d2)
  right; right
  obtain ⟨I1, hr1, hr1', A1, hA1, hb1⟩ := h_decision_quorum I hI d1
  obtain ⟨I2, hr2, hr2', A2, hA2, hb2⟩ := h_decision_quorum J hJ d2
  obtain ⟨Z1, hZ1, -, hZ1c, hZ1f⟩ := h_law_inter_big A1 A1 hb1 hb1
  obtain ⟨Z2, hZ2, -, hZ2c, hZ2f⟩ := h_law_inter_big A2 A2 hb2 hb2
  rcases lt_trichotomy (th.roundOf I1) (th.roundOf I2) with hlt | heq | hgt
  · exact key I1 I2 A1 _ _ Z2 hr1 hlt hA1 hb1 (hA2 Z2 hZ2) hZ2c hZ2f
  · have hI12 : I1 = I2 := hrinj _ _ heq
    subst hI12
    obtain ⟨Z, hZ1', hZ2', hZc, hZf⟩ := h_law_inter_big A1 A2 hb1 hb2
    exact h_d2_unique I1 Z _ _ (hA1 Z hZ1') (hA2 Z hZ2') hZc hZf
  · exact (key I2 I1 A2 _ _ Z1 hr2 hgt hA2 hb2 (hA1 Z1 hZ1) hZ1c hZ1f).symm

@[veil]
theorem Step3_lock_value (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ]
    [Step3_dec_0 :
      veil_delta% @BenOr83.Step3._veil_dec_type_0 replica (Finset replica) val roundIdx STEP χ χ_rep]
    [Step3_dec_1 :
      veil_delta%
        @BenOr83.Step3._veil_dec_type_1 replica (Finset replica) val roundIdx STEP χ
          (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) χ_rep]
    [Step3_dec_2 :
      veil_delta%
        @BenOr83.Step3._veil_dec_type_2 replica (Finset replica) val roundIdx STEP χ
          (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) χ_rep]
    [Step3_dec_3 :
      veil_delta%
        @BenOr83.Step3._veil_dec_type_3 roundIdx χ (Finset replica) replica
          (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) val STEP χ_rep] :
    ∀ (id : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Step3.ext ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Step3_dec_0 Step3_dec_1 Step3_dec_2
          Step3_dec_3 id)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@lock_value ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
          (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
          (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
          roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
          STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [lock_value, lock_d2, lock_q2, d2_agree, law_faulty_small, law_union_le, round_pos]
  classical
  intro hid i hi hs j hj rD0 rD1 rQ hcard
  obtain ⟨hNT, hcC, hcF, -, -, hFT, hvd, hinj, -, -, -, -, -⟩ := has
  have hvd' : ¬ th.val1 = th.val0 := fun h => hvd h.symm
  have hFnn : 0 ≤ th.fF := by rw [← hcF]; exact Int.natCast_nonneg _
  have hcnf : ∀ A : Finset replica, th.tT + 1 ≤ ↑(th.setUnion th.CORRECT th.FAULTY ∩ A).card →
      ∃ Z, Z ∈ A ∧ Z ∈ th.CORRECT ∧ Z ∉ th.FAULTY := by
    intro A hA
    by_contra hne
    push_neg at hne
    have := h_law_faulty_small A hne
    omega
  have hagree : th.tT + 1 ≤ ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD0).card →
      th.tT + 1 ≤ ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD1).card → False := by
    intro a b
    obtain ⟨Z0, m0, c0, f0⟩ := hcnf _ a
    obtain ⟨Z1, m1, c1, f1⟩ := hcnf _ b
    exact hvd (h_d2_agree i Z0 th.val0 Z1 th.val1 (rD0 Z0 m0) (rD1 Z1 m1) c0 f0 c1 f1)
  have key : ∀ (I : roundIdx) (V : val), 1 ≤ th.roundOf I → th.roundOf I < st.round id + 1 →
      (V = th.val0 ∨ V = th.val1) →
      (∀ (x x_1 x_2 : Finset replica), (∀ Y ∈ x, st.msgs2D I Y th.val0 = true) → (∀ Y ∈ x_1, st.msgs2D I Y th.val1 = true) → (∀ Y ∈ x_2, st.msgs2Q I Y = true) → ↑(th.setUnion th.CORRECT th.FAULTY ∩ th.setUnion x (th.setUnion x_1 x_2)).card = th.nN - th.tT → th.tT < ↑(th.setUnion th.CORRECT th.FAULTY ∩ if V = th.val0 then x else x_1).card) →
      th.tT + 1 ≤ ↑(th.setUnion th.CORRECT th.FAULTY ∩ if V = th.val0 then rcvD0 else rcvD1).card := by
    intro I V h1 h2 hV hB
    rcases lt_or_eq_of_le (show th.roundOf I ≤ st.round id by omega) with hlt | heq
    · have hq : ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvQ).card ≤ th.fF := by
        apply h_law_faulty_small
        intro Z hZ hZC
        by_contra hZF
        obtain ⟨R0, hR0, R1, hR1, RQ, hRQ, hc, hle⟩ := h_lock_q2 i Z I V (rQ Z hZ) hZC hZF h1 (by omega) hV
        have := hB R0 R1 RQ hR0 hR1 hRQ hc
        omega
      have u1 := h_law_union_le rcvD0 (th.setUnion rcvD1 rcvQ)
      have u2 := h_law_union_le rcvD1 rcvQ
      rcases hV with rfl | rfl
      · have h1' : ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD1).card ≤ th.fF := by
          apply h_law_faulty_small
          intro Z hZ hZC
          by_contra hZF
          exact hvd' (h_lock_d2 i Z th.val1 I th.val0 (rD1 Z hZ) hZC hZF h1 (by omega) (Or.inl rfl) hB)
        rw [if_pos rfl]
        omega
      · have h1' : ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD0).card ≤ th.fF := by
          apply h_law_faulty_small
          intro Z hZ hZC
          by_contra hZF
          exact hvd (h_lock_d2 i Z th.val0 I th.val1 (rD0 Z hZ) hZC hZF h1 (by omega) (Or.inr rfl) hB)
        rw [if_neg hvd']
        omega
    · have := hinj _ _ (heq.trans hi.symm)
      subst this
      have := hB rcvD0 rcvD1 rcvQ rD0 rD1 rQ hcard
      omega
  have hmain : ∀ w : val, (w = th.val0 ∨ w = th.val1) →
      (th.tT + 1 ≤ ↑(th.setUnion th.CORRECT th.FAULTY ∩ if w = th.val0 then rcvD0 else rcvD1).card ∨
        (↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD0).card ≤ th.tT ∧ ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD1).card ≤ th.tT)) →
      ∀ (X : replica) (I : roundIdx) (V : val),
          X ∈ th.CORRECT →
            1 ≤ th.roundOf I →
              (th.roundOf I < if id = X then st.round id + 1 else st.round X) →
                V = th.val0 ∨ V = th.val1 →
                  (∀ (x x_1 x_2 : Finset replica),
                      (∀ Y ∈ x, st.msgs2D I Y th.val0 = true) →
                        (∀ Y ∈ x_1, st.msgs2D I Y th.val1 = true) →
                          (∀ Y ∈ x_2, st.msgs2Q I Y = true) →
                            ↑(th.setUnion th.CORRECT th.FAULTY ∩ th.setUnion x (th.setUnion x_1 x_2)).card =
                                th.nN - th.tT →
                              th.tT < ↑(th.setUnion th.CORRECT th.FAULTY ∩ if V = th.val0 then x else x_1).card) →
                    (if id = X then w else st.value X) = V := by
    intro w hw hpick X I V hX h1 h2 hV hB
    by_cases hXi : id = X
    · rw [if_pos hXi] at h2 ⊢
      have WV := key I V h1 h2 hV hB
      rcases hw with rfl | rfl <;> rcases hV with rfl | rfl
      · rfl
      · simp only [hvd, hvd', if_true, if_false, ite_true, ite_false, eq_self_iff_true] at WV hpick
        rcases hpick with h | h
        · exact (hagree h WV).elim
        · omega
      · simp only [hvd, hvd', if_true, if_false, ite_true, ite_false, eq_self_iff_true] at WV hpick
        rcases hpick with h | h
        · exact (hagree WV h).elim
        · omega
      · rfl
    · rw [if_neg hXi] at h2 ⊢
      exact h_lock_value X I V hX h1 h2 hV hB
  split
  · rename_i hor
    constructor
    · intro hw0
      exact hmain th.val0 (Or.inl rfl) (Or.inl (by rw [if_pos rfl]; exact hw0))
    · intro hw1
      exact hmain th.val1 (Or.inr rfl) (Or.inl (by rw [if_neg hvd']; exact hw1))
  · rename_i hn
    have hn' : ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD0).card ≤ th.tT ∧ ↑(th.setUnion th.CORRECT th.FAULTY ∩ rcvD1).card ≤ th.tT := by
      constructor <;> by_contra hh <;> exact hn (by omega)
    exact ⟨hmain th.val0 (Or.inl rfl) (Or.inr hn'), hmain th.val1 (Or.inr rfl) (Or.inr hn')⟩

@[veil]
theorem initializer_lock_value (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (val : Type) [val_dec_eq : DecidableEq.{1} val]
    [val_inhabited : Inhabited.{1} val] (roundIdx : Type) [roundIdx_dec_eq : DecidableEq.{1} roundIdx]
    [roundIdx_inhabited : Inhabited.{1} roundIdx] (STEP : Type) [STEP_dec_eq : DecidableEq.{1} STEP]
    [STEP_inhabited : Inhabited.{1} STEP] [STEP_Enum : @STEP_EnumClass STEP] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica (Finset replica) val roundIdx STEP __veil_f)
          (State.Label.toCodomain replica (Finset replica) val roundIdx STEP __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica (Finset replica) val roundIdx STEP) ρ]
    [initializer_dec_0 :
      veil_delta%
        @BenOr83.initializer._veil_dec_type_0 replica (Finset replica) val roundIdx STEP
          (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq)] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
        (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
        (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
        roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
        STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub initializer_dec_0)
      (@Assumptions ρ replica replica_dec_eq replica_inhabited (Finset replica)
        (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
        (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
        roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
        STEP_dec_eq STEP_inhabited STEP_Enum ρ_sub)
      (fun _ _ => True)
      (@lock_value ρ σ replica replica_dec_eq replica_inhabited (Finset replica)
        (@_root_.BenOr83.proof_inst.replicaSet_dec_eq replica replica_dec_eq)
        (@_root_.BenOr83.proof_inst.replicaSet_inhabited replica) val val_dec_eq val_inhabited roundIdx
        roundIdx_dec_eq roundIdx_inhabited (@_root_.BenOr83.proof_inst.rs replica replica_dec_eq) STEP
        STEP_dec_eq STEP_inhabited STEP_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro _ X I V _ h1 h2
  omega
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/ben-or-83/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BenOr83
