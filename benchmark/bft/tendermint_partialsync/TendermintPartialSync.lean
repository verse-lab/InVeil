import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `TendermintPartialSync.tla` (Hernán Vanzetto, circlefin/formal-tendermint
`0d8a39ee3683c6d0472a4030f6fc337648f0dce1`, `tendermint/tla/`): one height of Tendermint consensus
with a global clock, timers, partial synchrony (DLS) and per-validator received sets; honest
validators run Algorithm 1 with its timeouts, faulty validators activate any message with their own
sender at its first correct receipt. The properties are the safety properties `Agreement` and
`Validity`; `Termination` (liveness) is not part of this package. The source is in `reference/`;
the mapping and the encoding decisions are in PORTING_NOTES.md.

* Validators are the sort `node`, which is the set `Validators` (`[Validators_all]`). Sets of
  validators are the sort `nodeSet` (`TLA.FinSet`), and `Cardinality` is `FinSet.card`. `Faulty` is
  a constant `nodeSet`; `Honest == Validators \ Faulty` is its complement.
* `ByzQuorum == { Q \in SUBSET Validators : Cardinality(Q) >= 2 * f + 1 }`: an element of
  `ByzQuorum` is a `nodeSet` with that cardinality; `WeakQuorum` likewise with `f + 1`.
* Values are the sort `value`, `ValuesOrNil == Values \cup {nil}`: `nilValue` is `nil` and every
  other element is in `Values`.
* Rounds are integers. `Rounds == Nat` is bounded by the constant `MaxRound`, as the TLC harness's
  `Rounds <- 0..MaxRound` does: `Rounds \cup {-1} = -1..MaxRound` is the range of the injective
  `roundOf` on the sort `rnd`, and a message's round fields are `rnd` indices. An honest validator's
  round stays within `0..MaxRound`: `OnTimeoutPrecommit` requires `round[p] + 1 <= MaxRound`, which
  is the TLC harness's state constraint.
* The clock `now`, the timer deadlines and the send times are integers (`OFF = -1`).
* `sentTime` is three functions keyed by the messages' fields (`OFF` off `Message`: a proposal of
  `nil` or a message at round `-1` is never sent). `sent` is their support. `rcvd[p]` is three
  relations keyed by `p` and the fields.
* `LockState` records are their two fields: `locked[p]` is `lockedValue p` and `lockedRound p`,
  `valid[p]` is `validValue p` and `validRound p`. -/
veil module TendermintPartialSyncConcrete

type node
type nodeSet
type value
type rnd
instantiate ns : TLA.FinSet node nodeSet
open TLA

-- Step == {"propose", "prevote", "precommit", "decided"}
enum stepKind = { PROPOSE, PREVOTE, PRECOMMIT, DECIDED }
-- TimerType == {"propose", "prevote", "precommit"}
enum timerKind = { tmPropose, tmPrevote, tmPrecommit }
-- The type field of a message, for FaultyStep's choice of `m \in Message`.
enum msgType = { tProposal, tPrevote, tPrecommit }

-- CONSTANTS Validators, Values, Valid(_), Proposer, Faulty, f, Delta, GST, T0Propose, T0Prevote,
-- T0Precommit, TDelta
immutable individual Validators : nodeSet
immutable relation Valid : value → Bool
-- Proposer \in [Nat -> Validators], read at rounds in Rounds.
immutable function Proposer : Int → node
immutable individual Faulty : nodeSet
immutable individual f : Int
immutable individual Delta : Int
immutable individual GST : Int
immutable individual T0Propose : Int
immutable individual T0Prevote : Int
immutable individual T0Precommit : Int
immutable individual TDelta : Int
-- nil == CHOOSE v: v \notin Values
immutable individual nilValue : value
-- The bound on Rounds (the TLC harness's `Rounds <- 0..MaxRound`); Rounds \cup {-1} through the
-- index sort `rnd`.
immutable individual MaxRound : Int
immutable function roundOf : rnd → Int

-- VARIABLES round, step, locked, valid, decision: functions on Honest; the Veil functions are
-- total and keep their initial values at faulty validators.
function round : node → Int
function step : node → stepKind
function lockedValue : node → value
function lockedRound : node → Int
function validValue : node → value
function validRound : node → Int
function decision : node → value
-- VARIABLE sentTime \in [Message -> Nat \cup {OFF}]:
-- sentTime[Proposal(q, r, v, vr)] is `propTime q i v j` with roundOf i = r, roundOf j = vr;
-- sentTime[Prevote(q, r, v)] is `pvTime q i v` and sentTime[Precommit(q, r, v)] is `pcTime q i v`.
function propTime : node → rnd → value → rnd → Int
function pvTime : node → rnd → value → Int
function pcTime : node → rnd → value → Int
-- VARIABLE rcvd \in [Honest -> SUBSET Message]: Proposal(q, r, v, vr) \in rcvd[p] is
-- `rcvdProp p q i v j`, and likewise for prevotes and precommits.
relation rcvdProp : node → node → rnd → value → rnd → Bool
relation rcvdPv : node → node → rnd → value → Bool
relation rcvdPc : node → node → rnd → value → Bool
-- VARIABLES timer \in [Honest -> [TimerType -> Int]], now \in Nat
function timer : node → timerKind → Int
individual now : Int
-- VARIABLES enteredAt \in [Honest -> [Rounds -> Nat \cup {OFF}]], decidedRound
function enteredAt : node → rnd → Int
function decidedRound : node → Int

#gen_state

prove_on_instantiation { nodeSet := Finset node }

-- ASSUME ValidIsBoolean == \A v \in Values : Valid(v) \in BOOLEAN: `Valid` is a relation.
-- ASSUME ValidNonEmpty == \E v \in Values : Valid(v)
assumption [ValidNonEmpty] ∃ v : value, v ≠ nilValue ∧ Valid v
-- ASSUME FaultyType == Faulty \subseteq Validators: a sort fact.
-- ASSUME ProposerType == Proposer \in [Nat -> Validators]: a sort fact.
-- ASSUME FaultBoundType == f \in Nat
assumption [FaultBoundType] 0 ≤ f
-- ASSUME ValidatorsFinite == IsFiniteSet(Validators): `Validators` is a `nodeSet`.
-- ASSUME ValidatorsCardinality == Cardinality(Validators) = 3 * f + 1
assumption [ValidatorsCardinality] FinSet.card Validators = 3 * f + 1
-- ASSUME FaultyCardinality == Cardinality(Faulty) <= f
assumption [FaultyCardinality] FinSet.card Faulty ≤ f
-- ASSUME ByzQuorumIntersection == \A Q1, Q2 \in ByzQuorum : Q1 \cap Q2 \cap Honest # {}
assumption [ByzQuorumIntersection] ∀ (Q1 Q2 : nodeSet),
  FinSet.card Q1 ≥ 2 * f + 1 → FinSet.card Q2 ≥ 2 * f + 1 →
    ∃ n : node, FinSet.mem n Q1 ∧ FinSet.mem n Q2 ∧ ¬ FinSet.mem n Faulty
-- ASSUME WeakQuorumHasHonest == \A W \in WeakQuorum : W \cap Honest # {}
assumption [WeakQuorumHasHonest] ∀ W : nodeSet,
  FinSet.card W ≥ f + 1 → ∃ n : node, FinSet.mem n W ∧ ¬ FinSet.mem n Faulty
-- ASSUME QuorumAvailable == \E Q \in ByzQuorum : Q \subseteq Honest
assumption [QuorumAvailable] ∃ Q : nodeSet,
  FinSet.card Q ≥ 2 * f + 1 ∧ ∀ n : node, FinSet.mem n Q → ¬ FinSet.mem n Faulty
-- ASSUME DeltaType == Delta \in Nat /\ Delta > 0, GSTType == GST \in Nat,
-- T0XType == T0X \in Nat /\ T0X > 0, TDeltaType == TDelta \in Nat /\ TDelta > 0
assumption [DeltaType] Delta > 0
assumption [GSTType] 0 ≤ GST
assumption [T0ProposeType] T0Propose > 0
assumption [T0PrevoteType] T0Prevote > 0
assumption [T0PrecommitType] T0Precommit > 0
assumption [TDeltaType] TDelta > 0

-- The encoding: the sort `node` is Validators; MaxRound is a round, and `rnd` indexes
-- Rounds \cup {-1} = -1..MaxRound one to one.
assumption [Validators_all] ∀ n : node, FinSet.mem n Validators
assumption [MaxRound_nonneg] 0 ≤ MaxRound
assumption [roundOf_range] ∀ i : rnd, -1 ≤ roundOf i ∧ roundOf i ≤ MaxRound
assumption [roundOf_onto] ∀ r : Int, -1 ≤ r → r ≤ MaxRound → ∃ i : rnd, roundOf i = r
assumption [roundOf_injective] ∀ i j : rnd, roundOf i = roundOf j → i = j
-- The finite-set laws of `TLA.FinSet` (`TLA.LawfulFinSet`) and the cardinality laws that
-- `TLA.LawfulTSet` states for TLA+'s finite sets.
assumption [set_extensional] ∀ (a b : nodeSet), (∀ x : node, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_card_nonneg] ∀ s : nodeSet, 0 ≤ FinSet.card s
assumption [set_card_zero] ∀ s : nodeSet, FinSet.card s = 0 ↔ ∀ x : node, ¬ FinSet.mem x s
assumption [set_card_subset] ∀ (a b : nodeSet),
  (∀ x : node, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

-- Init ==
--   /\ round    = [v \in Honest |-> 0]
--   /\ step     = [v \in Honest |-> "propose"]
--   /\ locked   = [v \in Honest |-> [value |-> nil, round |-> -1]]
--   /\ valid    = [v \in Honest |-> [value |-> nil, round |-> -1]]
--   /\ decision = [v \in Honest |-> nil]
--   /\ sentTime = [m \in Message |-> OFF]
--   /\ rcvd     = [v \in Honest |-> {}]
--   /\ timer    = [v \in Honest |->
--                   [k \in TimerType |-> IF k = "propose" THEN TimeoutPropose(0) ELSE OFF]]
--   /\ now      = 0
--   /\ enteredAt    = [v \in Honest |-> [r \in Rounds |-> IF r = 0 THEN 0 ELSE OFF]]
--   /\ decidedRound = [v \in Honest |-> OFF]
-- TimeoutPropose(r) == T0Propose + r * TDelta, and likewise TimeoutPrevote, TimeoutPrecommit.
after_init {
  round P := (0 : Int)
  step P := PROPOSE
  lockedValue P := nilValue
  lockedRound P := (-1 : Int)
  validValue P := nilValue
  validRound P := (-1 : Int)
  decision P := nilValue
  propTime Q I V J := (-1 : Int)
  pvTime Q I V := (-1 : Int)
  pcTime Q I V := (-1 : Int)
  rcvdProp P Q I V J := false
  rcvdPv P Q I V := false
  rcvdPc P Q I V := false
  timer P K := if K = tmPropose then T0Propose + 0 * TDelta else (-1 : Int)
  now := (0 : Int)
  enteredAt P I := if roundOf I = 0 then (0 : Int) else (-1 : Int)
  decidedRound P := (-1 : Int)
}

-- RProposalsFromProposerAt(p, r) == { m \in RProposals(p) : m.round = r /\ m.sender = Proposer[r] }:
-- a proposal of it is `rcvdProp p (Proposer r) i v j` with roundOf i = r.
-- RExistsPrevoteQuorum(p, v, r) == \E Q \in ByzQuorum : Q \subseteq RPrevoteSendersFor(p, v, r)
ghost relation RExistsPrevoteQuorum (p : node) (v : value) (i : rnd) :=
  ∃ Q : nodeSet, FinSet.card Q ≥ 2 * f + 1 ∧ ∀ n : node, FinSet.mem n Q → rcvdPv p n i v
-- RExistsPrecommitQuorum(p, v, r) == \E Q \in ByzQuorum : Q \subseteq RPrecommitSendersFor(p, v, r)
ghost relation RExistsPrecommitQuorum (p : node) (v : value) (i : rnd) :=
  ∃ Q : nodeSet, FinSet.card Q ≥ 2 * f + 1 ∧ ∀ n : node, FinSet.mem n Q → rcvdPc p n i v
-- RExistsAnyPrevoteQuorum(p, r) ==
--   \E Q \in ByzQuorum : Q \subseteq RSendersOfTypeAtRound(p, "Prevote", r)
ghost relation RExistsAnyPrevoteQuorum (p : node) (i : rnd) :=
  ∃ Q : nodeSet, FinSet.card Q ≥ 2 * f + 1 ∧ ∀ n : node, FinSet.mem n Q → ∃ v : value, rcvdPv p n i v
-- RExistsAnyPrecommitQuorum(p, r) ==
--   \E Q \in ByzQuorum : Q \subseteq RSendersOfTypeAtRound(p, "Precommit", r)
ghost relation RExistsAnyPrecommitQuorum (p : node) (i : rnd) :=
  ∃ Q : nodeSet, FinSet.card Q ≥ 2 * f + 1 ∧ ∀ n : node, FinSet.mem n Q → ∃ v : value, rcvdPc p n i v
-- \E W \in WeakQuorum : W \subseteq RSendersOfAnyMessageAt(p, r)
ghost relation RExistsWeakQuorumAt (p : node) (i : rnd) :=
  ∃ W : nodeSet, FinSet.card W ≥ f + 1 ∧ ∀ n : node, FinSet.mem n W →
    (∃ (v : value) (j : rnd), rcvdProp p n i v j) ∨ (∃ v : value, rcvdPv p n i v) ∨
      (∃ v : value, rcvdPc p n i v)

-- CanCompute(p): the disjuncts in the source's order.
ghost relation CanCompute (p : node) :=
  (∃ i : rnd, roundOf i = round p ∧
    -- step[p] = "propose" /\ Proposer[round[p]] = p
    -- /\ ~ \E msg \in sent : msg.type = "Proposal" /\ msg.round = round[p] /\ msg.sender = p
    ((step p = PROPOSE ∧ Proposer (round p) = p ∧
        ∀ (v : value) (j : rnd), propTime p i v j = -1) ∨
     -- step[p] = "propose" /\ timer[p]["propose"] # OFF /\ now >= timer[p]["propose"]
     (step p = PROPOSE ∧ timer p tmPropose ≠ -1 ∧ now ≥ timer p tmPropose) ∨
     -- step[p] = "propose"
     -- /\ \E prop \in RProposalsFromProposerAt(p, round[p]) : prop.validRound = -1
     (step p = PROPOSE ∧ ∃ (v : value) (j : rnd), roundOf j = -1 ∧ rcvdProp p (Proposer (round p)) i v j) ∨
     -- step[p] = "propose" /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
     --   RExistsPrevoteQuorum(p, prop.value, prop.validRound) /\ prop.validRound \in Range(0, round[p])
     (step p = PROPOSE ∧ ∃ (v : value) (j : rnd), rcvdProp p (Proposer (round p)) i v j ∧
        RExistsPrevoteQuorum p v j ∧ 0 ≤ roundOf j ∧ roundOf j < round p) ∨
     -- step[p] = "prevote" /\ timer[p]["prevote"] = OFF /\ RExistsAnyPrevoteQuorum(p, round[p])
     (step p = PREVOTE ∧ timer p tmPrevote = -1 ∧ RExistsAnyPrevoteQuorum p i) ∨
     -- step[p] = "prevote" /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
     --   RExistsPrevoteQuorum(p, prop.value, round[p]) /\ Valid(prop.value)
     (step p = PREVOTE ∧ ∃ (v : value) (j : rnd), rcvdProp p (Proposer (round p)) i v j ∧
        RExistsPrevoteQuorum p v i ∧ Valid v) ∨
     -- step[p] \in {"precommit", "decided"} /\ valid[p].round < round[p]
     -- /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
     --      RExistsPrevoteQuorum(p, prop.value, round[p]) /\ Valid(prop.value)
     ((step p = PRECOMMIT ∨ step p = DECIDED) ∧ validRound p < round p ∧
        ∃ (v : value) (j : rnd), rcvdProp p (Proposer (round p)) i v j ∧
          RExistsPrevoteQuorum p v i ∧ Valid v) ∨
     -- step[p] = "prevote" /\ RExistsPrevoteQuorum(p, nil, round[p])
     (step p = PREVOTE ∧ RExistsPrevoteQuorum p nilValue i) ∨
     -- step[p] = "prevote" /\ timer[p]["prevote"] # OFF /\ now >= timer[p]["prevote"]
     (step p = PREVOTE ∧ timer p tmPrevote ≠ -1 ∧ now ≥ timer p tmPrevote) ∨
     -- step[p] # "decided" /\ timer[p]["precommit"] = OFF /\ RExistsAnyPrecommitQuorum(p, round[p])
     (step p ≠ DECIDED ∧ timer p tmPrecommit = -1 ∧ RExistsAnyPrecommitQuorum p i))) ∨
  -- decision[p] = nil /\ \E r \in Rounds : \E prop \in RProposalsFromProposerAt(p, r) :
  --   RExistsPrecommitQuorum(p, prop.value, r) /\ Valid(prop.value)
  (decision p = nilValue ∧ ∃ (r : rnd) (v : value) (j : rnd), 0 ≤ roundOf r ∧
     rcvdProp p (Proposer (roundOf r)) r v j ∧ RExistsPrecommitQuorum p v r ∧ Valid v) ∨
  -- step[p] # "decided" /\ timer[p]["precommit"] # OFF /\ now >= timer[p]["precommit"]
  (step p ≠ DECIDED ∧ timer p tmPrecommit ≠ -1 ∧ now ≥ timer p tmPrecommit) ∨
  -- step[p] # "decided" /\ \E r \in Rounds :
  --   (\E W \in WeakQuorum : W \subseteq RSendersOfAnyMessageAt(p, r)) /\ r > round[p]
  (step p ≠ DECIDED ∧ ∃ r : rnd, 0 ≤ roundOf r ∧ RExistsWeakQuorumAt p r ∧ roundOf r > round p)

-- TimerLive(p, k) ==
--   CASE k = "propose"   -> step[p] = "propose"
--     [] k = "prevote"   -> step[p] = "prevote"
--     [] k = "precommit" -> step[p] # "decided"
ghost relation TimerLive (p : node) (k : timerKind) :=
  (k = tmPropose ∧ step p = PROPOSE) ∨ (k = tmPrevote ∧ step p = PREVOTE) ∨
    (k = tmPrecommit ∧ step p ≠ DECIDED)

-- PendingDeliveries == { pm \in Honest \X sent : pm[2] \notin rcvd[pm[1]] }
-- PendingDeliveries # {}:
ghost relation SomePending :=
  ∃ p : node, ¬ FinSet.mem p Faulty ∧
    ((∃ (q : node) (i : rnd) (v : value) (j : rnd), propTime q i v j ≠ -1 ∧ ¬ rcvdProp p q i v j) ∨
     (∃ (q : node) (i : rnd) (v : value), pvTime q i v ≠ -1 ∧ ¬ rcvdPv p q i v) ∨
     (∃ (q : node) (i : rnd) (v : value), pcTime q i v ≠ -1 ∧ ¬ rcvdPc p q i v))
-- \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2]), with
-- DeliveryDeadline(m) == (IF sentTime[m] >= GST THEN sentTime[m] ELSE GST) + Delta
ghost relation DeadlinesAhead :=
  ∀ p : node, ¬ FinSet.mem p Faulty →
    (∀ (q : node) (i : rnd) (v : value) (j : rnd), propTime q i v j ≠ -1 → ¬ rcvdProp p q i v j →
      now < (if propTime q i v j ≥ GST then propTime q i v j else GST) + Delta) ∧
    (∀ (q : node) (i : rnd) (v : value), pvTime q i v ≠ -1 → ¬ rcvdPv p q i v →
      now < (if pvTime q i v ≥ GST then pvTime q i v else GST) + Delta) ∧
    (∀ (q : node) (i : rnd) (v : value), pcTime q i v ≠ -1 → ¬ rcvdPc p q i v →
      now < (if pcTime q i v ≥ GST then pcTime q i v else GST) + Delta)

-- Next == \/ \E p \in Honest : HonestNext(p)
--         \/ \E p \in Faulty : FaultyStep(p)
--         \/ Tick
-- HonestNext(p) == HonestStep(p) \/ Deliver(p); HonestStep(p) is the disjunction of the thirteen
-- actions below. One action per disjunct, each with the parameter p and its guard.
-- Broadcast(p, m) ==
--   /\ sentTime' = [sentTime EXCEPT ![m] = now]
--   /\ rcvd'     = [rcvd     EXCEPT ![p] = @ \cup {m}]

-- Propose(p) ==
--   /\ step[p] = "propose"
--   /\ Proposer[round[p]] = p
--   /\ ~ \E msg \in sent :
--          msg.type = "Proposal" /\ msg.round = round[p] /\ msg.sender = p
--   /\ \E v \in IF valid[p].value # nil
--               THEN {valid[p].value}
--               ELSE getValue :
--        Broadcast(p, Proposal(p, round[p], v, valid[p].round))
--   /\ UNCHANGED << round, step, locked, valid, decision, timer, now, enteredAt, decidedRound >>
-- getValue == {v \in Values : Valid(v)}
action Propose (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PROPOSE
  require Proposer (round p) = p
  -- round[p], a field of the message: its index.
  let i : rnd :| roundOf i = round p
  require ∀ (v : value) (j : rnd), propTime p i v j = -1
  let v : value :| if validValue p ≠ nilValue then v = validValue p else v ≠ nilValue ∧ Valid v
  let j : rnd :| roundOf j = validRound p
  propTime p i v j := now
  rcvdProp p p i v j := true
}

-- OnTimeoutPropose(p) ==
--   /\ step[p] = "propose"
--   /\ timer[p]["propose"] # OFF /\ now >= timer[p]["propose"]
--   /\ Broadcast(p, Prevote(p, round[p], nil))
--   /\ step'  = [step  EXCEPT ![p] = "prevote"]
--   /\ timer' = [timer EXCEPT ![p]["propose"] = OFF]
--   /\ UNCHANGED << round, locked, valid, decision, now, enteredAt, decidedRound >>
action OnTimeoutPropose (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PROPOSE
  require timer p tmPropose ≠ -1 ∧ now ≥ timer p tmPropose
  let i : rnd :| roundOf i = round p
  pvTime p i nilValue := now
  rcvdPv p p i nilValue := true
  step p := PREVOTE
  timer p tmPropose := (-1 : Int)
}

-- OnProposalNoPOL(p) ==
--   /\ step[p] = "propose"
--   /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
--        /\ prop.validRound = -1
--        /\ LET v == prop.value
--               voteValueID ==
--                 IF Valid(v) /\ (locked[p].round = -1 \/ locked[p].value = v)
--                 THEN v
--                 ELSE nil
--           IN Broadcast(p, Prevote(p, round[p], voteValueID))
--   /\ step'  = [step  EXCEPT ![p] = "prevote"]
--   /\ timer' = [timer EXCEPT ![p]["propose"] = OFF]
--   /\ UNCHANGED << round, locked, valid, decision, now, enteredAt, decidedRound >>
-- A proposal with validRound -1 is fixed by its value.
action OnProposalNoPOL (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PROPOSE
  let i : rnd :| roundOf i = round p
  let nilRound : rnd :| roundOf nilRound = -1
  let v : value :| rcvdProp p (Proposer (round p)) i v nilRound
  let voteValueID := if Valid v ∧ (lockedRound p = -1 ∨ lockedValue p = v) then v else nilValue
  pvTime p i voteValueID := now
  rcvdPv p p i voteValueID := true
  step p := PREVOTE
  timer p tmPropose := (-1 : Int)
}

-- OnProposalWithPOL(p) ==
--   /\ step[p] = "propose"
--   /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
--        /\ RExistsPrevoteQuorum(p, prop.value, prop.validRound)
--        /\ prop.validRound \in Range(0, round[p])
--        /\ LET v  == prop.value
--               vr == prop.validRound
--               voteValueID ==
--                 IF Valid(v) /\ (locked[p].round <= vr \/ locked[p].value = v)
--                 THEN v
--                 ELSE nil
--           IN Broadcast(p, Prevote(p, round[p], voteValueID))
--   /\ step'  = [step  EXCEPT ![p] = "prevote"]
--   /\ timer' = [timer EXCEPT ![p]["propose"] = OFF]
--   /\ UNCHANGED << round, locked, valid, decision, now, enteredAt, decidedRound >>
-- Range(a, b) == {x \in Int: a <= x /\ x < b}
action OnProposalWithPOL (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PROPOSE
  let i : rnd :| roundOf i = round p
  -- prop: its value v and validRound vr.
  let vr : rnd :| 0 ≤ roundOf vr ∧ roundOf vr < round p
  let v : value :| rcvdProp p (Proposer (round p)) i v vr
  require RExistsPrevoteQuorum p v vr
  let voteValueID := if Valid v ∧ (lockedRound p ≤ roundOf vr ∨ lockedValue p = v) then v else nilValue
  pvTime p i voteValueID := now
  rcvdPv p p i voteValueID := true
  step p := PREVOTE
  timer p tmPropose := (-1 : Int)
}

-- ScheduleTimeoutPrevote(p) ==
--   /\ step[p] = "prevote"
--   /\ RExistsAnyPrevoteQuorum(p, round[p])
--   /\ timer[p]["prevote"] = OFF
--   /\ timer' = [timer EXCEPT ![p]["prevote"] = now + TimeoutPrevote(round[p])]
--   /\ UNCHANGED << round, step, locked, valid, decision, sentTime, rcvd, now, enteredAt, decidedRound >>
action ScheduleTimeoutPrevote (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  require RExistsAnyPrevoteQuorum p i
  require timer p tmPrevote = -1
  timer p tmPrevote := now + (T0Prevote + round p * TDelta)
}

-- OnPrevoteQuorumValueFirstTime(p) ==
--   /\ step[p] = "prevote"
--   /\ \E prop \in RProposalsFromProposerAt(p, round[p]):
--        /\ RExistsPrevoteQuorum(p, prop.value, round[p])
--        /\ Valid(prop.value)
--        /\ LET v == prop.value
--               newRecord == [value |-> v, round |-> round[p]]
--           IN /\ locked' = [locked EXCEPT ![p] = newRecord]
--              /\ Broadcast(p, Precommit(p, round[p], v))
--              /\ step'   = [step EXCEPT ![p] = "precommit"]
--              /\ valid'  = [valid EXCEPT ![p] = newRecord]
--   /\ UNCHANGED << round, decision, timer, now, enteredAt, decidedRound >>
-- The update depends on prop only through its value.
action OnPrevoteQuorumValueFirstTime (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  let v : value :| ∃ vr : rnd, rcvdProp p (Proposer (round p)) i v vr
  require RExistsPrevoteQuorum p v i
  require Valid v
  lockedValue p := v
  lockedRound p := round p
  pcTime p i v := now
  rcvdPc p p i v := true
  step p := PRECOMMIT
  validValue p := v
  validRound p := round p
}

-- OnPrevoteQuorumValueLateUpdate(p) ==
--   /\ step[p] \in {"precommit", "decided"}
--   /\ valid[p].round < round[p]
--   /\ \E prop \in RProposalsFromProposerAt(p, round[p]) :
--        /\ RExistsPrevoteQuorum(p, prop.value, round[p])
--        /\ Valid(prop.value)
--        /\ valid' = [valid EXCEPT ![p] =
--                       [value |-> prop.value, round |-> round[p]]]
--   /\ UNCHANGED << round, step, locked, decision, sentTime, rcvd, timer, now, enteredAt, decidedRound >>
action OnPrevoteQuorumValueLateUpdate (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PRECOMMIT ∨ step p = DECIDED
  require validRound p < round p
  let i : rnd :| roundOf i = round p
  let v : value :| ∃ vr : rnd, rcvdProp p (Proposer (round p)) i v vr
  require RExistsPrevoteQuorum p v i
  require Valid v
  validValue p := v
  validRound p := round p
}

-- OnPrevoteQuorumNil(p) ==
--   /\ step[p] = "prevote"
--   /\ RExistsPrevoteQuorum(p, nil, round[p])
--   /\ Broadcast(p, Precommit(p, round[p], nil))
--   /\ step' = [step EXCEPT ![p] = "precommit"]
--   /\ UNCHANGED << round, locked, valid, decision, timer, now, enteredAt, decidedRound >>
action OnPrevoteQuorumNil (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  require RExistsPrevoteQuorum p nilValue i
  pcTime p i nilValue := now
  rcvdPc p p i nilValue := true
  step p := PRECOMMIT
}

-- OnTimeoutPrevote(p) ==
--   /\ step[p] = "prevote"
--   /\ timer[p]["prevote"] # OFF /\ now >= timer[p]["prevote"]
--   /\ Broadcast(p, Precommit(p, round[p], nil))
--   /\ step'  = [step  EXCEPT ![p] = "precommit"]
--   /\ timer' = [timer EXCEPT ![p]["prevote"] = OFF]
--   /\ UNCHANGED << round, locked, valid, decision, now, enteredAt, decidedRound >>
action OnTimeoutPrevote (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p = PREVOTE
  require timer p tmPrevote ≠ -1 ∧ now ≥ timer p tmPrevote
  let i : rnd :| roundOf i = round p
  pcTime p i nilValue := now
  rcvdPc p p i nilValue := true
  step p := PRECOMMIT
  timer p tmPrevote := (-1 : Int)
}

-- ScheduleTimeoutPrecommit(p) ==
--   /\ RExistsAnyPrecommitQuorum(p, round[p])
--   /\ timer[p]["precommit"] = OFF
--   /\ step[p] # "decided"
--   /\ timer' = [timer EXCEPT ![p]["precommit"] = now + TimeoutPrecommit(round[p])]
--   /\ UNCHANGED << round, step, locked, valid, decision, sentTime, rcvd, now, enteredAt, decidedRound >>
action ScheduleTimeoutPrecommit (p : node) {
  require ¬ FinSet.mem p Faulty
  let i : rnd :| roundOf i = round p
  require RExistsAnyPrecommitQuorum p i
  require timer p tmPrecommit = -1
  require step p ≠ DECIDED
  timer p tmPrecommit := now + (T0Precommit + round p * TDelta)
}

-- OnPrecommitQuorumValue(p) ==
--   /\ decision[p] = nil
--   /\ \E r \in Rounds: \E prop \in RProposalsFromProposerAt(p, r):
--        /\ RExistsPrecommitQuorum(p, prop.value, r)
--        /\ Valid(prop.value)
--        /\ decision' = [decision EXCEPT ![p] = prop.value]
--        /\ step'     = [step     EXCEPT ![p] = "decided"]
--        /\ decidedRound' = [decidedRound EXCEPT ![p] = r]
--   /\ UNCHANGED << round, locked, valid, sentTime, rcvd, timer, now, enteredAt >>
action OnPrecommitQuorumValue (p : node) {
  require ¬ FinSet.mem p Faulty
  require decision p = nilValue
  let r : rnd :| roundOf r ≥ 0
  let v : value :| ∃ vr : rnd, rcvdProp p (Proposer (roundOf r)) r v vr
  require RExistsPrecommitQuorum p v r
  require Valid v
  decision p := v
  step p := DECIDED
  decidedRound p := roundOf r
}

-- OnTimeoutPrecommit(p) ==
--   /\ step[p] # "decided"
--   /\ timer[p]["precommit"] # OFF /\ now >= timer[p]["precommit"]
--   /\ round' = [round EXCEPT ![p] = round[p] + 1]
--   /\ step'  = [step  EXCEPT ![p] = "propose"]
--   /\ timer' = [timer EXCEPT ![p] = ResetTimersFor(p, round[p] + 1)]
--   /\ enteredAt' = [enteredAt EXCEPT ![p][round[p] + 1] = now]
--   /\ UNCHANGED << locked, valid, decision, sentTime, rcvd, now, decidedRound >>
-- ResetTimersFor(p, r) ==
--   [k \in TimerType |-> IF k = "propose" THEN now + TimeoutPropose(r) ELSE OFF]
-- round[p] + 1 <= MaxRound: the bound on Rounds (see the header).
action OnTimeoutPrecommit (p : node) {
  require ¬ FinSet.mem p Faulty
  require step p ≠ DECIDED
  require timer p tmPrecommit ≠ -1 ∧ now ≥ timer p tmPrecommit
  require round p + 1 ≤ MaxRound
  let r := round p + 1
  let i : rnd :| roundOf i = r
  round p := r
  step p := PROPOSE
  timer p K := if K = tmPropose then now + (T0Propose + r * TDelta) else (-1 : Int)
  enteredAt p i := now
}

-- SkipRound(p, r) ==
--   /\ step[p] # "decided"
--   /\ \E W \in WeakQuorum: W \subseteq RSendersOfAnyMessageAt(p, r)
--   /\ r > round[p]
--   /\ round' = [round EXCEPT ![p] = r]
--   /\ step'  = [step  EXCEPT ![p] = "propose"]
--   /\ timer' = [timer EXCEPT ![p] = ResetTimersFor(p, r)]
--   /\ enteredAt' = [enteredAt EXCEPT ![p][r] = now]
--   /\ UNCHANGED << locked, valid, decision, sentTime, rcvd, now, decidedRound >>
-- HonestStep's disjunct \E r \in Rounds : SkipRound(p, r): r is the action's parameter, as its index.
action SkipRound (p : node) (i : rnd) {
  require ¬ FinSet.mem p Faulty
  require 0 ≤ roundOf i
  require step p ≠ DECIDED
  require RExistsWeakQuorumAt p i
  require roundOf i > round p
  round p := roundOf i
  step p := PROPOSE
  timer p K := if K = tmPropose then now + (T0Propose + roundOf i * TDelta) else (-1 : Int)
  enteredAt p i := now
}

-- FaultyStep(p) ==
--   /\ \E m \in Message, c \in Honest :
--        /\ m.sender = p
--        /\ sentTime[m] = OFF
--        /\ sentTime' = [sentTime EXCEPT ![m] = now]
--        /\ rcvd' = [rcvd EXCEPT ![c] = @ \cup {m}]
--   /\ UNCHANGED << round, step, locked, valid, decision, timer, now, enteredAt, decidedRound >>
-- Message == ProposalMsg \cup PrevoteMsg \cup PrecommitMsg: m is its type t, round r, value v and,
-- for a proposal, validRound vr; a proposal's value is in Values, its validRound in
-- Rounds \cup {-1}. Prevotes and precommits have no validRound: vr is fixed to -1 for them.
action FaultyStep (p : node) {
  require FinSet.mem p Faulty
  let t ← pick msgType
  let r : rnd :| roundOf r ≥ 0
  let v : value :| t ≠ tProposal ∨ v ≠ nilValue
  let vr : rnd :| t = tProposal ∨ roundOf vr = -1
  let c : node :| ¬ FinSet.mem c Faulty
  require if t = tProposal then propTime p r v vr = -1
    else if t = tPrevote then pvTime p r v = -1 else pcTime p r v = -1
  if t = tProposal then
    propTime p r v vr := now
    rcvdProp c p r v vr := true
  else
    if t = tPrevote then
      pvTime p r v := now
      rcvdPv c p r v := true
    else
      pcTime p r v := now
      rcvdPc c p r v := true
}

-- Deliver(p) ==
--   /\ Available(p) # {}
--   /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup Available(p)]
--   /\ UNCHANGED << round, step, locked, valid, decision, sentTime, timer, now, enteredAt, decidedRound >>
-- Available(p) == { m \in sent : m \notin rcvd[p] /\ now >= sentTime[m] }
-- sent == { m \in Message : sentTime[m] # OFF }
action Deliver (p : node) {
  require ¬ FinSet.mem p Faulty
  require (∃ (q : node) (i : rnd) (v : value) (j : rnd),
      propTime q i v j ≠ -1 ∧ ¬ rcvdProp p q i v j ∧ now ≥ propTime q i v j) ∨
    (∃ (q : node) (i : rnd) (v : value), pvTime q i v ≠ -1 ∧ ¬ rcvdPv p q i v ∧ now ≥ pvTime q i v) ∨
    (∃ (q : node) (i : rnd) (v : value), pcTime q i v ≠ -1 ∧ ¬ rcvdPc p q i v ∧ now ≥ pcTime q i v)
  rcvdProp p Q I V J := rcvdProp p Q I V J ∨ (propTime Q I V J ≠ -1 ∧ now ≥ propTime Q I V J)
  rcvdPv p Q I V := rcvdPv p Q I V ∨ (pvTime Q I V ≠ -1 ∧ now ≥ pvTime Q I V)
  rcvdPc p Q I V := rcvdPc p Q I V ∨ (pcTime Q I V ≠ -1 ∧ now ≥ pcTime Q I V)
}

-- Tick ==
--   /\ TickUseful
--   /\ ~ \E p \in Honest : CanCompute(p)
--   /\ \A pm \in PendingDeliveries : now < DeliveryDeadline(pm[2])
--   /\ now' = now + 1
--   /\ UNCHANGED << round, step, locked, valid, decision, sentTime, rcvd, timer, enteredAt, decidedRound >>
-- TickUseful ==
--   \/ PendingDeliveries # {}
--   \/ \E p \in Honest, k \in TimerType :
--        timer[p][k] # OFF /\ now < timer[p][k] /\ TimerLive(p, k)
action Tick {
  require SomePending ∨
    (∃ (p : node) (k : timerKind), ¬ FinSet.mem p Faulty ∧
      timer p k ≠ -1 ∧ now < timer p k ∧ TimerLive p k)
  require ∀ p : node, ¬ FinSet.mem p Faulty → ¬ CanCompute p
  require DeadlinesAhead
  now := now + 1
}

-- Agreement ==
--   \A p, q \in Honest :
--     decision[p] # nil /\ decision[q] # nil => decision[p] = decision[q]
safety [Agreement] ∀ (p q : node), ¬ FinSet.mem p Faulty → ¬ FinSet.mem q Faulty →
  decision p ≠ nilValue → decision q ≠ nilValue → decision p = decision q

-- Validity ==
--   \A p \in Honest :
--     decision[p] # nil => Valid(decision[p])
safety [Validity] ∀ (p : node), ¬ FinSet.mem p Faulty → decision p ≠ nilValue → Valid (decision p)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TendermintPartialSyncConcrete
