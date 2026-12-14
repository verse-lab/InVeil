import VeilRefinement.Frontend

/-! Translation of `TendermintByzantine.tla` (Hernán Vanzetto, circlefin/formal-tendermint
`0d8a39ee3683c6d0472a4030f6fc337648f0dce1`, `tendermint/tla/`): one height of Tendermint consensus,
all rounds, with honest validators running the operational algorithm and faulty validators injecting
any message with their own sender, and the properties `Agreement` and `Validity`. The source is in
`reference/`; the mapping and the encoding decisions are in PORTING_NOTES.md.

* Validators are the sort `node`; `Faulty` is a relation on it and `Honest == Validators \ Faulty`
  is its complement.
* Values are the sort `value`, `ValuesOrNil == Values \cup {nil}`: `nilValue` is `nil` and every
  other element is in `Values`.
* `ByzQuorum` and `WeakQuorum` are the sorts `byzQ` and `weakQ`: each element is a set of validators
  through its membership (`n ∈ Q`).
* Rounds are integers. `Rounds == Nat` is bounded by the constant `MaxRound`, as TLC's
  `Nat <- 0..MaxRound` does: `Rounds \cup {-1} = -1..MaxRound` is the range of the injective
  `roundOf` on the sort `rnd`, and a message's round fields are `rnd` indices. An honest validator's
  round stays within `0..MaxRound`: `AdvanceRound` requires `round[p] + 1 <= MaxRound`, which is the
  TLC harness's state constraint.
* `sent` is three relations keyed by the messages' fields; the type field of a message is the
  relation it is in. A message is its content, so the relations hold exactly the messages of `sent`.
* `LockState` records are their two fields: `locked[p]` is `lockedValue p` and `lockedRound p`,
  `valid[p]` is `validValue p` and `validRound p`. -/
veil module TendermintByzantineConcrete

type node
type value
type rnd
-- The elements of ByzQuorum and of WeakQuorum, each a set of validators through its membership.
type byzQ
type weakQ
instantiate bm : Membership node byzQ
instantiate wm : Membership node weakQ

-- Step == {"propose", "prevote", "precommit", "decided"}
enum stepKind = { PROPOSE, PREVOTE, PRECOMMIT, DECIDED }
-- The type field of a message, for FaultyStep's choice of `m \in Message`.
enum msgType = { tProposal, tPrevote, tPrecommit }

-- CONSTANTS Validators, Values, Valid(_), Proposer, Faulty, ByzQuorum, WeakQuorum
immutable relation Valid : value → Bool
-- Proposer \in [Nat -> Validators], read at rounds in Rounds.
immutable function Proposer : Int → node
immutable relation Faulty : node → Bool
-- nil == CHOOSE v: v \notin Values
immutable individual nilValue : value
-- The bound on Rounds (TLC's `Nat <- 0..MaxRound`); Rounds \cup {-1} through the index sort `rnd`.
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
-- VARIABLE sent:
-- Proposal(q, r, v, vr) \in sent is `proposal q i v j` with roundOf i = r, roundOf j = vr;
-- Prevote(q, r, v) \in sent is `prevote q i v` and Precommit(q, r, v) \in sent is `precommit q i v`.
relation proposal : node → rnd → value → rnd → Bool
relation prevote : node → rnd → value → Bool
relation precommit : node → rnd → value → Bool

#gen_state

-- ASSUME ValidatorsNonEmpty == Validators # {}: a sort fact.
-- ASSUME ValidIsBoolean == \A v \in Values : Valid(v) \in BOOLEAN: `Valid` is a relation.
-- ASSUME ValidNonEmpty == \E v \in Values : Valid(v)
assumption [ValidNonEmpty] ∃ v : value, v ≠ nilValue ∧ Valid v
-- ASSUME FaultyType == Faulty \subseteq Validators: a sort fact.
-- ASSUME HonestNonEmpty == Honest # {}
assumption [HonestNonEmpty] ∃ n : node, ¬ Faulty n
-- ASSUME ProposerType == Proposer \in [Nat -> Validators]: a sort fact.
-- ASSUME ByzQuorumType == ByzQuorum \in SUBSET (SUBSET Validators): a sort fact.
-- ASSUME ByzQuorumIntersection == \A Q1, Q2 \in ByzQuorum : Q1 \cap Q2 \cap Honest # {}
assumption [ByzQuorumIntersection] ∀ (Q1 Q2 : byzQ), ∃ n : node, n ∈ Q1 ∧ n ∈ Q2 ∧ ¬ Faulty n
-- ASSUME WeakQuorumType == WeakQuorum \in SUBSET (SUBSET Validators): a sort fact.
-- ASSUME WeakQuorumHasHonest == \A W \in WeakQuorum : W \cap Honest # {}
assumption [WeakQuorumHasHonest] ∀ (W : weakQ), ∃ n : node, n ∈ W ∧ ¬ Faulty n

-- The encoding: MaxRound is a round, and `rnd` indexes Rounds \cup {-1} = -1..MaxRound one to one.
assumption [MaxRound_nonneg] 0 ≤ MaxRound
assumption [roundOf_range] ∀ i : rnd, -1 ≤ roundOf i ∧ roundOf i ≤ MaxRound
assumption [roundOf_onto] ∀ r : Int, -1 ≤ r → r ≤ MaxRound → ∃ i : rnd, roundOf i = r
assumption [roundOf_injective] ∀ i j : rnd, roundOf i = roundOf j → i = j

-- Init ==
--   /\ round    = [v \in Honest |-> 0]
--   /\ step     = [v \in Honest |-> "propose"]
--   /\ locked   = [v \in Honest |-> [value |-> nil, round |-> -1]]
--   /\ valid    = [v \in Honest |-> [value |-> nil, round |-> -1]]
--   /\ decision = [v \in Honest |-> nil]
--   /\ sent     = {}
after_init {
  round P := (0 : Int)
  step P := PROPOSE
  lockedValue P := nilValue
  lockedRound P := (-1 : Int)
  validValue P := nilValue
  validRound P := (-1 : Int)
  decision P := nilValue
  proposal Q I V J := false
  prevote Q I V := false
  precommit Q I V := false
}

-- ExistsPrevoteQuorum(v, r) == \E Q \in ByzQuorum : Q \subseteq PrevoteSendersFor(v, r)
ghost relation ExistsPrevoteQuorum (v : value) (i : rnd) := ∃ Q : byzQ, ∀ n : node, n ∈ Q → prevote n i v
-- ExistsPrecommitQuorum(v, r) == \E Q \in ByzQuorum : Q \subseteq PrecommitSendersFor(v, r)
ghost relation ExistsPrecommitQuorum (v : value) (i : rnd) :=
  ∃ Q : byzQ, ∀ n : node, n ∈ Q → precommit n i v

-- Next == \E p \in Honest: Propose(p) \/ ... \/ SkipRound(p)
--         \/ \E p \in Faulty : FaultyStep(p)
-- One action per disjunct, each with the parameter p and its guard.

-- Propose(p) ==
--   /\ step[p] = "propose"
--   /\ Proposer[round[p]] = p
--   /\ ~ \E msg \in ProposalsAt(round[p]) : msg.sender = p
--   /\ \E v \in IF valid[p].value # nil
--               THEN {valid[p].value}
--               ELSE getValue :
--        sent' = sent \cup {Proposal(p, round[p], v, valid[p].round)}
--   /\ UNCHANGED << round, step, locked, valid, decision >>
-- getValue == {v \in Values : Valid(v)}
action Propose (p : node) {
  require ¬ Faulty p
  require step p = PROPOSE
  require Proposer (round p) = p
  -- round[p], a field of the message: its index.
  let i : rnd :| roundOf i = round p
  require ∀ (v : value) (j : rnd), ¬ proposal p i v j
  let v : value :| if validValue p ≠ nilValue then v = validValue p else v ≠ nilValue ∧ Valid v
  let j : rnd :| roundOf j = validRound p
  proposal p i v j := true
}

-- PrevoteNil(p) ==
--   /\ step[p] = "propose"
--   /\ sent' = sent \cup {Prevote(p, round[p], nil)}
--   /\ step' = [step EXCEPT ![p] = "prevote"]
--   /\ UNCHANGED << round, locked, valid, decision >>
action PrevoteNil (p : node) {
  require ¬ Faulty p
  require step p = PROPOSE
  let i : rnd :| roundOf i = round p
  prevote p i nilValue := true
  step p := PREVOTE
}

-- OnProposalNoPOL(p) ==
--   /\ step[p] = "propose"
--   /\ \E prop \in ProposalsFromProposerAt(round[p]) :
--        /\ prop.validRound = -1
--        /\ LET v == prop.value
--               voteValueID ==
--                 IF Valid(v) /\ (locked[p].round = -1 \/ locked[p].value = v)
--                 THEN v
--                 ELSE nil
--           IN /\ sent' = sent \cup {Prevote(p, round[p], voteValueID)}
--              /\ step' = [step EXCEPT ![p] = "prevote"]
--   /\ UNCHANGED << round, locked, valid, decision >>
-- ProposalsFromProposerAt(r) == { m \in SentProposals : m.round = r /\ m.sender = Proposer[r]}
-- A proposal with validRound -1 is fixed by its value.
action OnProposalNoPOL (p : node) {
  require ¬ Faulty p
  require step p = PROPOSE
  let i : rnd :| roundOf i = round p
  let nilRound : rnd :| roundOf nilRound = -1
  let v : value :| proposal (Proposer (round p)) i v nilRound
  let voteValueID := if Valid v ∧ (lockedRound p = -1 ∨ lockedValue p = v) then v else nilValue
  prevote p i voteValueID := true
  step p := PREVOTE
}

-- OnProposalWithPOL(p) ==
--   /\ step[p] = "propose"
--   /\ \E prop \in ProposalsFromProposerAt(round[p]) :
--        /\ ExistsPrevoteQuorum(prop.value, prop.validRound)
--        /\ prop.validRound \in Range(0, round[p])
--        /\ LET v  == prop.value
--               vr == prop.validRound
--               voteValueID ==
--                 IF Valid(v) /\ (locked[p].round <= vr \/ locked[p].value = v)
--                 THEN v
--                 ELSE nil
--           IN /\ sent' = sent \cup {Prevote(p, round[p], voteValueID)}
--              /\ step' = [step EXCEPT ![p] = "prevote"]
--   /\ UNCHANGED << round, locked, valid, decision >>
-- Range(a, b) == {x \in Int: a <= x /\ x < b}
action OnProposalWithPOL (p : node) {
  require ¬ Faulty p
  require step p = PROPOSE
  let i : rnd :| roundOf i = round p
  -- prop: its value v and validRound vr.
  let vr : rnd :| 0 ≤ roundOf vr ∧ roundOf vr < round p
  let v : value :| proposal (Proposer (round p)) i v vr
  require ExistsPrevoteQuorum v vr
  let voteValueID := if Valid v ∧ (lockedRound p ≤ roundOf vr ∨ lockedValue p = v) then v else nilValue
  prevote p i voteValueID := true
  step p := PREVOTE
}

-- OnPrevoteQuorumValueFirstTime(p) ==
--   /\ step[p] = "prevote"
--   /\ \E prop \in ProposalsFromProposerAt(round[p]):
--        /\ ExistsPrevoteQuorum(prop.value, round[p])
--        /\ Valid(prop.value)
--        /\ LET v == prop.value
--               newRecord == [value |-> v, round |-> round[p]]
--           IN /\ locked' = [locked EXCEPT ![p] = newRecord]
--              /\ sent'   = sent \cup {Precommit(p, round[p], v)}
--              /\ step'   = [step EXCEPT ![p] = "precommit"]
--              /\ valid'  = [valid EXCEPT ![p] = newRecord]
--   /\ UNCHANGED << round, decision >>
-- The update depends on prop only through its value.
action OnPrevoteQuorumValueFirstTime (p : node) {
  require ¬ Faulty p
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  let v : value :| ∃ vr : rnd, proposal (Proposer (round p)) i v vr
  require ExistsPrevoteQuorum v i
  require Valid v
  lockedValue p := v
  lockedRound p := round p
  precommit p i v := true
  step p := PRECOMMIT
  validValue p := v
  validRound p := round p
}

-- OnPrevoteQuorumValueLateUpdate(p) ==
--   /\ step[p] \in {"precommit", "decided"}
--   /\ valid[p].round < round[p]
--   /\ \E prop \in ProposalsFromProposerAt(round[p]) :
--        /\ ExistsPrevoteQuorum(prop.value, round[p])
--        /\ Valid(prop.value)
--        /\ valid' = [valid EXCEPT ![p] =
--                       [value |-> prop.value, round |-> round[p]]]
--   /\ UNCHANGED << round, step, locked, decision, sent >>
action OnPrevoteQuorumValueLateUpdate (p : node) {
  require ¬ Faulty p
  require step p = PRECOMMIT ∨ step p = DECIDED
  require validRound p < round p
  let i : rnd :| roundOf i = round p
  let v : value :| ∃ vr : rnd, proposal (Proposer (round p)) i v vr
  require ExistsPrevoteQuorum v i
  require Valid v
  validValue p := v
  validRound p := round p
}

-- OnPrevoteQuorumNil(p) ==
--   /\ step[p] = "prevote"
--   /\ ExistsPrevoteQuorum(nil, round[p])
--   /\ sent' = sent \cup {Precommit(p, round[p], nil)}
--   /\ step' = [step EXCEPT ![p] = "precommit"]
--   /\ UNCHANGED << round, locked, valid, decision >>
action OnPrevoteQuorumNil (p : node) {
  require ¬ Faulty p
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  require ExistsPrevoteQuorum nilValue i
  precommit p i nilValue := true
  step p := PRECOMMIT
}

-- PrecommitNil(p) ==
--   /\ step[p] = "prevote"
--   /\ sent' = sent \cup {Precommit(p, round[p], nil)}
--   /\ step' = [step EXCEPT ![p] = "precommit"]
--   /\ UNCHANGED << round, locked, valid, decision >>
action PrecommitNil (p : node) {
  require ¬ Faulty p
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  precommit p i nilValue := true
  step p := PRECOMMIT
}

-- OnPrecommitQuorumValue(p) ==
--   /\ decision[p] = nil
--   /\ \E r \in Rounds: \E prop \in ProposalsFromProposerAt(r):
--        /\ ExistsPrecommitQuorum(prop.value, r)
--        /\ Valid(prop.value)
--        /\ decision' = [decision EXCEPT ![p] = prop.value]
--        /\ step'     = [step     EXCEPT ![p] = "decided"]
--   /\ UNCHANGED << round, locked, valid, sent >>
action OnPrecommitQuorumValue (p : node) {
  require ¬ Faulty p
  require decision p = nilValue
  let r : rnd :| roundOf r ≥ 0
  let v : value :| ∃ vr : rnd, proposal (Proposer (roundOf r)) r v vr
  require ExistsPrecommitQuorum v r
  require Valid v
  decision p := v
  step p := DECIDED
}

-- AdvanceRound(p) ==
--   /\ step[p] # "decided"
--   /\ round' = [round EXCEPT ![p] = round[p] + 1]
--   /\ step'  = [step  EXCEPT ![p] = "propose"]
--   /\ UNCHANGED << locked, valid, decision, sent >>
-- round[p] + 1 <= MaxRound: the bound on Rounds (see the header).
action AdvanceRound (p : node) {
  require ¬ Faulty p
  require step p ≠ DECIDED
  require round p + 1 ≤ MaxRound
  round p := round p + 1
  step p := PROPOSE
}

-- SkipRound(p) ==
--   /\ step[p] # "decided"
--   /\ \E r \in Rounds :
--       /\ \E W \in WeakQuorum: W \subseteq SendersOfAnyMessageAt(r)
--       /\ r > round[p]
--       /\ round' = [round EXCEPT ![p] = r]
--   /\ step'  = [step  EXCEPT ![p] = "propose"]
--   /\ UNCHANGED << locked, valid, decision, sent >>
-- SendersOfAnyMessageAt(r): the senders of the proposals, prevotes and precommits of round r.
action SkipRound (p : node) {
  require ¬ Faulty p
  require step p ≠ DECIDED
  let r : rnd :| roundOf r ≥ 0 ∧ roundOf r > round p
  require ∃ W : weakQ, ∀ n : node, n ∈ W →
    (∃ (v : value) (vr : rnd), proposal n r v vr) ∨ (∃ v : value, prevote n r v) ∨
      (∃ v : value, precommit n r v)
  round p := roundOf r
  step p := PROPOSE
}

-- FaultyStep(p) ==
--   /\ \E m \in Message :
--        /\ m.sender = p
--        /\ sent' = sent \cup {m}
--   /\ UNCHANGED << round, step, locked, valid, decision >>
-- Message == ProposalMsg \cup PrevoteMsg \cup PrecommitMsg: m is its type t, round r, value v and,
-- for a proposal, validRound vr; a proposal's value is in Values, its validRound in
-- Rounds \cup {-1}. Prevotes and precommits have no validRound: vr is fixed to -1 for them.
action FaultyStep (p : node) {
  require Faulty p
  let t ← pick msgType
  let r : rnd :| roundOf r ≥ 0
  let v : value :| t ≠ tProposal ∨ v ≠ nilValue
  let vr : rnd :| t = tProposal ∨ roundOf vr = -1
  if t = tProposal then
    proposal p r v vr := true
  else
    if t = tPrevote then
      prevote p r v := true
    else
      precommit p r v := true
}

-- Agreement ==
--   \A p, q \in Honest :
--     decision[p] # nil /\ decision[q] # nil => decision[p] = decision[q]
safety [Agreement] ∀ (p q : node), ¬ Faulty p → ¬ Faulty q →
  decision p ≠ nilValue → decision q ≠ nilValue → decision p = decision q

-- Validity ==
--   \A p \in Honest :
--     decision[p] # nil => Valid(decision[p])
safety [Validity] ∀ (p : node), ¬ Faulty p → decision p ≠ nilValue → Valid (decision p)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TendermintByzantineConcrete
