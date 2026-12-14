import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `TendermintAcc_004_draft.tla` (Igor Konnov and Zarko Milosevic, cometbft/cometbft
`05dbaef8511712aabd088fcf91cc2ca1151452b3`, `spec/light-client/accountability/`): one height of
Tendermint consensus, all rounds, with the Byzantine messages injected in the initial states, and the
properties `Accountability` and `Validity` in the source's accountability setting: up to fewer than
`2 * T + 1` faulty processes, where `Agreement` can fail. `Agreement` under at most `T` faulty
processes is `../tendermint_agreement`. The source is in `reference/`; the mapping and the encoding
decisions are in PORTING_NOTES.md.

* Processes are the sort `proc` (`AllProcs == Corr \union Faulty`); `Corr` and `Faulty` are constant
  finite sets of processes (`TLA.FinSet`), `Cardinality` is `FinSet.card`.
* `N` and `T` are `nN` and `tT` (a capitalised single letter is an implicitly quantified variable in
  Veil), integers as in the source.
* Values are the sort `value`, `ValuesOrNil == Values \union {NilValue}`: `ValidValues` and
  `InvalidValues` are relations on it and `NilValue` is a constant.
* Rounds are integers. `RoundsOrNil == 0..MaxRound \union {-1}` is the range of the injective
  `roundOf` on the sort `rnd`; a message's round fields are `rnd` indices.
* Messages and evidence are keyed by the messages' fields. The type field of a message is the
  variable it is in. `msgsPropose[r]` holds the PROPOSAL messages with round field `r`
  (`BenignRoundsInMessages` in `Init`, and every broadcast is at the sender's round), so the
  relation's round index is both.
* `evidencePrevote` is stored as the set of the senders of its messages of each round and id: the
  PREVOTE messages with one round and id differ only in `src`. `AmnesiaBy` counts these sets.
* `\E S \in SUBSET X` over a set of messages is the choice of a finite set (`TLA.FinSet`) of message
  keys, the sorts `propMsg` and `preMsg`, whose field projections reach every combination of field
  values; `S` is the set of the messages with the fields of its keys. -/
veil module TendermintAccountabilityConcrete

type proc
type procSet
type value
type rnd
-- Keys of PROPOSAL messages (round, src, proposal, validRound) and of PREVOTE and PRECOMMIT messages
-- (round, src, id), for choices of sets of messages.
type propMsg
type propMsgSet
type preMsg
type preMsgSet
instantiate ps : TLA.FinSet proc procSet
instantiate pms : TLA.FinSet propMsg propMsgSet
instantiate vms : TLA.FinSet preMsg preMsgSet
open TLA

-- step: { "PROPOSE", "PREVOTE", "PRECOMMIT", "DECIDED" }
enum stepKind = { PROPOSE, PREVOTE, PRECOMMIT, DECIDED }
-- action: the name of the last action, "Init" or one of the ten actions of Next.
enum actionLabel = { aInit, aInsertProposal, aUponProposalInPropose, aUponProposalInProposeAndPrevote,
  aUponQuorumOfPrevotesAny, aUponProposalInPrevoteOrCommitAndPrevote, aUponQuorumOfPrecommitsAny,
  aUponProposalInPrecommitNoDecision, aOnTimeoutPropose, aOnQuorumOfNilPrevotes, aOnRoundCatchup }

-- CONSTANTS Corr, Faulty, N, T, ValidValues, InvalidValues, MaxRound, Proposer
immutable individual Corr : procSet
immutable individual Faulty : procSet
immutable individual nN : Int
immutable individual tT : Int
immutable relation ValidValues : value → Bool
immutable relation InvalidValues : value → Bool
immutable individual MaxRound : Int
-- Proposer: Rounds -> AllProcs, read only at rounds in Rounds.
immutable function Proposer : Int → proc
-- NilValue == "None"
immutable individual NilValue : value
-- RoundsOrNil, through the index sort `rnd`.
immutable function roundOf : rnd → Int
-- The fields of the message keys.
immutable function propRound : propMsg → rnd
immutable function propSrc : propMsg → proc
immutable function propProposal : propMsg → value
immutable function propValidRound : propMsg → rnd
immutable function preRound : preMsg → rnd
immutable function preSrc : preMsg → proc
immutable function preId : preMsg → value
-- `\union` on sets of processes: `TLA.FinSet` has no union operation.
immutable function setUnion : procSet → procSet → procSet
-- `{m.src : m \in S /\ m.id = v}` for a set `S` of PREVOTE or PRECOMMIT message keys.
immutable function keySrcs : preMsgSet → value → procSet
-- AllProcs == Corr \union Faulty, the whole sort `proc`, as a set.
immutable individual AllProcs : procSet

-- VARIABLES round, step, decision, lockedValue, lockedRound, validValue, validRound: functions on
-- Corr; the Veil functions are total and keep their initial values outside Corr.
function round : proc → Int
function step : proc → stepKind
function decision : proc → value
function lockedValue : proc → value
function lockedRound : proc → Int
function validValue : proc → value
function validRound : proc → Int
-- msgsPropose[r] ∋ [type |-> "PROPOSAL", src |-> q, round |-> r, proposal |-> v, validRound |-> vr]:
-- `msgsPropose i q v j` with roundOf i = r, roundOf j = vr.
relation msgsPropose : rnd → proc → value → rnd → Bool
-- msgsPrevote[r] ∋ [type |-> "PREVOTE", src |-> q, round |-> r, id |-> v]: `msgsPrevote i q v`.
relation msgsPrevote : rnd → proc → value → Bool
relation msgsPrecommit : rnd → proc → value → Bool
-- evidencePropose, evidencePrecommit: sets of messages, keyed likewise by their round field.
relation evidencePropose : rnd → proc → value → rnd → Bool
-- evidencePrevote ∋ [type |-> "PREVOTE", src |-> q, round |-> r, id |-> v]: `FinSet.mem q
-- (evidencePrevote i v)` with roundOf i = r.
function evidencePrevote : rnd → value → procSet
relation evidencePrecommit : rnd → proc → value → Bool
-- VARIABLE action
individual actionTaken : actionLabel

#gen_state

prove_on_instantiation { procSet := Finset proc }

-- ASSUME(N = Cardinality(Corr \union Faulty))
assumption [N_card] nN = FinSet.card AllProcs

-- Not in the source's ASSUME; see PORTING_NOTES.md. The thresholds THRESHOLD2 == 2 * T + 1 ("a
-- quorum when having N > 3 * T") are those of N = 3 * T + 1: with N > 3 * T + 1 two quorums of
-- 2 * T + 1 need not share a correct process, and TLC finds an `Accountability` violation at N = 5,
-- T = 1 with one faulty process. Corr and Faulty are "the set of correct processes" and "the set of
-- Byzantine processes", disjoint in every upstream instance. Fewer than 2 * T + 1 processes are
-- faulty: the source's Synopsis.md states its theorem for `~FaultyQuorum`, "over two-thirds of
-- processes are faulty" being the case it excludes, and with N = 3 * T + 1 that is a quorum of
-- 2 * T + 1 faulty processes.
assumption [N_3T1] nN = 3 * tT + 1
assumption [Faulty_lt_quorum] FinSet.card Faulty < 2 * tT + 1
assumption [Corr_Faulty_disjoint] ∀ q : proc, ¬ (FinSet.mem q Corr ∧ FinSet.mem q Faulty)
-- MaxRound is a round number, so Rounds == 0..MaxRound holds the initial round 0.
assumption [MaxRound_nonneg] 0 ≤ MaxRound

-- The encoding: `proc` is AllProcs, `value` is ValuesOrNil with NilValue outside Values, and `rnd`
-- indexes RoundsOrNil == -1..MaxRound one to one.
assumption [AllProcs_all] ∀ q : proc, FinSet.mem q AllProcs
assumption [proc_Corr_or_Faulty] ∀ q : proc, FinSet.mem q Corr ∨ FinSet.mem q Faulty
assumption [value_ValuesOrNil] ∀ v : value, ValidValues v ∨ InvalidValues v ∨ v = NilValue
assumption [NilValue_not_value] ¬ ValidValues NilValue ∧ ¬ InvalidValues NilValue
assumption [roundOf_range] ∀ i : rnd, -1 ≤ roundOf i ∧ roundOf i ≤ MaxRound
assumption [roundOf_onto] ∀ r : Int, -1 ≤ r → r ≤ MaxRound → ∃ i : rnd, roundOf i = r
assumption [roundOf_injective] ∀ i j : rnd, roundOf i = roundOf j → i = j
-- Every combination of fields is the fields of some message key.
assumption [propMsg_onto] ∀ (i : rnd) (q : proc) (v : value) (j : rnd),
  ∃ x : propMsg, propRound x = i ∧ propSrc x = q ∧ propProposal x = v ∧ propValidRound x = j
assumption [preMsg_onto] ∀ (i : rnd) (q : proc) (v : value),
  ∃ x : preMsg, preRound x = i ∧ preSrc x = q ∧ preId x = v

-- TLA+ finite sets of processes: extensionality and the members of `\cap` (`TLA.LawfulFinSet`) and
-- of `\union`, and the cardinality laws that `TLA.LawfulTSet` states for TLA+'s finite sets.
assumption [set_extensional] ∀ (a b : procSet), (∀ x : proc, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_empty] ∀ x : proc, ¬ FinSet.mem x (FinSet.empty : procSet)
assumption [set_inter] ∀ (x : proc) (a b : procSet), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_union] ∀ (x : proc) (a b : procSet), FinSet.mem x (setUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : procSet, 0 ≤ FinSet.card s
assumption [set_card_zero] ∀ s : procSet, FinSet.card s = 0 ↔ ∀ x : proc, ¬ FinSet.mem x s
assumption [set_card_union] ∀ (a b : procSet),
  FinSet.card (setUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_subset] ∀ (a b : procSet),
  (∀ x : proc, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b
-- The definition of `keySrcs`.
assumption [keySrcs_mem] ∀ (q : proc) (s : preMsgSet) (v : value),
  FinSet.mem q (keySrcs s v) ↔ ∃ x : preMsg, FinSet.mem x s ∧ preSrc x = q ∧ preId x = v

-- Init
after_init {
  -- round = [p \in Corr |-> 0], step = [p \in Corr |-> "PROPOSE"], decision, lockedValue and
  -- validValue = [p \in Corr |-> NilValue], lockedRound and validRound = [p \in Corr |-> NilRound]
  round P := (0 : Int)
  step P := PROPOSE
  decision P := NilValue
  lockedValue P := NilValue
  lockedRound P := (-1 : Int)
  validValue P := NilValue
  validRound P := (-1 : Int)
  -- msgsPropose \in [Rounds -> SUBSET AllFaultyProposals] /\ BenignRoundsInMessages(msgsPropose):
  -- the set of the injected proposals, each from Faulty, at a round in Rounds, with a proposal in
  -- Values and a validRound in RoundsOrNil.
  let fp : propMsgSet :| ∀ x : propMsg, FinSet.mem x fp →
    roundOf (propRound x) ≥ 0 ∧ FinSet.mem (propSrc x) Faulty ∧
      (ValidValues (propProposal x) ∨ InvalidValues (propProposal x))
  msgsPropose I Q V J := if ∃ x : propMsg, FinSet.mem x fp ∧ propRound x = I ∧ propSrc x = Q ∧
    propProposal x = V ∧ propValidRound x = J then true else false
  -- msgsPrevote \in [Rounds -> SUBSET AllFaultyPrevotes] /\ BenignRoundsInMessages(msgsPrevote)
  let fpv : preMsgSet :| ∀ x : preMsg, FinSet.mem x fpv →
    roundOf (preRound x) ≥ 0 ∧ FinSet.mem (preSrc x) Faulty ∧
      (ValidValues (preId x) ∨ InvalidValues (preId x))
  msgsPrevote I Q V := if ∃ x : preMsg, FinSet.mem x fpv ∧ preRound x = I ∧ preSrc x = Q ∧
    preId x = V then true else false
  -- msgsPrecommit \in [Rounds -> SUBSET AllFaultyPrecommits] /\ BenignRoundsInMessages(msgsPrecommit)
  let fpc : preMsgSet :| ∀ x : preMsg, FinSet.mem x fpc →
    roundOf (preRound x) ≥ 0 ∧ FinSet.mem (preSrc x) Faulty ∧
      (ValidValues (preId x) ∨ InvalidValues (preId x))
  msgsPrecommit I Q V := if ∃ x : preMsg, FinSet.mem x fpc ∧ preRound x = I ∧ preSrc x = Q ∧
    preId x = V then true else false
  -- evidencePropose = {}, evidencePrevote = {}, evidencePrecommit = {}
  evidencePropose I Q V J := false
  evidencePrevote I V := FinSet.empty
  evidencePrecommit I Q V := false
  -- action = "Init"
  actionTaken := aInit
}

-- Next == \E p \in Corr: InsertProposal(p) \/ ... \/ OnRoundCatchup(p): one action per disjunct, each
-- with the parameter p and the guard p \in Corr.

-- lines 14-19
-- InsertProposal(p) ==
--   LET r == round[p] IN
--   /\ p = Proposer[r]
--   /\ step[p] = "PROPOSE"
--   /\ \A m \in msgsPropose[r]: m.src /= p
--   /\ \E v \in ValidValues:
--       LET proposal == IF validValue[p] /= NilValue THEN validValue[p] ELSE v
--       IN BroadcastProposal(p, round[p], proposal, validRound[p])
--   /\ UNCHANGED <<...>>
--   /\ action' = "InsertProposal"
action InsertProposal (p : proc) {
  require FinSet.mem p Corr
  -- LET r == round[p]: its index i.
  let i : rnd :| roundOf i = round p
  require p = Proposer (round p)
  require step p = PROPOSE
  require ∀ (v : value) (j : rnd), ¬ msgsPropose i p v j
  let v : value :| ValidValues v
  let proposal := if validValue p ≠ NilValue then validValue p else v
  -- validRound[p], a field of the message: its index.
  let j : rnd :| roundOf j = validRound p
  msgsPropose i p proposal j := true
  actionTaken := aInsertProposal
}

-- lines 22-27
-- UponProposalInPropose(p) ==
--   \E v \in Values:
--     /\ step[p] = "PROPOSE"
--     /\ LET msg == [type |-> "PROPOSAL", src |-> Proposer[round[p]], round |-> round[p],
--                    proposal |-> v, validRound |-> NilRound] IN
--       /\ msg \in msgsPropose[round[p]]
--       /\ evidencePropose' = {msg} \union evidencePropose
--     /\ LET mid == IF IsValid(v) /\ (lockedRound[p] = NilRound \/ lockedValue[p] = v)
--                   THEN Id(v) ELSE NilValue
--        IN BroadcastPrevote(p, round[p], mid)
--     /\ step' = [step EXCEPT ![p] = "PREVOTE"]
--     /\ UNCHANGED <<...>>
--     /\ action' = "UponProposalInPropose"
action UponProposalInPropose (p : proc) {
  require FinSet.mem p Corr
  let i : rnd :| roundOf i = round p
  let nilRound : rnd :| roundOf nilRound = -1
  let v : value :| (ValidValues v ∨ InvalidValues v) ∧ step p = PROPOSE ∧
    msgsPropose i (Proposer (round p)) v nilRound
  evidencePropose i (Proposer (round p)) v nilRound := true
  let mid := if ValidValues v ∧ (lockedRound p = -1 ∨ lockedValue p = v) then v else NilValue
  msgsPrevote i p mid := true
  step p := PREVOTE
  actionTaken := aUponProposalInPropose
}

-- lines 28-33
-- UponProposalInProposeAndPrevote(p) ==
--   \E v \in Values, vr \in Rounds:
--     /\ step[p] = "PROPOSE" /\ 0 <= vr /\ vr < round[p]
--     /\ LET msg == [type |-> "PROPOSAL", src |-> Proposer[round[p]], round |-> round[p],
--                    proposal |-> v, validRound |-> vr] IN
--        /\ msg \in msgsPropose[round[p]]
--        /\ LET PV == { m \in msgsPrevote[vr]: m.id = Id(v) } IN
--           /\ Cardinality(PV) >= THRESHOLD2
--           /\ evidencePropose' = {msg} \union evidencePropose
--           /\ evidencePrevote' = PV \union evidencePrevote
--     /\ LET mid == IF IsValid(v) /\ (lockedRound[p] <= vr \/ lockedValue[p] = v)
--                   THEN Id(v) ELSE NilValue
--        IN BroadcastPrevote(p, round[p], mid)
--     /\ step' = [step EXCEPT ![p] = "PREVOTE"]
--     /\ UNCHANGED <<...>>
--     /\ action' = "UponProposalInProposeAndPrevote"
-- The messages of PV have round vr and id v and differ in their src, so Cardinality(PV) is the
-- number of their senders, the set `pvSrcs`.
action UponProposalInProposeAndPrevote (p : proc) {
  require FinSet.mem p Corr
  let i : rnd :| roundOf i = round p
  let vrI : rnd :| roundOf vrI ≥ 0 ∧ step p = PROPOSE ∧ 0 ≤ roundOf vrI ∧ roundOf vrI < round p
  let v : value :| (ValidValues v ∨ InvalidValues v) ∧ msgsPropose i (Proposer (round p)) v vrI
  let pvSrcs : procSet :| ∀ q : proc, FinSet.mem q pvSrcs ↔ msgsPrevote vrI q v
  require FinSet.card pvSrcs ≥ 2 * tT + 1
  evidencePropose i (Proposer (round p)) v vrI := true
  -- PV's messages have round vr and id v, and their senders are pvSrcs.
  evidencePrevote vrI v := setUnion (evidencePrevote vrI v) pvSrcs
  let mid := if ValidValues v ∧ (lockedRound p ≤ roundOf vrI ∨ lockedValue p = v) then v else NilValue
  msgsPrevote i p mid := true
  step p := PREVOTE
  actionTaken := aUponProposalInProposeAndPrevote
}

-- lines 34-35 + lines 61-64 (onTimeoutPrevote)
-- UponQuorumOfPrevotesAny(p) ==
--   /\ step[p] = "PREVOTE"
--   /\ \E MyEvidence \in SUBSET msgsPrevote[round[p]]:
--       LET Voters == { m.src: m \in MyEvidence } IN
--       /\ Cardinality(Voters) >= THRESHOLD2
--       /\ evidencePrevote' = MyEvidence \union evidencePrevote
--       /\ BroadcastPrecommit(p, round[p], NilValue)
--       /\ step' = [step EXCEPT ![p] = "PRECOMMIT"]
--       /\ UNCHANGED <<...>>
--       /\ action' = "UponQuorumOfPrevotesAny"
action UponQuorumOfPrevotesAny (p : proc) {
  require FinSet.mem p Corr
  let i : rnd :| roundOf i = round p
  require step p = PREVOTE
  -- MyEvidence: the messages with the fields of the keys in `ev`.
  let ev : preMsgSet :| ∀ x : preMsg, FinSet.mem x ev → preRound x = i ∧ msgsPrevote i (preSrc x) (preId x)
  let voters : procSet :| ∀ q : proc, FinSet.mem q voters ↔ ∃ x : preMsg, FinSet.mem x ev ∧ preSrc x = q
  assume FinSet.card voters ≥ 2 * tT + 1
  -- MyEvidence's messages have round round[p]; those with id V are sent by `keySrcs ev V`.
  evidencePrevote I V := if I = i then setUnion (evidencePrevote I V) (keySrcs ev V)
    else evidencePrevote I V
  msgsPrecommit i p NilValue := true
  step p := PRECOMMIT
  actionTaken := aUponQuorumOfPrevotesAny
}

-- lines 36-46
-- UponProposalInPrevoteOrCommitAndPrevote(p) ==
--   \E v \in ValidValues, vr \in RoundsOrNil:
--     /\ step[p] \in {"PREVOTE", "PRECOMMIT"}
--     /\ LET msg == [type |-> "PROPOSAL", src |-> Proposer[round[p]], round |-> round[p],
--                    proposal |-> v, validRound |-> vr] IN
--         /\ msg \in msgsPropose[round[p]]
--         /\ LET PV == { m \in msgsPrevote[round[p]]: m.id = Id(v) } IN
--           /\ Cardinality(PV) >= THRESHOLD2
--           /\ evidencePrevote' = PV \union evidencePrevote
--           /\ evidencePropose' = {msg} \union evidencePropose
--     /\  IF step[p] = "PREVOTE"
--         THEN /\ lockedValue' = [lockedValue EXCEPT ![p] = v]
--              /\ lockedRound' = [lockedRound EXCEPT ![p] = round[p]]
--              /\ BroadcastPrecommit(p, round[p], Id(v))
--              /\ step' = [step EXCEPT ![p] = "PRECOMMIT"]
--         ELSE UNCHANGED <<lockedValue, lockedRound, msgsPrecommit, step>>
--     /\ validValue' = [validValue EXCEPT ![p] = v]
--     /\ validRound' = [validRound EXCEPT ![p] = round[p]]
--     /\ UNCHANGED <<round, decision, msgsPropose, msgsPrevote, evidencePrecommit>>
--     /\ action' = "UponProposalInPrevoteOrCommitAndPrevote"
action UponProposalInPrevoteOrCommitAndPrevote (p : proc) {
  require FinSet.mem p Corr
  let i : rnd :| roundOf i = round p
  let v : value :| ValidValues v
  let vrI : rnd :| (step p = PREVOTE ∨ step p = PRECOMMIT) ∧ msgsPropose i (Proposer (round p)) v vrI
  let pvSrcs : procSet :| ∀ q : proc, FinSet.mem q pvSrcs ↔ msgsPrevote i q v
  require FinSet.card pvSrcs ≥ 2 * tT + 1
  evidencePrevote i v := setUnion (evidencePrevote i v) pvSrcs
  evidencePropose i (Proposer (round p)) v vrI := true
  if step p = PREVOTE then
    lockedValue p := v
    lockedRound p := round p
    msgsPrecommit i p v := true
    step p := PRECOMMIT
  validValue p := v
  validRound p := round p
  actionTaken := aUponProposalInPrevoteOrCommitAndPrevote
}

-- lines 47-48 + 65-67 (onTimeoutPrecommit)
-- UponQuorumOfPrecommitsAny(p) ==
--   /\ \E MyEvidence \in SUBSET msgsPrecommit[round[p]]:
--       LET Committers == { m.src: m \in MyEvidence } IN
--       /\ Cardinality(Committers) >= THRESHOLD2
--       /\ evidencePrecommit' = MyEvidence \union evidencePrecommit
--       /\ round[p] + 1 \in Rounds
--       /\ StartRound(p, round[p] + 1)
--       /\ UNCHANGED <<...>>
--       /\ action' = "UponQuorumOfPrecommitsAny"
-- StartRound(p, r) ==
--    /\ step[p] /= "DECIDED"
--    /\ round' = [round EXCEPT ![p] = r]
--    /\ step' = [step EXCEPT ![p] = "PROPOSE"]
action UponQuorumOfPrecommitsAny (p : proc) {
  require FinSet.mem p Corr
  let i : rnd :| roundOf i = round p
  let ev : preMsgSet :| ∀ x : preMsg, FinSet.mem x ev → preRound x = i ∧ msgsPrecommit i (preSrc x) (preId x)
  let committers : procSet :| ∀ q : proc, FinSet.mem q committers ↔ ∃ x : preMsg, FinSet.mem x ev ∧ preSrc x = q
  assume FinSet.card committers ≥ 2 * tT + 1
  -- round[p] + 1 \in Rounds
  assume 0 ≤ round p + 1 ∧ round p + 1 ≤ MaxRound
  assume step p ≠ DECIDED
  evidencePrecommit I Q V := if evidencePrecommit I Q V ∨
    (∃ x : preMsg, FinSet.mem x ev ∧ preRound x = I ∧ preSrc x = Q ∧ preId x = V) then true else false
  round p := round p + 1
  step p := PROPOSE
  actionTaken := aUponQuorumOfPrecommitsAny
}

-- lines 49-54
-- UponProposalInPrecommitNoDecision(p) ==
--   /\ decision[p] = NilValue
--   /\ \E v \in ValidValues, r \in Rounds, vr \in RoundsOrNil:
--     /\ LET msg == [type |-> "PROPOSAL", src |-> Proposer[r], round |-> r,
--                    proposal |-> v, validRound |-> vr] IN
--      /\ msg \in msgsPropose[r]
--      /\ LET PV == { m \in msgsPrecommit[r]: m.id = Id(v) } IN
--        /\ Cardinality(PV) >= THRESHOLD2
--        /\ evidencePrecommit' = PV \union evidencePrecommit
--        /\ evidencePropose' = evidencePropose \union { msg }
--        /\ decision' = [decision EXCEPT ![p] = v]
--        /\ step' = [step EXCEPT ![p] = "DECIDED"]
--        /\ UNCHANGED <<...>>
--        /\ action' = "UponProposalInPrecommitNoDecision"
action UponProposalInPrecommitNoDecision (p : proc) {
  require FinSet.mem p Corr
  require decision p = NilValue
  let v : value :| ValidValues v
  let rI : rnd :| roundOf rI ≥ 0
  let vrI : rnd :| msgsPropose rI (Proposer (roundOf rI)) v vrI
  let pvSrcs : procSet :| ∀ q : proc, FinSet.mem q pvSrcs ↔ msgsPrecommit rI q v
  assume FinSet.card pvSrcs ≥ 2 * tT + 1
  evidencePrecommit I Q V := if evidencePrecommit I Q V ∨ (I = rI ∧ V = v ∧ msgsPrecommit rI Q v)
    then true else false
  evidencePropose rI (Proposer (roundOf rI)) v vrI := true
  decision p := v
  step p := DECIDED
  actionTaken := aUponProposalInPrecommitNoDecision
}

-- lines 20-21 + 57-60
-- OnTimeoutPropose(p) ==
--   /\ step[p] = "PROPOSE"
--   /\ p /= Proposer[round[p]]
--   /\ BroadcastPrevote(p, round[p], NilValue)
--   /\ step' = [step EXCEPT ![p] = "PREVOTE"]
--   /\ UNCHANGED <<...>>
--   /\ action' = "OnTimeoutPropose"
action OnTimeoutPropose (p : proc) {
  require FinSet.mem p Corr
  require step p = PROPOSE
  require p ≠ Proposer (round p)
  let i : rnd :| roundOf i = round p
  msgsPrevote i p NilValue := true
  step p := PREVOTE
  actionTaken := aOnTimeoutPropose
}

-- lines 44-46
-- OnQuorumOfNilPrevotes(p) ==
--   /\ step[p] = "PREVOTE"
--   /\ LET PV == { m \in msgsPrevote[round[p]]: m.id = Id(NilValue) } IN
--     /\ Cardinality(PV) >= THRESHOLD2
--     /\ evidencePrevote' = PV \union evidencePrevote
--     /\ BroadcastPrecommit(p, round[p], Id(NilValue))
--     /\ step' = [step EXCEPT ![p] = "PRECOMMIT"]
--     /\ UNCHANGED <<...>>
--     /\ action' = "OnQuorumOfNilPrevotes"
action OnQuorumOfNilPrevotes (p : proc) {
  require FinSet.mem p Corr
  require step p = PREVOTE
  let i : rnd :| roundOf i = round p
  let pvSrcs : procSet :| ∀ q : proc, FinSet.mem q pvSrcs ↔ msgsPrevote i q NilValue
  require FinSet.card pvSrcs ≥ 2 * tT + 1
  evidencePrevote i NilValue := setUnion (evidencePrevote i NilValue) pvSrcs
  msgsPrecommit i p NilValue := true
  step p := PRECOMMIT
  actionTaken := aOnQuorumOfNilPrevotes
}

-- lines 55-56
-- OnRoundCatchup(p) ==
--   \E r \in {rr \in Rounds: rr > round[p]}:
--     \E EvPropose \in SUBSET msgsPropose[r],
--           EvPrevote \in SUBSET msgsPrevote[r],
--           EvPrecommit \in SUBSET msgsPrecommit[r]:
--         LET Src(E) == { m.src: m \in E } IN
--         LET Faster == Src(EvPropose) \union Src(EvPrevote) \union Src(EvPrecommit) IN
--         /\ Cardinality(Faster) >= THRESHOLD1
--         /\ evidencePropose' = EvPropose \union evidencePropose
--         /\ evidencePrevote' = EvPrevote \union evidencePrevote
--         /\ evidencePrecommit' = EvPrecommit \union evidencePrecommit
--         /\ StartRound(p, r)
--         /\ UNCHANGED <<...>>
--         /\ action' = "OnRoundCatchup"
action OnRoundCatchup (p : proc) {
  require FinSet.mem p Corr
  let rI : rnd :| roundOf rI ≥ 0 ∧ roundOf rI > round p
  let evPropose : propMsgSet :| ∀ x : propMsg, FinSet.mem x evPropose →
    propRound x = rI ∧ msgsPropose rI (propSrc x) (propProposal x) (propValidRound x)
  let evPrevote : preMsgSet :| ∀ x : preMsg, FinSet.mem x evPrevote →
    preRound x = rI ∧ msgsPrevote rI (preSrc x) (preId x)
  let evPrecommit : preMsgSet :| ∀ x : preMsg, FinSet.mem x evPrecommit →
    preRound x = rI ∧ msgsPrecommit rI (preSrc x) (preId x)
  let faster : procSet :| ∀ q : proc, FinSet.mem q faster ↔
    (∃ x : propMsg, FinSet.mem x evPropose ∧ propSrc x = q) ∨
    (∃ x : preMsg, FinSet.mem x evPrevote ∧ preSrc x = q) ∨
    (∃ x : preMsg, FinSet.mem x evPrecommit ∧ preSrc x = q)
  assume FinSet.card faster ≥ tT + 1
  assume step p ≠ DECIDED
  evidencePropose I Q V J := if evidencePropose I Q V J ∨
    (∃ x : propMsg, FinSet.mem x evPropose ∧ propRound x = I ∧ propSrc x = Q ∧ propProposal x = V ∧
      propValidRound x = J) then true else false
  evidencePrevote I V := if I = rI then setUnion (evidencePrevote I V) (keySrcs evPrevote V)
    else evidencePrevote I V
  evidencePrecommit I Q V := if evidencePrecommit I Q V ∨
    (∃ x : preMsg, FinSet.mem x evPrecommit ∧ preRound x = I ∧ preSrc x = Q ∧ preId x = V) then true else false
  round p := roundOf rI
  step p := PROPOSE
  actionTaken := aOnRoundCatchup
}

-- EquivocationBy(p) ==
--     LET EquivocationIn(S) ==
--             \E m1, m2 \in S: m1 /= m2 /\ m1.src = p /\ m2.src = p /\ m1.round = m2.round
--                              /\ m1.type = m2.type
--     IN EquivocationIn(evidencePropose) \/ EquivocationIn(evidencePrevote)
--        \/ EquivocationIn(evidencePrecommit)
-- Within one evidence set every message has the same type; two messages with the same src and
-- round differ exactly when their other fields differ.
ghost relation EquivocationBy (p : proc) :=
  (∃ (i : rnd) (v1 v2 : value) (j1 j2 : rnd), evidencePropose i p v1 j1 ∧ evidencePropose i p v2 j2 ∧
    (v1 ≠ v2 ∨ j1 ≠ j2)) ∨
  (∃ (i : rnd) (v1 v2 : value), FinSet.mem p (evidencePrevote i v1) ∧ FinSet.mem p (evidencePrevote i v2) ∧
    v1 ≠ v2) ∨
  (∃ (i : rnd) (v1 v2 : value), evidencePrecommit i p v1 ∧ evidencePrecommit i p v2 ∧ v1 ≠ v2)

-- AmnesiaBy(p) ==
--     \E r1, r2 \in Rounds:
--       /\ r1 < r2
--       /\ \E v1, v2 \in ValidValues:
--         /\ v1 /= v2
--         /\ [type |-> "PRECOMMIT", src |-> p, round |-> r1, id |-> Id(v1)] \in evidencePrecommit
--         /\ [type |-> "PREVOTE", src |-> p, round |-> r2, id |-> Id(v2)] \in evidencePrevote
--         /\ \A r \in { rnd \in Rounds: r1 <= rnd /\ rnd < r2 }:
--             LET prevotes == { m \in evidencePrevote: m.round = r /\ m.id = Id(v2) }
--             IN Cardinality(prevotes) < THRESHOLD2
-- `prevotes` is a set of PREVOTE messages of one round and id, which differ only in their src, so
-- its cardinality is that of its senders, the set `evidencePrevote j v2`.
ghost relation AmnesiaBy (p : proc) :=
  ∃ (i1 i2 : rnd), roundOf i1 ≥ 0 ∧ roundOf i2 ≥ 0 ∧ roundOf i1 < roundOf i2 ∧
    ∃ (v1 v2 : value), ValidValues v1 ∧ ValidValues v2 ∧ v1 ≠ v2 ∧
      evidencePrecommit i1 p v1 ∧ FinSet.mem p (evidencePrevote i2 v2) ∧
      ∀ (j : rnd), roundOf j ≥ 0 → roundOf i1 ≤ roundOf j → roundOf j < roundOf i2 →
        FinSet.card (evidencePrevote j v2) < 2 * tT + 1

-- Agreement ==
--   \A p, q \in Corr:
--     \/ decision[p] = NilValue
--     \/ decision[q] = NilValue
--     \/ decision[p] = decision[q]
-- Not a property of this package: with up to 2 * T faulty processes it can fail.
ghost relation Agreement :=
  ∀ (p q : proc), FinSet.mem p Corr → FinSet.mem q Corr →
    decision p = NilValue ∨ decision q = NilValue ∨ decision p = decision q

-- Validity ==
--     \A p \in Corr: decision[p] \in ValidValues \union {NilValue}
safety [Validity] ∀ (p : proc), FinSet.mem p Corr → ValidValues (decision p) ∨ decision p = NilValue

-- Accountability ==
--     \/ Agreement
--     \/ \E Detectable \in SUBSET Faulty:
--         /\ Cardinality(Detectable) >= THRESHOLD1
--         /\ \A p \in Detectable: EquivocationBy(p) \/ AmnesiaBy(p)
safety [Accountability]
  Agreement ∨
    ∃ (d : procSet), (∀ q : proc, FinSet.mem q d → FinSet.mem q Faulty) ∧
      FinSet.card d ≥ tT + 1 ∧ ∀ q : proc, FinSet.mem q d → EquivocationBy q ∨ AmnesiaBy q

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TendermintAccountabilityConcrete
