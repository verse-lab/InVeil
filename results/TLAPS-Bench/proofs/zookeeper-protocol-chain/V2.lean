import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Original

open Zab
veil module ZooKeeper_v2

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- `veil module` resets `maxRecDepth` to 1024, which the initializer for a
-- state this wide exceeds; raise it again inside the module.
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
-- The quantified quorum update exceeds the compact WP simp step limit.
set_option veil.experimental.wpCompact false

type server
-- Abstract sort for the value of a `txn.ackSid` field.
type serverSet
-- `DOMAIN epochLeader = 1..MAXEPOCH`, through `epochIdx` (a bijection onto
-- `1..MAXEPOCH`).
type epoch
type txn
type message
-- TLA+ sequences of transactions and of messages: `TLA.TSeq` (`tq`, `mq`) below.
type txnSeq
type msgSeq
type proposal
type proposalSet
type summarySet

enum ServerState = {LOOKING, FOLLOWING, LEADING}
enum ZabState = {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}

immutable function makeTxn : Zxid → Int → serverSet → Int → txn
immutable function txnZxid : txn → Zxid
immutable function txnValue : txn → Int
immutable function txnAckSid : txn → serverSet
immutable function txnEpoch : txn → Int

immutable function makeMessage : MsgType → Int → Zxid → Int → txnSeq → message
immutable function messageType : message → MsgType
immutable function messageEpoch : message → Int
immutable function messageZxid : message → Zxid
immutable function messageData : message → Int
immutable function messageHistory : message → txnSeq

immutable function makeProposal : server → Int → Zxid → Int → proposal
immutable function proposalSource : proposal → server
immutable function proposalEpoch : proposal → Int
immutable function proposalZxid : proposal → Zxid
immutable function proposalData : proposal → Int
instantiate ps : TLA.FinSet proposal proposalSet
immutable individual bootstrapProposalLog : proposalSet
immutable function appendTxnProposals : proposalSet → server → Int → txnSeq → proposalSet

immutable individual MAXEPOCH : Int
-- `LeaderProcessRequest`'s `request_value == CHOOSE v : TRUE`: a single
-- unspecified value, fixed for the whole behaviour.
immutable individual RequestValue : Int

/-! `serverSet` is a sort of TLA+ finite sets of servers, `TLA.FinSet`
(`VeilRefinement/TLA/FinSet.lean`): membership, `{}`, `S \union {x}`,
`S \ {x}` and `Cardinality` (the operations; their laws are the assumptions
below), plus the constant `Server`.  This is what lets `txn.ackSid` be a
*value* stored inside a history entry. Hand proofs see `serverSet` as
`Finset server` (`prove_on_instantiation` below); SMT sees the sort, the
operations and the assumptions. -/
instantiate ss : TLA.FinSet server serverSet
immutable individual allServers : serverSet
-- The server `connectInfo i` / `leaderOracle` hold while their validity bit
-- is false (`NullPoint`), so that `NullPoint` is one value as in TLA+.
immutable individual nullServer : server
-- `1..MAXEPOCH`: `epochIdx` is a bijection from `epoch` onto `1..MAXEPOCH`.
immutable function epochIdx : epoch → Int

/-! Histories and message queues are TLA+ sequences, `TLA.TSeq`
(`VeilRefinement/TLA/Sequences.lean`): 1-based, reads outside a sequence's
domain unspecified. Hand proofs see `txnSeq` as `List txn` and `msgSeq` as
`List message` (`prove_on_instantiation` below); SMT sees the sorts and the sequence assumptions below. -/
instantiate tq : TLA.TSeq txn txnSeq
instantiate mq : TLA.TSeq message msgSeq
open TLA
immutable function lastZxidOfHistory : txnSeq → Zxid
immutable function seqUpdate : txnSeq → Int → txn → txnSeq
immutable function seqInitAck : txnSeq → server → txnSeq
immutable function seqAddAck : txnSeq → Int → server → txnSeq
immutable function seqContainsTxn : txnSeq → Zxid → Int → Bool
immutable function zxidToIndex : txnSeq → Zxid → Int
immutable function acksidBoundary : txnSeq → Zxid → Int
immutable function lastAckIndexFromFollower : txnSeq → server → Int
immutable function countIndex : serverSet → server → Int
immutable function countAt : serverSet → Int → server

-- CHOOSE keys the entire candidate set, including the two summary fields
-- accompanying each server. Only the chosen server is ever observed.
immutable relation summaryMem : summarySet → server → Int → Zxid → Bool
immutable individual summaryEmpty : summarySet
immutable function summaryInsert : summarySet → server → Int → Zxid → summarySet
immutable function summaryUpsert : summarySet → server → Int → Zxid → summarySet
immutable function summaryMaxima : summarySet → summarySet
immutable function chooseSummarySid : summarySet → server

function state : server → ServerState
function zabState : server → ZabState
function acceptedEpoch : server → Int
function currentEpoch : server → Int
function history : server → txnSeq
function lastCommittedIndex : server → Int
function lastCommittedZxid : server → Zxid

function learnerSet : server → serverSet
/-! `cepochRecv[i]`, `ackeRecv[i]` and `ackldRecv[i]` are TLA+ sets of
records keyed by `sid`; every update in `ZabModel.tla` keeps `sid` unique, so
they are stored here as per-`sid` columns. -/
function cepochRecvSet : server → serverSet
relation cepochRecvConnected : server → server → Bool
function cepochRecvEpoch : server → server → Int
function ackeRecvSet : server → serverSet
relation ackeRecvConnected : server → server → Bool
function ackeRecvPeerLastEpoch : server → server → Int
-- The set of current ACKEPOCH summaries, updated with the receiver's rows.
function ackeRecvSummary : server → summarySet
function ackeRecvPeerHistory : server → server → txnSeq
function ackldRecvSet : server → serverSet
relation ackldRecvConnected : server → server → Bool
function sendCounter : server → Int

-- `connectInfo[i]`; `connectInfoValid i = false` represents `NullPoint`, and
-- then `connectInfo i = nullServer` (likewise `leaderOracle`).
function connectInfo : server → server
relation connectInfoValid : server → Bool
individual leaderOracle : server
individual leaderOracleValid : Bool

-- `msgs[src][dst]`, a FIFO channel.
function msgs : server → server → msgSeq

-- `epochLeader[epochIdx e]` as a relation on `(e, server)`.
relation epochLeader : epoch → server → Bool
-- `proposalMsgsLog`, a set of `[source, epoch, zxid, data]` records.
individual proposalMsgsLog : proposalSet

/-! ## Ghost state (history only; no guard reads it) -/
-- Term order: a stamp per `SwitchToLeader`.
individual tclock : Int
function tstamp : server → Int
-- The cepoch set and epochs frozen when a leader computes its epoch.
function compSet : server → serverSet
function compEp : server → server → Int
-- Per established epoch: leader, stamp, ackepoch quorum, frozen cepoch data,
-- initial history and the epoch of the chosen peer history.
relation est : Int → Bool
function estLeader : Int → server
function estStamp : Int → Int
function estAck : Int → serverSet
function estComp : Int → serverSet
function estCompEp : Int → server → Int
function estHist : Int → txnSeq
function estParent : Int → Int
-- `acked s e z v`: server `s` accepted the entry `(z, v)` into its history in epoch `e`.
relation acked : server → Int → Zxid → Int → Bool
-- Certification of each server's committed prefix: epoch and quorum.
function certEpoch : server → Int
function certQ : server → serverSet
-- `(zxid, value)` pairs carried by some proposal in `proposalMsgsLog`.
relation logged : Zxid → Int → Bool

#gen_state

prove_on_instantiation { txnSeq := List txn, msgSeq := List message, serverSet := Finset server }

assumption [txn_fields] ∀ x0 x1 x2 x3,
  txnZxid (makeTxn x0 x1 x2 x3) = x0 ∧
  txnValue (makeTxn x0 x1 x2 x3) = x1 ∧
  txnAckSid (makeTxn x0 x1 x2 x3) = x2 ∧
  txnEpoch (makeTxn x0 x1 x2 x3) = x3
assumption [txn_eta] ∀ r, makeTxn (txnZxid r) (txnValue r) (txnAckSid r) (txnEpoch r) = r

assumption [message_fields] ∀ x0 x1 x2 x3 x4,
  messageType (makeMessage x0 x1 x2 x3 x4) = x0 ∧
  messageEpoch (makeMessage x0 x1 x2 x3 x4) = x1 ∧
  messageZxid (makeMessage x0 x1 x2 x3 x4) = x2 ∧
  messageData (makeMessage x0 x1 x2 x3 x4) = x3 ∧
  messageHistory (makeMessage x0 x1 x2 x3 x4) = x4
assumption [message_eta] ∀ r, makeMessage (messageType r) (messageEpoch r) (messageZxid r) (messageData r) (messageHistory r) = r

assumption [proposal_fields] ∀ x0 x1 x2 x3,
  proposalSource (makeProposal x0 x1 x2 x3) = x0 ∧
  proposalEpoch (makeProposal x0 x1 x2 x3) = x1 ∧
  proposalZxid (makeProposal x0 x1 x2 x3) = x2 ∧
  proposalData (makeProposal x0 x1 x2 x3) = x3
assumption [proposal_eta] ∀ r, makeProposal (proposalSource r) (proposalEpoch r) (proposalZxid r) (proposalData r) = r

theory ghost relation txnEqual (a b : txn) :=
  (zxidEqual (txnZxid a) (txnZxid b) && (txnValue a == txnValue b))

theory ghost relation txnZxidEqual (t : txn) (z : Zxid) := zxidEqual (txnZxid t) z

-- `ZabModel!MaxEpochNat == MAXEPOCH \in Nat \ {0}`.
assumption [maxEpochNat] MAXEPOCH ≥ 1
assumption [emptySetDef] ∀ (N : server), ¬ FinSet.mem N (FinSet.empty : serverSet)
assumption [allServersDef] ∀ (N : server), FinSet.mem N allServers
assumption [setAddDef] ∀ (S : serverSet) (X N : server),
  FinSet.mem N (FinSet.insert X S) ↔ (N = X ∨ FinSet.mem N S)
assumption [setRemoveDef] ∀ (S : serverSet) (X N : server),
  FinSet.mem N (FinSet.remove X S) ↔ N ≠ X ∧ FinSet.mem N S
assumption [epochIdxRange] ∀ (E : epoch), 1 ≤ epochIdx E ∧ epochIdx E ≤ MAXEPOCH
assumption [epochIdxInjective] ∀ (E F : epoch), epochIdx E = epochIdx F → E = F
assumption [epochIdxOnto] ∀ k : Int, 1 ≤ k → k ≤ MAXEPOCH → ∃ (E : epoch), epochIdx E = k

assumption [set_extensional] ∀ (a b : serverSet), (∀ x : server, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [seq_length_nonneg] ∀ (s : txnSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : txnSeq) = 0
assumption [seq_extensional] ∀ (s t : txnSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : txnSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : txnSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : txnSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_update_length] ∀ s i x, TSeq.len (seqUpdate s i x) = TSeq.len s
assumption [seq_update_entry] ∀ s i x (j : Int), 1 ≤ j → j ≤ TSeq.len s →
  TSeq.nth (seqUpdate s i x) j = if i = j then x else TSeq.nth s j
assumption [seq_init_ack_length] ∀ s n, TSeq.len (seqInitAck s n) = TSeq.len s
assumption [seq_init_ack_entry] ∀ s n (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (seqInitAck s n) i = (makeTxn (txnZxid (TSeq.nth s i)) (txnValue (TSeq.nth s i)) (FinSet.insert n FinSet.empty) (txnEpoch (TSeq.nth s i)))
assumption [seq_add_ack_length] ∀ s b n, TSeq.len (seqAddAck s b n) = TSeq.len s
assumption [seq_add_ack_entry] ∀ s b n (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (seqAddAck s b n) i =
    if i ≤ b then (makeTxn (txnZxid (TSeq.nth s i)) (txnValue (TSeq.nth s i)) (FinSet.insert n (txnAckSid (TSeq.nth s i))) (txnEpoch (TSeq.nth s i))) else TSeq.nth s i
assumption [seq_contains_txn] ∀ s z v, seqContainsTxn s z v ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ (txnZxid (TSeq.nth s i)) = z ∧ (txnValue (TSeq.nth s i)) = v
assumption [zxid_index_zero] ∀ s z, zxidEqual z noZxid → zxidToIndex s z = 0
assumption [zxid_index_absent] ∀ s z, ¬ zxidEqual z noZxid →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → ¬ txnZxidEqual (TSeq.nth s i) z) →
  zxidToIndex s z = TSeq.len s + 1
assumption [zxid_index_unique] ∀ s z (i : Int), ¬ zxidEqual z noZxid →
  1 ≤ i → i ≤ TSeq.len s → txnZxidEqual (TSeq.nth s i) z →
  (∀ j : Int, 1 ≤ j → j ≤ TSeq.len s → txnZxidEqual (TSeq.nth s j) z → j = i) →
  zxidToIndex s z = i
assumption [zxid_index_multiple] ∀ s z (i j : Int), ¬ zxidEqual z noZxid →
  1 ≤ i → i ≤ TSeq.len s → 1 ≤ j → j ≤ TSeq.len s → i ≠ j →
  txnZxidEqual (TSeq.nth s i) z → txnZxidEqual (TSeq.nth s j) z → zxidToIndex s z = -1
assumption [acksid_boundary_range] ∀ s z, 0 ≤ acksidBoundary s z ∧ acksidBoundary s z ≤ TSeq.len s
assumption [acksid_boundary_before] ∀ s z (i : Int), 1 ≤ i → i ≤ acksidBoundary s z →
  ¬ zxidCompare (txnZxid (TSeq.nth s i)) z
assumption [acksid_boundary_after] ∀ s z, acksidBoundary s z < TSeq.len s →
  zxidCompare (txnZxid (TSeq.nth s (acksidBoundary s z + 1))) z
assumption [last_ack_absent] ∀ s n,
  lastAckIndexFromFollower s n = -1 ↔
    ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ FinSet.mem n (txnAckSid (TSeq.nth s i))
assumption [last_ack_member] ∀ s n, lastAckIndexFromFollower s n ≠ -1 →
  1 ≤ lastAckIndexFromFollower s n ∧ lastAckIndexFromFollower s n ≤ TSeq.len s ∧
  FinSet.mem n (txnAckSid (TSeq.nth s (lastAckIndexFromFollower s n)))
assumption [last_ack_greatest] ∀ s n (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  FinSet.mem n (txnAckSid (TSeq.nth s i)) → i ≤ lastAckIndexFromFollower s n
assumption [msg_length_nonneg] ∀ (s : msgSeq), 0 ≤ TSeq.len s
assumption [msg_empty_length] TSeq.len (TSeq.empty : msgSeq) = 0
assumption [msg_extensional] ∀ (s t : msgSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [msg_append_length] ∀ (s : msgSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [msg_append_before] ∀ (s : msgSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [msg_append_last] ∀ (s : msgSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [msg_tail_length] ∀ (s : msgSeq), 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [msg_tail_entry] ∀ (s : msgSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [card_empty] FinSet.card (FinSet.empty : serverSet) = 0
assumption [card_nonneg] ∀ s : serverSet, 0 ≤ FinSet.card s
assumption [count_index_range] ∀ s n, FinSet.mem n s → 0 ≤ countIndex s n ∧ countIndex s n < FinSet.card s
assumption [count_index_inverse] ∀ s n, FinSet.mem n s → countAt s (countIndex s n) = n
assumption [count_index_onto] ∀ s (i : Int), 0 ≤ i → i < FinSet.card s →
  FinSet.mem (countAt s i) s ∧ countIndex s (countAt s i) = i
assumption [summary_extensional] ∀ a b,
  (∀ n e z, summaryMem a n e z ↔ summaryMem b n e z) → a = b
assumption [summary_empty] ∀ n e z, ¬ summaryMem summaryEmpty n e z
assumption [summary_insert] ∀ s n e z n2 e2 z2,
  summaryMem (summaryInsert s n e z) n2 e2 z2 ↔
    (n2 = n ∧ e2 = e ∧ z2 = z) ∨ summaryMem s n2 e2 z2
assumption [summary_upsert] ∀ s n e z n2 e2 z2,
  summaryMem (summaryUpsert s n e z) n2 e2 z2 ↔
    (n2 = n ∧ e2 = e ∧ z2 = z) ∨ (n2 ≠ n ∧ summaryMem s n2 e2 z2)
assumption [summary_maxima] ∀ s n e z,
  summaryMem (summaryMaxima s) n e z ↔
    summaryMem s n e z ∧
    (∀ n2 e2 z2, summaryMem s n2 e2 z2 → n2 ≠ n → moreRecentOrEqual e z e2 z2)
assumption [choose_summary] ∀ s, (∃ n e z, summaryMem s n e z) →
  ∃ e z, summaryMem s (chooseSummarySid s) e z

assumption [bootstrap_proposal_log] ∀ (p : proposal),
  FinSet.mem p bootstrapProposalLog ↔
    proposalEpoch p = 0 ∧ proposalZxid p = bootstrapZxid ∧ proposalData p = 0
assumption [proposal_log_insert] ∀ (s : proposalSet) (p q : proposal),
  FinSet.mem p (FinSet.insert q s) ↔ p = q ∨ FinSet.mem p s
assumption [append_txn_proposals] ∀ (s : proposalSet) (i : server) (e : Int)
    (h : txnSeq) (p : proposal),
  FinSet.mem p (appendTxnProposals s i e h) ↔
    FinSet.mem p s ∨
      (proposalSource p = i ∧ proposalEpoch p = e ∧ seqContainsTxn h (proposalZxid p) (proposalData p))

assumption [last_zxid_of_history] ∀ s,
  lastZxidOfHistory s = if TSeq.len s = 0 then noZxid else txnZxid (TSeq.nth s (TSeq.len s))

theory ghost relation isQuorum (s : serverSet) :=
  FinSet.card s * 2 > FinSet.card allServers

-- Quorum laws the safety argument uses (proved from the cardinality laws by the step).
assumption [quorum_intersect] ∀ (a b : serverSet), isQuorum a → isQuorum b →
  ∃ (x : server), FinSet.mem x a ∧ FinSet.mem x b
assumption [quorum_mono] ∀ (a b : serverSet), isQuorum a →
  (∀ (x : server), FinSet.mem x a → FinSet.mem x b) → isQuorum b

ghost relation learners (i j : server) := FinSet.mem j (learnerSet i)

ghost relation cepochRecvHas (i j : server) := FinSet.mem j (cepochRecvSet i)

ghost relation ackeRecvHas (i j : server) := FinSet.mem j (ackeRecvSet i)

ghost relation ackldRecvHas (i j : server) := FinSet.mem j (ackldRecvSet i)

after_init {
  state S := LOOKING
  zabState S := ELECTION
  acceptedEpoch S := (0 : Int)
  currentEpoch S := (0 : Int)
  history S := TSeq.append TSeq.empty ((makeTxn bootstrapZxid ((0 : Int)) allServers ((0 : Int))) : txn)
  lastCommittedIndex S := (1 : Int)
  lastCommittedZxid S := bootstrapZxid
  learnerSet S := FinSet.empty
  cepochRecvSet S := FinSet.empty
  cepochRecvConnected S T := false
  cepochRecvEpoch S T := (0 : Int)
  ackeRecvSet S := FinSet.empty
  ackeRecvConnected S T := false
  ackeRecvPeerLastEpoch S T := (0 : Int)
  ackeRecvSummary S := summaryEmpty
  ackeRecvPeerHistory S T := TSeq.empty
  ackldRecvSet S := FinSet.empty
  ackldRecvConnected S T := false
  sendCounter S := (0 : Int)
  connectInfo S := nullServer
  connectInfoValid S := false
  leaderOracle := nullServer
  leaderOracleValid := false
  msgs S D := TSeq.empty
  epochLeader E S := false
  -- `BootstrapProposalMsgs`: one record per server.
  proposalMsgsLog := bootstrapProposalLog
  tclock := (0 : Int)
  tstamp S := (0 : Int)
  compSet S := FinSet.empty
  compEp S T := (0 : Int)
  est E := if E = (0 : Int) then true else false
  estLeader E := nullServer
  estStamp E := (0 : Int)
  estAck E := allServers
  estComp E := FinSet.empty
  estCompEp E S := (0 : Int)
  estHist E := TSeq.empty
  estParent E := (0 : Int)
  acked S E Z V := if E = (0 : Int) ∧ Z = bootstrapZxid ∧ V = (0 : Int) then true else false
  certEpoch S := (0 : Int)
  certQ S := allServers
  logged Z V := if Z = bootstrapZxid ∧ V = (0 : Int) then true else false
}

/-! ## Message helpers (`ZabModel.tla`, "Send/Discard/Reply/Clean")

`msgs[i][j]` is the channel from `i` to `j`.  Veil statements run in sequence
while TLA+ conjuncts are simultaneous, so where a TLA+ helper reads a primed
variable (`DiscardAndBroadcastNEWEPOCH` reads `cepochRecv'`) the corresponding
update is performed *before* the broadcast below. -/

procedure Send (i : server) (j : server) (m : message) {
  msgs i j := TSeq.append (msgs i j) m
}

procedure Discard (i : server) (j : server) {
  if TSeq.len (msgs i j) ≠ 0 then
    msgs i j := TSeq.tail (msgs i j)
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i][j] = Append(msgs[i][j], m)]`.
-- Both right-hand sides read the pre-state, and for `i = j` the second clause
-- overrides the first (`msgs'[i][i] = Append(msgs[i][i], m)`), so the
-- appended channel is read before the tail is taken.
procedure Reply (i : server) (j : server) (m : message) {
  let outChan := msgs i j
  msgs j i := TSeq.tail (msgs j i)
  msgs i j := TSeq.append outChan m
}

procedure Clean (i : server) (j : server) {
  msgs j i := TSeq.empty
  msgs i j := TSeq.empty
}

-- `CleanInputBuffer({i})`.
procedure CleanInputBufferOne (i : server) {
  msgs S i := TSeq.empty
}

-- `Broadcast(i, m)`: the connected `ackeRecv` sids that are learners of `i`.
procedure BroadcastAcke (i : server) (m : message) {
  msgs i V := if ackeRecvHas i V ∧ ackeRecvConnected i V ∧ learners i V ∧ V ≠ i
              then TSeq.append (msgs i V) m else msgs i V
}

-- The `DiscardAndBroadcast*(i, j, m)` operators are
-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i] = [v \in Server |-> …]]`.
-- For `j = i` the second clause replaces the whole row `msgs[i]`, whose entry
-- at `v = i` is the pre-state `msgs[i][i]`, so the head is not discarded; for
-- `j ≠ i` the tail is in another row.  Hence the tail is taken only when
-- `j ≠ i`.

-- `DiscardAndBroadcast(i, j, m)`: the connected `ackldRecv` sids.
procedure DiscardAndBroadcastAckld (i : server) (j : server) (m : message) {
  msgs j i := if j ≠ i then TSeq.tail (msgs j i) else msgs j i
  msgs i V := if ackldRecvHas i V ∧ ackldRecvConnected i V ∧ learners i V ∧ V ≠ i
              then TSeq.append (msgs i V) m else msgs i V
}

-- `DiscardAndBroadcastNEWEPOCH(i, j, m)`: the connected `cepochRecv'` sids.
procedure DiscardAndBroadcastCepoch (i : server) (j : server) (m : message) {
  msgs j i := if j ≠ i then TSeq.tail (msgs j i) else msgs j i
  msgs i V := if cepochRecvHas i V ∧ cepochRecvConnected i V ∧ learners i V ∧ V ≠ i
              then TSeq.append (msgs i V) m else msgs i V
}

/-! ## Server-state helpers (`ZabModel.tla`) -/

procedure FollowerShutdown (i : server) {
  state i := LOOKING
  zabState i := ELECTION
  connectInfo i := nullServer
  connectInfoValid i := false
}

-- `LeaderShutdown(i)`.  `learners[i]` is cleared last because the earlier
-- updates read it, while TLA+ evaluates them all against the old state.
procedure LeaderShutdown (i : server) {
  state SS := if learners i SS then LOOKING else state SS
  zabState SS := if learners i SS then ELECTION else zabState SS
  connectInfo SS := if learners i SS then nullServer else connectInfo SS
  connectInfoValid SS := if learners i SS then false else connectInfoValid SS
  msgs SS V := if learners i V then TSeq.empty else msgs SS V
  learnerSet i := FinSet.empty
}

-- `RemoveLearner(i, j)`: `RemoveCepochRecv`/`RemoveAckeRecv`/`RemoveAckldRecv`
-- keep the entry and only clear its `connected` flag.
procedure RemoveLearner (i : server) (j : server) {
  learnerSet i := FinSet.remove j (learnerSet i)
  if cepochRecvHas i j then
    cepochRecvConnected i j := false
  if ackeRecvHas i j then
    ackeRecvConnected i j := false
  if ackldRecvHas i j then
    ackldRecvConnected i j := false
}

procedure SwitchToFollower (i : server) {
  state i := FOLLOWING
  zabState i := DISCOVERY
}

procedure SwitchToLeader (i : server) {
  state i := LEADING
  zabState i := DISCOVERY
  learnerSet i := FinSet.insert i FinSet.empty
  cepochRecvSet i := FinSet.insert i FinSet.empty
  cepochRecvConnected i T := if T = i then true else false
  cepochRecvEpoch i T := if T = i then acceptedEpoch i else (0 : Int)
  ackeRecvSet i := FinSet.insert i FinSet.empty
  ackeRecvConnected i T := if T = i then true else false
  ackeRecvPeerLastEpoch i T := if T = i then currentEpoch i else (0 : Int)
  ackeRecvSummary i := summaryInsert summaryEmpty i (currentEpoch i) (lastZxidOfHistory (history i))
  ackeRecvPeerHistory i T := if T = i then history i else TSeq.empty
  ackldRecvSet i := FinSet.insert i FinSet.empty
  ackldRecvConnected i T := if T = i then true else false
  sendCounter i := (0 : Int)
  tclock := tclock + 1
  tstamp i := tclock
}

/-! ## Actions of `ZabModel!Next` -/

action UpdateLeader (i : server) {
  require state i = LOOKING
  require ¬ (leaderOracleValid ∧ leaderOracle = i)
  leaderOracle := i
  leaderOracleValid := true
  SwitchToLeader i
}

action FollowLeader (i : server) {
  require state i = LOOKING
  require leaderOracleValid
  if leaderOracle = i then
    SwitchToLeader i
  else
    SwitchToFollower i
}

action Timeout (i : server) (j : server) {
  require state i = LEADING ∧ learners i j
  require state j = FOLLOWING ∧ connectInfoValid j ∧ connectInfo j = i
  -- `IsQuorum(learners[i] \ {j})`
  if isQuorum (FinSet.remove j (learnerSet i)) then
    RemoveLearner i j
    FollowerShutdown j
    Clean i j
  else
    LeaderShutdown i
}

action Restart (i : server) {
  if state i = LOOKING then
    lastCommittedIndex i := (0 : Int)
    lastCommittedZxid i := { epoch := 0, counter := 0 }
  else if state i = FOLLOWING then
    if connectInfoValid i then
      let leader := connectInfo i
      -- `IsQuorum(learners[leader] \ {i})`
      if isQuorum (FinSet.remove i (learnerSet leader)) then
        RemoveLearner leader i
        FollowerShutdown i
        Clean leader i
      else
        LeaderShutdown leader
    else
      FollowerShutdown i
      CleanInputBufferOne i
    lastCommittedIndex i := (0 : Int)
    lastCommittedZxid i := { epoch := 0, counter := 0 }
  else
    LeaderShutdown i
    lastCommittedIndex i := (0 : Int)
    lastCommittedZxid i := { epoch := 0, counter := 0 }
}

action ConnectAndFollowerSendCEPOCH (i : server) (j : server) {
  require state i = LEADING ∧ ¬ learners i j
  require state j = FOLLOWING ∧ ¬ connectInfoValid j
  require leaderOracleValid ∧ leaderOracle = i
  learnerSet i := FinSet.insert j (learnerSet i)
  connectInfo j := i
  connectInfoValid j := true
  Send j i (makeMessage MsgType.CEPOCH (acceptedEpoch j) noZxid noData TSeq.empty)
}

action LeaderProcessCEPOCH (i : server) (j : server) {
  require state i = LEADING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.CEPOCH
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  if isQuorum (cepochRecvSet i) then
    -- `CepochRecvQuorumFormed(i)`: update and reply with the current epoch.
    cepochRecvSet i := FinSet.insert j (cepochRecvSet i)
    cepochRecvConnected i j := true
    cepochRecvEpoch i j := (messageEpoch msg)
    Reply i j (makeMessage MsgType.NEWEPOCH (acceptedEpoch i) noZxid noData TSeq.empty)
  else
    cepochRecvSet i := FinSet.insert j (cepochRecvSet i)
    cepochRecvConnected i j := true
    cepochRecvEpoch i j := (messageEpoch msg)
    if isQuorum (cepochRecvSet i) then
      -- `DetermineNewEpoch(i) == Maximum({c.epoch : c \in cepochRecv'[i]}) + 1`
      if ∃ (S : server), cepochRecvHas i S then
        let latest : server :| cepochRecvHas i latest ∧
          (∀ (S : server), cepochRecvHas i S → cepochRecvEpoch i S ≤ cepochRecvEpoch i latest)
        acceptedEpoch i := (cepochRecvEpoch i latest + 1 : Int)
      else
        acceptedEpoch i := (0 : Int)
      compSet i := cepochRecvSet i
      compEp i S := cepochRecvEpoch i S
      DiscardAndBroadcastCepoch i j
        (makeMessage MsgType.NEWEPOCH (acceptedEpoch i) noZxid noData TSeq.empty)
    else
      Discard j i
}

action FollowerProcessNEWEPOCH (i : server) (j : server) {
  require state i = FOLLOWING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.NEWEPOCH
  let msg := TSeq.nth (msgs j i) 1
  require connectInfoValid i ∧ connectInfo i = j
  if (messageEpoch msg) ≥ acceptedEpoch i then
    if zabState i = DISCOVERY then
      acceptedEpoch i := (messageEpoch msg)
      Reply i j (makeMessage MsgType.ACKEPOCH (currentEpoch i) noZxid noData (history i))
      zabState i := SYNCHRONIZATION
    else
      Discard j i
  else
    let leader := connectInfo i
    FollowerShutdown i
    Clean i leader
    RemoveLearner leader i
}

action LeaderProcessACKEPOCH (i : server) (j : server) {
  require state i = LEADING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.ACKEPOCH
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  if isQuorum (ackeRecvSet i) then
    -- `AckeRecvQuorumFormed(i)`: resend `history[i]` as NEWLEADER.
    ackeRecvSet i := FinSet.insert j (ackeRecvSet i)
    ackeRecvConnected i j := true
    ackeRecvPeerLastEpoch i j := (messageEpoch msg)
    ackeRecvPeerHistory i j := (messageHistory msg)
    ackeRecvSummary i := summaryUpsert (ackeRecvSummary i) j (messageEpoch msg)
      (lastZxidOfHistory (messageHistory msg))
    let toSend := history i
    Reply i j (makeMessage MsgType.NEWLEADER (acceptedEpoch i) noZxid noData toSend)
    -- `proposalMsgsLog \union SetPacketsForChecking({}, i, acceptedEpoch[i], toSend, 1, Len(toSend))`
    proposalMsgsLog := appendTxnProposals proposalMsgsLog i (acceptedEpoch i) toSend
    logged Z V := logged Z V || seqContainsTxn toSend Z V
  else
    ackeRecvSet i := FinSet.insert j (ackeRecvSet i)
    ackeRecvConnected i j := true
    ackeRecvPeerLastEpoch i j := (messageEpoch msg)
    ackeRecvPeerHistory i j := (messageHistory msg)
    ackeRecvSummary i := summaryUpsert (ackeRecvSummary i) j (messageEpoch msg)
      (lastZxidOfHistory (messageHistory msg))
    if isQuorum (ackeRecvSet i) then
      let newLeaderEpoch := acceptedEpoch i
      currentEpoch i := newLeaderEpoch
      -- `[epochLeader EXCEPT ![e] = ...]` is a no-op when `e \notin 1..MAXEPOCH`;
      -- otherwise it adds `i` at the one `E` with `epochIdx E = e`.
      if 1 ≤ newLeaderEpoch ∧ newLeaderEpoch ≤ MAXEPOCH then
        epochLeader E i := epochLeader E i || (if epochIdx E = newLeaderEpoch then true else false)
      -- `DetermineInitialHistory(i)`: fixed CHOOSE over the actual summary
      -- records, retaining epoch/zxid fields in the choice's predicate.
      let candidates := summaryMaxima (ackeRecvSummary i)
      let sel := chooseSummarySid candidates
      -- `InitAcksid(i, initialHistory)`
      history i := seqInitAck (ackeRecvPeerHistory i sel) i
      let ne := acceptedEpoch i
      est ne := true
      estLeader ne := i
      estStamp ne := tstamp i
      estAck ne := ackeRecvSet i
      estComp ne := compSet i
      estCompEp ne S := compEp i S
      estHist ne := history i
      estParent ne := ackeRecvPeerLastEpoch i sel
      acked i ne Z V := acked i ne Z V || seqContainsTxn (history i) Z V
      zabState i := SYNCHRONIZATION
      let toSend := history i
      -- `DiscardAndBroadcastNEWLEADER(i, j, m)`; as in the procedures above,
      -- the tail is not taken when `j = i` (the row update overrides it).
      msgs j i := if j ≠ i then TSeq.tail (msgs j i) else msgs j i
      msgs i V := if ackeRecvHas i V ∧ ackeRecvConnected i V ∧ learners i V ∧ V ≠ i
                  then TSeq.append (msgs i V) ((makeMessage MsgType.NEWLEADER (acceptedEpoch i) noZxid noData toSend) : message)
                  else msgs i V
      proposalMsgsLog := appendTxnProposals proposalMsgsLog i (acceptedEpoch i) toSend
      logged Z V := logged Z V || seqContainsTxn toSend Z V
    else
      Discard j i
}

action FollowerProcessNEWLEADER (i : server) (j : server) {
  require state i = FOLLOWING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.NEWLEADER
  let msg := TSeq.nth (msgs j i) 1
  require connectInfoValid i ∧ connectInfo i = j
  if acceptedEpoch i = (messageEpoch msg) then
    currentEpoch i := acceptedEpoch i
    history i := (messageHistory msg)
    acked i (acceptedEpoch i) Z V := acked i (acceptedEpoch i) Z V || seqContainsTxn (messageHistory msg) Z V
    Reply i j (makeMessage MsgType.ACKLD noEpoch (lastZxidOfHistory (messageHistory msg)) noData TSeq.empty)
  else
    let leader := connectInfo i
    FollowerShutdown i
    Clean i leader
    RemoveLearner leader i
}

action LeaderProcessACKLD (i : server) (j : server) {
  require state i = LEADING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.ACKLD
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  -- `Len(history[i])` and `LastZxid(i)` are read before `UpdateAcksid`, which
  -- changes only `ackSid` fields.
  let oldLen := TSeq.len (history i)
  let oldLastZxid := lastZxidOfHistory (history i)
  let oldCommittedZxid := lastCommittedZxid i
  let quorumFormed := isQuorum (ackldRecvSet i)
  ackldRecvSet i := FinSet.insert j (ackldRecvSet i)
  ackldRecvConnected i j := true
  -- `UpdateAcksid(history[i], j, (messageZxid msg))`
  let bound := acksidBoundary (history i) (messageZxid msg)
  history i := seqAddAck (history i) bound j
  if ¬ quorumFormed then
    if isQuorum (ackldRecvSet i) then
      lastCommittedIndex i := oldLen
      lastCommittedZxid i := oldLastZxid
      certEpoch i := acceptedEpoch i
      certQ i := ackldRecvSet i
      zabState i := BROADCAST
      DiscardAndBroadcastAckld i j
        (makeMessage MsgType.COMMITLD noEpoch oldLastZxid noData TSeq.empty)
    else
      Discard j i
  else
    Reply i j (makeMessage MsgType.COMMITLD noEpoch oldCommittedZxid noData TSeq.empty)
}

action FollowerProcessCOMMITLD (i : server) (j : server) {
  require state i = FOLLOWING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.COMMITLD
  let msg := TSeq.nth (msgs j i) 1
  require connectInfoValid i ∧ connectInfo i = j
  let index := if zxidEqual (messageZxid msg) noZxid then (0 : Int)
               else zxidToIndex (history i) (messageZxid msg)
  lastCommittedIndex i := index
  lastCommittedZxid i := (messageZxid msg)
  certEpoch i := certEpoch j
  certQ i := certQ j
  zabState i := BROADCAST
  Discard j i
}

action LeaderProcessRequest (i : server) {
  require state i = LEADING
  require zabState i = BROADCAST
  let newZxid := incZxid (currentEpoch i) (lastZxidOfHistory (history i))
  history i := TSeq.append (history i) ((makeTxn (incZxid (currentEpoch i) (lastZxidOfHistory (history i))) RequestValue (FinSet.insert i FinSet.empty) (currentEpoch i)) : txn)
  acked i (currentEpoch i) newZxid RequestValue := true
}

action LeaderBroadcastPROPOSE (i : server) {
  require state i = LEADING
  require zabState i = BROADCAST
  require sendCounter i <
    currentCounter (currentEpoch i) (lastZxidOfHistory (history i))
  let toSendCounter := sendCounter i + 1
  let toSendZxid : Zxid := { epoch := currentEpoch i, counter := toSendCounter }
  let toSendIndex := zxidToIndex (history i) toSendZxid
  -- One fixed source entry for this history and index, including outside the domain.
  let toSendTxn := TSeq.nth (history i) toSendIndex
  let toSendZxidOf := (txnZxid toSendTxn)
  let toSendValue := (txnValue toSendTxn)
  sendCounter i := toSendCounter
  BroadcastAcke i (makeMessage MsgType.PROPOSE noEpoch toSendZxidOf toSendValue TSeq.empty)
  proposalMsgsLog := FinSet.insert
    (makeProposal i (currentEpoch i) toSendZxidOf toSendValue) proposalMsgsLog
  logged toSendZxidOf toSendValue := true
}

action FollowerProcessPROPOSE (i : server) (j : server) {
  require state i = FOLLOWING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.PROPOSE
  let msg := TSeq.nth (msgs j i) 1
  require connectInfoValid i ∧ connectInfo i = j
  if isNextZxid (lastZxidOfHistory (history i)) (messageZxid msg) then
    history i := TSeq.append (history i) ((makeTxn ((messageZxid msg)) ((messageData msg)) FinSet.empty (currentEpoch i)) : txn)
    acked i (currentEpoch i) (messageZxid msg) (messageData msg) := true
    Reply i j (makeMessage MsgType.ACK noEpoch ((messageZxid msg)) noData TSeq.empty)
  else
    Discard j i
}

action LeaderProcessACK (i : server) (j : server) {
  require state i = LEADING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.ACK
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  let index := zxidToIndex (history i) (messageZxid msg)
  let ackIndex := lastAckIndexFromFollower (history i) j
  if (index ≥ 1 ∧ index ≤ TSeq.len (history i))
     ∧ (ackIndex = -1 ∨ ackIndex + 1 = index) then
    let outstanding := lastCommittedIndex i < TSeq.len (history i)
    let hasCommitted := ¬ zxidCompare (messageZxid msg) (lastCommittedZxid i)
    let txnAfterAddAck :=
      (makeTxn (txnZxid (TSeq.nth (history i) index)) (txnValue (TSeq.nth (history i) index)) (FinSet.insert j (txnAckSid (TSeq.nth (history i) index))) (txnEpoch (TSeq.nth (history i) index)))
    history i := seqUpdate (history i) index txnAfterAddAck
    if ¬ outstanding ∨ hasCommitted then
      Discard j i
    else
      -- `LeaderTryToCommit(i, index, (messageZxid msg), txnAfterAddAck, j)`
      if ¬ (lastCommittedIndex i ≥ index - 1)
         ∨ ¬ isQuorum (txnAckSid txnAfterAddAck) then
        Discard j i
      else
        lastCommittedIndex i := index
        lastCommittedZxid i := (messageZxid msg)
        certEpoch i := currentEpoch i
        certQ i := txnAckSid txnAfterAddAck
        DiscardAndBroadcastAckld i j
          (makeMessage MsgType.COMMIT noEpoch ((messageZxid msg)) noData TSeq.empty)
  else
    Discard j i
}

action FollowerProcessCOMMIT (i : server) (j : server) {
  require state i = FOLLOWING
  require TSeq.len (msgs j i) ≠ 0 ∧ (messageType (TSeq.nth (msgs j i) 1)) = MsgType.COMMIT
  let msg := TSeq.nth (msgs j i) 1
  require connectInfoValid i ∧ connectInfo i = j
  if lastCommittedIndex i < TSeq.len (history i) then
    let firstIndex := lastCommittedIndex i + 1
    let firstZxid := (txnZxid (TSeq.nth (history i) firstIndex))
    if zxidEqual firstZxid (messageZxid msg) then
      lastCommittedIndex i := firstIndex
      lastCommittedZxid i := firstZxid
      certEpoch i := certEpoch j
      certQ i := certQ j
  Discard j i
}

/-! ## The nine `ZabDefs.tla` safety properties

`Cardinality` appears in two of them.  `Leadership2`'s `Cardinality(S) <= 1`
is written as "all members are equal", which is equivalent because
`epochLeader[e] \subseteq Server` is finite (the count-index bijection).  `LocalPrimaryOrder`'s
`Cardinality(txn_set) < 2 \/ (Cardinality(txn_set) >= 2 /\ \A txn1, txn2 ...)`
reduces to the bare `\A txn1, txn2 ...` for a finite `txn_set`: when the set
has at most one element the two bound variables are equal, so the body's first
disjunct `TxnEqual(txn1, txn2)` already holds.  (For an infinite `txn_set`,
which no reachable state has, `Cardinality` is unspecified and is read as some
value `>= 2`.)

Reads outside DOMAIN history are interpreted by the unconstrained TSeq.nth
function. No clipping, index conversion or canonical default is imposed in
this symbolic specification. -/

-- Checker policy: no stuck state satisfies termination, so every state
-- without a successful successor is reported as a deadlock. This adds no
-- transitions and asserts no eventual-termination or fairness property.
termination false

-- `Spec => []Leadership1`
safety [Leadership1]
  ∀ (i j : server),
    (state i = LEADING ∧ (zabState i = SYNCHRONIZATION ∨ zabState i = BROADCAST)
     ∧ state j = LEADING ∧ (zabState j = SYNCHRONIZATION ∨ zabState j = BROADCAST)
     ∧ currentEpoch i = currentEpoch j) → i = j

-- `Spec => []Leadership2`
-- `\A epoch \in 1..MAXEPOCH` ranges over the sort `epoch` (`epochIdx`).
safety [Leadership2]
  ∀ (e : epoch) (i j : server), (epochLeader e i ∧ epochLeader e j) → i = j

-- `Spec => []PrefixConsistency`
-- `smaller = 0 \/ (smaller > 0 /\ \A index \in 1..smaller : …)` with
-- `smaller = Minimum({…})`: equivalently `smaller >= 0` and the bounded `\A`.
safety [PrefixConsistency]
  ∀ (i j : server),
    0 ≤ lastCommittedIndex i ∧ 0 ≤ lastCommittedIndex j ∧
    ∀ (idx : Int),
      (1 ≤ idx ∧ idx ≤ lastCommittedIndex i ∧ idx ≤ lastCommittedIndex j) →
        txnEqual (TSeq.nth (history i) idx) (TSeq.nth (history j) idx)

-- `Spec => []Integrity`
safety [Integrity]
  ∀ (i : server), (state i = FOLLOWING ∧ lastCommittedIndex i > 0) →
    ∀ (idx : Int), (1 ≤ idx ∧ idx ≤ lastCommittedIndex i) →
      ∃ (p : proposal),
        FinSet.mem p proposalMsgsLog
        ∧ zxidEqual (txnZxid (TSeq.nth (history i) idx)) (proposalZxid p)
        ∧ (txnValue (TSeq.nth (history i) idx)) = (proposalData p)

-- `Spec => []Agreement`
safety [Agreement]
  ∀ (i j : server),
    (state i = FOLLOWING ∧ lastCommittedIndex i > 0
     ∧ state j = FOLLOWING ∧ lastCommittedIndex j > 0) →
    ∀ (idx1 idx2 : Int),
      (1 ≤ idx1 ∧ idx1 ≤ lastCommittedIndex i
       ∧ 1 ≤ idx2 ∧ idx2 ≤ lastCommittedIndex j) →
      ((∃ (idxJ : Int), 1 ≤ idxJ ∧ idxJ ≤ lastCommittedIndex j
          ∧ txnEqual (TSeq.nth (history j) idxJ) (TSeq.nth (history i) idx1))
       ∨ (∃ (idxI : Int), 1 ≤ idxI ∧ idxI ≤ lastCommittedIndex i
          ∧ txnEqual (TSeq.nth (history i) idxI) (TSeq.nth (history j) idx2)))

-- `Spec => []TotalOrder`
safety [TotalOrder]
  ∀ (i j : server),
    (lastCommittedIndex i ≥ 2 ∧ lastCommittedIndex j ≥ 2) →
    ∀ (idxI1 idxI2 : Int),
      (1 ≤ idxI1 ∧ idxI1 ≤ lastCommittedIndex i - 1
       ∧ idxI1 + 1 ≤ idxI2 ∧ idxI2 ≤ lastCommittedIndex i) →
      ((¬ ∃ (idx : Int), 1 ≤ idx ∧ idx ≤ lastCommittedIndex j
           ∧ txnEqual (TSeq.nth (history i) idxI2) (TSeq.nth (history j) idx))
       ∨ (∃ (idxJ2 : Int), 1 ≤ idxJ2 ∧ idxJ2 ≤ lastCommittedIndex j
            ∧ txnEqual (TSeq.nth (history i) idxI2) (TSeq.nth (history j) idxJ2)
            ∧ ∃ (idxJ1 : Int), 1 ≤ idxJ1 ∧ idxJ1 ≤ idxJ2 - 1
                ∧ txnEqual (TSeq.nth (history i) idxI1) (TSeq.nth (history j) idxJ1)))

-- `Spec => []LocalPrimaryOrder`
safety [LocalPrimaryOrder]
  ∀ (i : server) (e : Int), (1 ≤ e ∧ e ≤ currentEpoch i) →
    ∀ (p1 : proposal), FinSet.mem p1 proposalMsgsLog →
    ∀ (p2 : proposal), FinSet.mem p2 proposalMsgsLog →
      ((proposalSource p1) = i ∧ (proposalEpoch p1) = e ∧ (proposalSource p2) = i ∧ (proposalEpoch p2) = e) →
      (((proposalZxid p1).epoch = (proposalZxid p2).epoch ∧ (proposalZxid p1).counter = (proposalZxid p2).counter
        ∧ (proposalData p1) = (proposalData p2))
       ∨ (let swap := zxidCompare (proposalZxid p1) (proposalZxid p2)
          let preZ : Zxid := if swap then (proposalZxid p2) else (proposalZxid p1)
          let preV : Int := if swap then (proposalData p2) else (proposalData p1)
          let nextZ : Zxid := if swap then (proposalZxid p1) else (proposalZxid p2)
          let nextV : Int := if swap then (proposalData p1) else (proposalData p2)
          ∀ (j : server),
            (∃ (idx : Int), 1 ≤ idx ∧ idx ≤ lastCommittedIndex j
               ∧ zxidEqual (txnZxid (TSeq.nth (history j) idx)) nextZ
               ∧ (txnValue (TSeq.nth (history j) idx)) = nextV) →
            (∃ (idx2 : Int), 1 ≤ idx2 ∧ idx2 ≤ lastCommittedIndex j
               ∧ zxidEqual (txnZxid (TSeq.nth (history j) idx2)) nextZ
               ∧ (txnValue (TSeq.nth (history j) idx2)) = nextV
               ∧ idx2 > 1
               ∧ ∃ (idx1 : Int), 1 ≤ idx1 ∧ idx1 ≤ idx2 - 1
                   ∧ zxidEqual (txnZxid (TSeq.nth (history j) idx1)) preZ
                   ∧ (txnValue (TSeq.nth (history j) idx1)) = preV)))

-- `Spec => []GlobalPrimaryOrder`
safety [GlobalPrimaryOrder]
  ∀ (i : server), lastCommittedIndex i ≥ 2 →
    ∀ (idx1 idx2 : Int),
      (1 ≤ idx1 ∧ idx1 ≤ lastCommittedIndex i
       ∧ 1 ≤ idx2 ∧ idx2 ≤ lastCommittedIndex i) →
      ((txnZxid (TSeq.nth (history i) idx1)).epoch < (txnZxid (TSeq.nth (history i) idx2)).epoch
        → idx1 < idx2)

-- `Spec => []PrimaryIntegrity`
safety [PrimaryIntegrity]
  ∀ (i j : server),
    (state i = LEADING ∧ learners i j ∧ state j = FOLLOWING
     ∧ connectInfoValid j ∧ connectInfo j = i
     ∧ zabState i = BROADCAST ∧ zabState j = BROADCAST
     ∧ lastCommittedIndex j ≥ 1) →
    ∀ (idxJ : Int), (1 ≤ idxJ ∧ idxJ ≤ lastCommittedIndex j) →
      ((txnZxid (TSeq.nth (history j) idxJ)).epoch ≥ currentEpoch i
       ∨ (∃ (idxI : Int), 1 ≤ idxI ∧ idxI ≤ lastCommittedIndex i
            ∧ txnEqual (TSeq.nth (history i) idxI) (TSeq.nth (history j) idxJ)))

#gen_spec

#register_module

end ZooKeeper_v2
