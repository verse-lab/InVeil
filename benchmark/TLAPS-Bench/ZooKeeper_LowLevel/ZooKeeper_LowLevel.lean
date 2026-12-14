import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FinSet


/-! Revised symbolic ZooKeeper 3.7.0 low-level port. Source and original pin
are in inference.json. Sequences are finite integer-indexed function values;
all lengths, offsets, arithmetic, cardinality and folding intervals use Int.
MAXEPOCH is retained because it is a source semantic constant, not a checker cap.
The first-order interfaces have concrete unbounded joint witnesses in the tests. -/

namespace Zk

/-! ## TLA+ operators that are pure functions of their arguments -/

/-- `<<epoch, counter>>`.  `Int`, not `Nat`: the model uses `<<-1, -1>>` as a
sentinel and `Maximum({}) = -1`. -/
@[veil_decl] structure Zxid where
  epoch : Int
  counter : Int

/-- `FastLeaderElection!ZxidCompare` — strict `>`. -/
def zxidCompare (z1 z2 : Zxid) : Bool :=
  z1.epoch > z2.epoch || (z1.epoch == z2.epoch && z1.counter > z2.counter)

/-- `FastLeaderElection!ZxidEqual`. -/
def zxidEqual (z1 z2 : Zxid) : Bool :=
  z1.epoch == z2.epoch && z1.counter == z2.counter

def zeroZxid : Zxid := { epoch := 0, counter := 0 }
/-- `BootstrapZxid == <<0, 1>>`. -/
def bootstrapZxid : Zxid := { epoch := 0, counter := 1 }
/-- `<<-1, -1>>`, the `electing` "already synced" marker. -/
def minusOneZxid : Zxid := { epoch := -1, counter := -1 }

/-- `[index |-> _, zxid |-> _]`, the shape of `lastProcessed`,
`lastCommitted`, `lastSnapshot` and the `LastProposed`/`LastQueued`
operators. -/
@[veil_decl] structure Cursor where
  index : Int
  zxid : Zxid

def zeroCursor : Cursor := { index := 0, zxid := zeroZxid }


def nonnegativeLength (n : Int) : Int := if n ≤ 0 then 0 else n

/-- `state[s]`.  A plain inductive rather than a Veil `enum`, because it is
also a field of the `receiveVotes`/`outOfElection` records. -/
@[veil_decl] inductive SrvState where
  | LOOKING | FOLLOWING | LEADING

/-- `zabState[s]`. -/
@[veil_decl] inductive ZbState where
  | ELECTION | DISCOVERY | SYNCHRONIZATION | BROADCAST

/-- `connectInfo[s].syncMode`, over `{NONE, DIFF, TRUNC, SNAP}`. -/
@[veil_decl] inductive SyncMode where
  | NONE | DIFF | TRUNC | SNAP

/-- The `mtype` values carried on `msgs`.  `DIFF`/`TRUNC`/`SNAP` are the sync
messages; the rest are the protocol messages. -/
@[veil_decl] inductive MsgType where
  | DIFF | TRUNC | SNAP
  | FOLLOWERINFO | LEADERINFO | ACKEPOCH | NEWLEADER | ACKLD | UPTODATE
  | PROPOSAL | ACK | COMMIT


def noEpoch : Int := 0
def noData : Int := 0


/-- `mtype` of an election notification. -/
@[veil_decl] inductive NotifType where
  | NOTIFICATION | NONE


/-- An entry of `connecting[i]` / `ackldRecv[i]`, which are TLA+ sets of
`[sid, connected]` records keyed by `sid`.  `present` records membership. -/
@[veil_decl] structure ConnInfo where
  present : Bool
  connected : Bool

def absentConn : ConnInfo := { present := false, connected := false }

/-- An entry of `electing[i]`, a TLA+ set of
`[sid, peerLastZxid, inQuorum]` records keyed by `sid`. -/
@[veil_decl] structure ElectInfo where
  present : Bool
  peerLastZxid : Zxid
  inQuorum : Bool

def absentElect : ElectInfo :=
  { present := false, peerLastZxid := minusOneZxid, inQuorum := false }


/-- `[index |-> 1, zxid |-> BootstrapZxid]`. -/
def bootstrapCursor : Cursor := { index := 1, zxid := bootstrapZxid }

/-- `FastLeaderElection!IsNextZxid` (also `ZkV3_7_0Model!IsNextZxid`). -/
def isNextZxid (curZxid nextZxid : Zxid) : Bool :=
  (nextZxid.counter == 1 && curZxid.epoch < nextZxid.epoch)
  || (nextZxid.counter > 1 && curZxid.epoch == nextZxid.epoch
      && curZxid.counter + 1 == nextZxid.counter)

/-- `ZkV3_7_0Model!IncZxid`, with `currentEpoch[s]` passed in. -/
def incZxid (curEpoch : Int) (z : Zxid) : Zxid :=
  if curEpoch == z.epoch then { epoch := z.epoch, counter := z.counter + 1 }
  else { epoch := curEpoch, counter := 1 }

/-- `ZkV3_7_0Model!IsMoreRecentThan` on the two fields it reads. -/
def isMoreRecentThan (e1 : Int) (z1 : Zxid) (e2 : Int) (z2 : Zxid) : Bool :=
  e1 > e2 || (e1 == e2 && zxidCompare z1 z2)


end Zk

open Zk

veil module ZooKeeper_LowLevel

-- `veil module` resets `maxRecDepth` to 1024, which a state this wide
-- exceeds while elaborating the initializer; raise it again inside.
set_option maxRecDepth 400000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
-- With the default `veil.experimental.wpCompact`, `FLEHandleNotmsg` exceeds
-- `simp`'s step limit while its `wp_local_eq` is generated, and the abstract
-- transition lemmas for that action are then skipped.  The uncompacted form
-- elaborates cleanly, and faster.
set_option veil.experimental.wpCompact false

type server
-- Abstract sort for the value of a `txn.ackSid` field.
type serverSet
instantiate servers : TLA.FinSet server serverSet
open TLA
-- `DOMAIN epochLeader = 1..MAXEPOCH`, through `epochIdx` (a bijection onto
-- `1..MAXEPOCH`).
type epoch
-- Four finite-function sequence carriers; the proposal log is a relation.
type zxidSeq
type txn
type txnSeq
instantiate transactions : TLA.TSeq txn txnSeq
type message
type msgSeq
instantiate messages : TLA.TSeq message msgSeq
type vote
type voteRecord
type notification
type notifSeq
instantiate notifications : TLA.TSeq notification notifSeq
type connection
type proposal
type voteRow
instantiate zxids : TLA.TSeq Zxid zxidSeq

immutable function makeTxn : Zxid → Int → serverSet → Int → txn
immutable function txnZxid : txn → Zxid
immutable function txnValue : txn → Int
immutable function txnAckSid : txn → serverSet
immutable function txnEpoch : txn → Int

immutable function makeMessage : MsgType → Zxid → Int → Int → Zxid → Zxid → txnSeq → message
immutable function msgType : message → MsgType
immutable function msgZxid : message → Zxid
immutable function msgData : message → Int
immutable function msgEpoch : message → Int
immutable function msgTruncZxid : message → Zxid
immutable function msgSnapZxid : message → Zxid
immutable function msgSnapshot : message → txnSeq

immutable function makeVote : server → Bool → Zxid → Int → vote
immutable function voteLeader : vote → server
immutable function voteLeaderValid : vote → Bool
immutable function voteZxid : vote → Zxid
immutable function voteEpoch : vote → Int

immutable function makeVoteRecord : vote → Int → SrvState → Int → voteRecord
immutable function recordVote : voteRecord → vote
immutable function recordRound : voteRecord → Int
immutable function recordState : voteRecord → SrvState
immutable function recordVersion : voteRecord → Int

-- Both source vote functions have domain Server. NullPoint is outside that
-- domain, so its read depends on the complete row, with one fixed result.
immutable function constantVoteRow : voteRecord → voteRow
immutable function rowVote : voteRow → server → voteRecord
immutable function putVoteInRow : voteRow → server → voteRecord → voteRow
immutable function readNullVote : voteRow → voteRecord

immutable function makeNotification : NotifType → server → SrvState → Int → vote → notification
immutable function notificationType : notification → NotifType
immutable function notificationSource : notification → server
immutable function notificationState : notification → SrvState
immutable function notificationRound : notification → Int
immutable function notificationVote : notification → vote

immutable function makeConnection : server → Bool → SyncMode → Bool → connection
immutable function connectionSid : connection → server
immutable function connectionSidValid : connection → Bool
immutable function connectionSyncMode : connection → SyncMode
immutable function connectionNewLeaderReceived : connection → Bool

immutable function makeProposal : server → Int → Zxid → Int → proposal
immutable function proposalSource : proposal → server
immutable function proposalEpoch : proposal → Int
immutable function proposalZxid : proposal → Zxid
immutable function proposalData : proposal → Int

-- Each sequence uses its own finite function carrier and integer domain.
immutable function txnSingleton : txn → txnSeq

immutable function msgSingleton : message → msgSeq

immutable function notifSingleton : notification → notifSeq

immutable function zxidSingleton : Zxid → zxidSeq

immutable function txnSlice : txnSeq → Int → Int → txnSeq
immutable function txnSet : txnSeq → Int → txn → txnSeq
immutable function resetAckSids : txnSeq → server → txnSeq
immutable function addPrefixAck : txnSeq → Int → server → txnSeq
immutable function ackInBatches : txnSeq → msgSeq
immutable function packetsFrom : txnSeq → Int → Int → Int → msgSeq
immutable function removeNone : notifSeq → notifSeq
immutable function notifRank : notifSeq → Int → Int

-- Unique matches and integer extrema, with the source's absent/duplicate
-- branches retained. No operation takes a predicate as an argument.
immutable function zxidToIndex : txnSeq → Zxid → Int
immutable function indexOfZxidHelper : txnSeq → Zxid → Int → Int → Int
immutable function lastAckIndexFromFollower : txnSeq → server → Int
immutable relation txnsAndCommittedMatch : txnSeq → zxidSeq → Bool
immutable relation hasTxnPayload : txnSeq → Zxid → Int → Bool

immutable individual nullServer : server
immutable individual MAXEPOCH : Int
-- `LeaderProcessRequest`'s `request_value == CHOOSE v \in Value : TRUE`.
immutable individual RequestValue : Int
-- `FastLeaderElection!IdCompare`: `IdTable` ranks the servers by a `CHOOSE`
-- enumeration, so the resulting order is an unspecified strict total order.
immutable relation idGreater : server → server → Bool
-- IdTable has no NullPoint entry. These fixed, unconstrained readings do
-- not inherit any order law from idGreater on actual servers.
immutable relation nullGt : server → Bool
immutable relation gtNull : server → Bool
immutable individual nullNull : Bool

-- `serverSet` is an abstract sort with an uninterpreted membership relation
-- and the two constructors this model uses, `{}` and `S \union {x}`.
immutable individual allServers : serverSet
immutable function setIndex : serverSet → server → Int
immutable function setAt : serverSet → Int → server

-- TLA+ leaves `his[k]` unspecified for `k \notin 1..Len(his)` (and so the
-- tail of a `SubSeq` past `Len`); `outOfRangeTxn his k` is that value.  The
-- recursion `F` of `queuePackets` read outside `Nat` is `outOfRangeQueue`,
-- and `Tail(<< >>)` (a `CASE` with no arm) is `tailOfEmptyTxns`.  All three
-- are uninterpreted, so each obligation holds for every choice of them.
immutable function outOfRangeTxn : txnSeq → Int → txn
immutable function outOfRangeQueue :
  txnSeq → Int → Int → Int → msgSeq
immutable individual tailOfEmptyTxns : txnSeq
-- `1..MAXEPOCH`: `epochIdx` is a bijection from `epoch` onto `1..MAXEPOCH`.
immutable function epochIdx : epoch → Int

-- `FastLeaderElection` variables.
function state : server → SrvState
function currentEpoch : server → Int
function lastProcessed : server → Cursor
function history : server → txnSeq
function currentVote : server → vote
function logicalClock : server → Int
function receiveVoteRows : server → voteRow
function outOfElectionRows : server → voteRow
function recvQueue : server → notifSeq
relation waitNotmsg : server → Bool
relation leadingVoteSet : server → server → Bool
function electionMsgs : server → server → notifSeq

-- `ZkV3_7_0Model` variables.
function zabState : server → ZbState
function acceptedEpoch : server → Int
function lastCommitted : server → Cursor
function lastSnapshot : server → Cursor
function initialHistory : server → txnSeq
relation learners : server → server → Bool
function connecting : server → server → ConnInfo
function electing : server → server → ElectInfo
function ackldRecv : server → server → ConnInfo
relation forwarding : server → server → Bool
function tempMaxEpoch : server → Int
function connectInfo : server → connection
-- `connectInfo[s].backup.history` and `connectInfo[s].backup.committed`.
function backupHistory : server → txnSeq
function backupCommitted : server → Cursor
function packetsSyncNotCommitted : server → txnSeq
function packetsSyncCommitted : server → zxidSeq
function msgs : server → server → msgSeq
-- `status[s] = ONLINE`.
relation online : server → Bool
relation partition : server → server → Bool
-- `epochLeader[epochIdx e]` as a relation on `(e, server)`.
relation epochLeader : epoch → server → Bool
-- `proposalMsgsLog`, a set of `[source, epoch, zxid, data]` records.
relation proposalMsgsLog : proposal → Bool

#gen_state
prove_on_instantiation { serverSet := Finset server, txnSeq := List txn, msgSeq := List message, notifSeq := List notification, zxidSeq := List Zxid }

assumption [voteRowExt] ∀ a b : voteRow, (∀ v : server, rowVote a v = rowVote b v) → a = b
assumption [constantVoteRowEntry] ∀ (r : voteRecord) (v : server), rowVote (constantVoteRow r) v = r
assumption [putVoteInRowHere] ∀ (row : voteRow) (v : server) (r : voteRecord),
  rowVote (putVoteInRow row v r) v = r
assumption [putVoteInRowOther] ∀ (row : voteRow) (v n : server) (r : voteRecord),
  n ≠ v → rowVote (putVoteInRow row v r) n = rowVote row n

assumption [txnLengthNonneg] ∀ s : txnSeq, 0 ≤ TSeq.len s
assumption [txnEmptyLength] TSeq.len (TSeq.empty : txnSeq) = 0
assumption [txnExtensional] ∀ s t : txnSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [txnSingletonLength] ∀ x : txn, TSeq.len (txnSingleton x) = 1
assumption [txnSingletonEntry] ∀ x : txn, TSeq.nth (txnSingleton x) 1 = x
assumption [txnConcatLength] ∀ s t : txnSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [txnConcatLeft] ∀ (s t : txnSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [txnConcatRight] ∀ (s t : txnSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [txnTailLength] ∀ s : txnSeq, TSeq.len (TSeq.tail s) = nonnegativeLength (TSeq.len s - 1)
assumption [txnTailEntry] ∀ (s : txnSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

assumption [msgLengthNonneg] ∀ s : msgSeq, 0 ≤ TSeq.len s
assumption [msgEmptyLength] TSeq.len (TSeq.empty : msgSeq) = 0
assumption [msgExtensional] ∀ s t : msgSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [msgSingletonLength] ∀ x : message, TSeq.len (msgSingleton x) = 1
assumption [msgSingletonEntry] ∀ x : message, TSeq.nth (msgSingleton x) 1 = x
assumption [msgConcatLength] ∀ s t : msgSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [msgConcatLeft] ∀ (s t : msgSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [msgConcatRight] ∀ (s t : msgSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [msgTailLength] ∀ s : msgSeq, TSeq.len (TSeq.tail s) = nonnegativeLength (TSeq.len s - 1)
assumption [msgTailEntry] ∀ (s : msgSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

assumption [notifLengthNonneg] ∀ s : notifSeq, 0 ≤ TSeq.len s
assumption [notifEmptyLength] TSeq.len (TSeq.empty : notifSeq) = 0
assumption [notifExtensional] ∀ s t : notifSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [notifSingletonLength] ∀ x : notification, TSeq.len (notifSingleton x) = 1
assumption [notifSingletonEntry] ∀ x : notification, TSeq.nth (notifSingleton x) 1 = x
assumption [notifConcatLength] ∀ s t : notifSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [notifConcatLeft] ∀ (s t : notifSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [notifConcatRight] ∀ (s t : notifSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [notifTailLength] ∀ s : notifSeq, TSeq.len (TSeq.tail s) = nonnegativeLength (TSeq.len s - 1)
assumption [notifTailEntry] ∀ (s : notifSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

assumption [zxidLengthNonneg] ∀ s : zxidSeq, 0 ≤ TSeq.len s
assumption [zxidEmptyLength] TSeq.len (TSeq.empty : zxidSeq) = 0
assumption [zxidExtensional] ∀ s t : zxidSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [zxidSingletonLength] ∀ x : Zxid, TSeq.len (zxidSingleton x) = 1
assumption [zxidSingletonEntry] ∀ x : Zxid, TSeq.nth (zxidSingleton x) 1 = x
assumption [zxidConcatLength] ∀ s t : zxidSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [zxidConcatLeft] ∀ (s t : zxidSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [zxidConcatRight] ∀ (s t : zxidSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)

assumption [txn_fields] ∀ x0 x1 x2 x3,
  txnZxid (makeTxn x0 x1 x2 x3) = x0 ∧
  txnValue (makeTxn x0 x1 x2 x3) = x1 ∧
  txnAckSid (makeTxn x0 x1 x2 x3) = x2 ∧
  txnEpoch (makeTxn x0 x1 x2 x3) = x3
assumption [txn_eta] ∀ r, makeTxn (txnZxid r) (txnValue r) (txnAckSid r) (txnEpoch r) = r

assumption [message_fields] ∀ x0 x1 x2 x3 x4 x5 x6,
  msgType (makeMessage x0 x1 x2 x3 x4 x5 x6) = x0 ∧
  msgZxid (makeMessage x0 x1 x2 x3 x4 x5 x6) = x1 ∧
  msgData (makeMessage x0 x1 x2 x3 x4 x5 x6) = x2 ∧
  msgEpoch (makeMessage x0 x1 x2 x3 x4 x5 x6) = x3 ∧
  msgTruncZxid (makeMessage x0 x1 x2 x3 x4 x5 x6) = x4 ∧
  msgSnapZxid (makeMessage x0 x1 x2 x3 x4 x5 x6) = x5 ∧
  msgSnapshot (makeMessage x0 x1 x2 x3 x4 x5 x6) = x6
assumption [message_eta] ∀ r, makeMessage (msgType r) (msgZxid r) (msgData r) (msgEpoch r) (msgTruncZxid r) (msgSnapZxid r) (msgSnapshot r) = r

assumption [vote_fields] ∀ x0 x1 x2 x3,
  voteLeader (makeVote x0 x1 x2 x3) = x0 ∧
  voteLeaderValid (makeVote x0 x1 x2 x3) = x1 ∧
  voteZxid (makeVote x0 x1 x2 x3) = x2 ∧
  voteEpoch (makeVote x0 x1 x2 x3) = x3
assumption [vote_eta] ∀ r, makeVote (voteLeader r) (voteLeaderValid r) (voteZxid r) (voteEpoch r) = r

assumption [voteRecord_fields] ∀ x0 x1 x2 x3,
  recordVote (makeVoteRecord x0 x1 x2 x3) = x0 ∧
  recordRound (makeVoteRecord x0 x1 x2 x3) = x1 ∧
  recordState (makeVoteRecord x0 x1 x2 x3) = x2 ∧
  recordVersion (makeVoteRecord x0 x1 x2 x3) = x3
assumption [voteRecord_eta] ∀ r, makeVoteRecord (recordVote r) (recordRound r) (recordState r) (recordVersion r) = r

assumption [notification_fields] ∀ x0 x1 x2 x3 x4,
  notificationType (makeNotification x0 x1 x2 x3 x4) = x0 ∧
  notificationSource (makeNotification x0 x1 x2 x3 x4) = x1 ∧
  notificationState (makeNotification x0 x1 x2 x3 x4) = x2 ∧
  notificationRound (makeNotification x0 x1 x2 x3 x4) = x3 ∧
  notificationVote (makeNotification x0 x1 x2 x3 x4) = x4
assumption [notification_eta] ∀ r, makeNotification (notificationType r) (notificationSource r) (notificationState r) (notificationRound r) (notificationVote r) = r

assumption [connection_fields] ∀ x0 x1 x2 x3,
  connectionSid (makeConnection x0 x1 x2 x3) = x0 ∧
  connectionSidValid (makeConnection x0 x1 x2 x3) = x1 ∧
  connectionSyncMode (makeConnection x0 x1 x2 x3) = x2 ∧
  connectionNewLeaderReceived (makeConnection x0 x1 x2 x3) = x3
assumption [connection_eta] ∀ r, makeConnection (connectionSid r) (connectionSidValid r) (connectionSyncMode r) (connectionNewLeaderReceived r) = r

assumption [proposal_fields] ∀ x0 x1 x2 x3,
  proposalSource (makeProposal x0 x1 x2 x3) = x0 ∧
  proposalEpoch (makeProposal x0 x1 x2 x3) = x1 ∧
  proposalZxid (makeProposal x0 x1 x2 x3) = x2 ∧
  proposalData (makeProposal x0 x1 x2 x3) = x3
assumption [proposal_eta] ∀ r, makeProposal (proposalSource r) (proposalEpoch r) (proposalZxid r) (proposalData r) = r


-- `ZkV3_7_0Model!MaxEpochNat == MAXEPOCH \in Nat \ {0}`.
assumption [maxEpochNat] MAXEPOCH ≥ 1
-- `Value == Nat`.
assumption [requestValueNat] RequestValue ≥ 0
assumption [emptySetDef] ∀ (N : server), ¬ FinSet.mem N (FinSet.empty : serverSet)
assumption [allServersDef] ∀ (N : server), FinSet.mem N allServers
assumption [setAddDef] ∀ (S : serverSet) (X N : server),
  FinSet.mem N (FinSet.insert X S) ↔ (N = X ∨ FinSet.mem N S)
-- Set extensionality: a `serverSet` value is determined by its members.
assumption [serverSetExt] ∀ (S T : serverSet),
  (∀ (N : server), FinSet.mem N S ↔ FinSet.mem N T) → S = T
-- `IdCompare` is a strict total order on `Server`.
assumption [idIrreflexive] ∀ (N : server), ¬ idGreater N N
assumption [idTransitive] ∀ (A B C : server),
  idGreater A B → idGreater B C → idGreater A C
assumption [idTotal] ∀ (A B : server), A ≠ B → (idGreater A B ∨ idGreater B A)
-- `epochIdx` is a bijection from `epoch` onto `1..MAXEPOCH`; `onto` is
assumption [epochIdxRange] ∀ (E : epoch), 1 ≤ epochIdx E ∧ epochIdx E ≤ MAXEPOCH
assumption [epochIdxInjective] ∀ (E F : epoch), epochIdx E = epochIdx F → E = F
assumption [epochIdxOnto] ∀ k : Int, 0 ≤ k → k < MAXEPOCH → ∃ (E : epoch), epochIdx E = k + 1

/- `ZkV3_7_0Defs!TxnEqual` — compares `zxid` and `value` only. -/
theory ghost function txnEqual (t1 t2 : txn) : Bool :=
  zxidEqual (txnZxid t1) (txnZxid t2) && (txnValue t1) == (txnValue t2)

/- `FastLeaderElection!InitialVote`. -/
theory ghost function initialVote : vote :=
  (makeVote nullServer false zeroZxid 0)

/- `FastLeaderElection!InitialVotes` (`ZkV3_7_0Model.tla`). -/
theory ghost function initialVotes : voteRecord :=
  (makeVoteRecord initialVote 0 SrvState.LOOKING 0)

theory ghost function nullVoteSaysLeading (row : voteRow) : Bool :=
  voteLeaderValid (recordVote (readNullVote row)) &&
    (if recordState (readNullVote row) = SrvState.LEADING then true else false)

/- `FastLeaderElection!Put` (and `RvPut`) on one `receiveVotes`/
`outOfElection` entry. -/
theory ghost function putRec (old : voteRecord) (mvote : vote) (mround : Int) (mstate : SrvState) : voteRecord :=
  if (recordRound old) < mround then
    (makeVoteRecord mvote mround mstate 1)
  else if (recordRound old) = mround then
    (makeVoteRecord mvote ((recordRound old)) mstate ((recordVersion old) + 1))
  else old

theory ghost function noneNotif : notification :=
  (makeNotification NotifType.NONE nullServer SrvState.LOOKING 0 initialVote)

/- `ZkV3_7_0Model!InitialConnectInfo` without its `backup` field, which is
`[history |-> <<BootstrapTxn>>, committed |-> bootstrapCursor]`. -/
theory ghost function initialConnectInfo : connection :=
  (makeConnection nullServer false SyncMode.NONE false)

/- `FastLeaderElection!BootstrapTxn`, given the value of `Server` as a
`serverSet`. -/
theory ghost function bootstrapTxn (all : serverSet) : txn :=
  (makeTxn bootstrapZxid 0 all 0)

/- `FastLeaderElection!VoteEqual`. -/
theory ghost function voteEqual (v1 : vote) (r1 : Int) (v2 : vote) (r2 : Int) : Bool :=
  ((voteLeaderValid v1) == (voteLeaderValid v2))
  && ((if voteLeaderValid v1 then false else true) || (voteLeader v1) == (voteLeader v2))
  && zxidEqual (voteZxid v1) (voteZxid v2) && (voteEpoch v1) == (voteEpoch v2) && r1 == r2

-- Source transaction reads are total, including outside 1..Len(his).
theory ghost function readTxn (his : txnSeq) (i : Int) : txn :=
  if 1 ≤ i ∧ i ≤ TSeq.len his then TSeq.nth his i else outOfRangeTxn his i

theory ghost function indexOfZxid (his : txnSeq) (z : Zxid) : Int :=
  if TSeq.len his = 0 then 0 else
    let idx := zxidToIndex his z
    if idx ≤ TSeq.len his then idx else indexOfZxidHelper his z 1 (TSeq.len his)

theory ghost function lastOfHistory (his : txnSeq) : Cursor :=
  if TSeq.len his = 0 then zeroCursor else
    { index := TSeq.len his, zxid := txnZxid (TSeq.nth his (TSeq.len his)) }

theory ghost function queuePackets (his : txnSeq) (cur committed endIdx : Int) : msgSeq :=
  if endIdx < cur then (TSeq.empty : msgSeq)
  else if endIdx < 0 then outOfRangeQueue his cur committed endIdx
  else if 1 ≤ cur then packetsFrom his cur committed endIdx
  else TSeq.concat (outOfRangeQueue his cur committed (-1)) (packetsFrom his 0 committed endIdx)

theory ghost function syncMsgsOf (his : txnSeq) (zab : ZbState) (lastCommittedIdx acceptedEpoch : Int)
    (lastSeenZxid : Zxid) (lastSeenIndex : Int) (mode : MsgType) : msgSeq :=
  let lastCommittedIndex := if zab = ZbState.BROADCAST then lastCommittedIdx else TSeq.len his
  let lastProposedIndex := TSeq.len his
  let queueOrigin := if lastSeenIndex ≥ lastProposedIndex then (TSeq.empty : msgSeq) else
    queuePackets his (lastSeenIndex + 1) lastCommittedIndex lastProposedIndex
  let snapshot := if lastSeenIndex ≤ 0 then (TSeq.empty : txnSeq) else txnSlice his 1 lastSeenIndex
  let syncMsg : message :=
    if mode = MsgType.TRUNC then
      (makeMessage MsgType.TRUNC zeroZxid noData noEpoch lastSeenZxid zeroZxid (TSeq.empty : txnSeq))
    else if mode = MsgType.DIFF then
      (makeMessage MsgType.DIFF lastSeenZxid noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
    else
      (makeMessage MsgType.SNAP zeroZxid noData noEpoch zeroZxid lastSeenZxid snapshot)
  let newLeaderMsg : message :=
    (makeMessage MsgType.NEWLEADER ({ epoch := acceptedEpoch, counter := 0 }) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
  TSeq.concat (TSeq.concat (msgSingleton syncMsg) queueOrigin) (msgSingleton newLeaderMsg)

-- Unfold these helpers before SMT translates their generated theory arguments.
attribute [local smtSimp] id_eq instIsSubReaderOfRefl.readFrom_id
attribute [local nextSimp, local smtSimp]
  txnEqual initialVote initialVotes nullVoteSaysLeading putRec noneNotif
  initialConnectInfo bootstrapTxn voteEqual readTxn indexOfZxid lastOfHistory
  queuePackets syncMsgsOf

-- Seq(SubSeq) keeps the source bounds even if they extend past DOMAIN his.
assumption [txnSliceLength] ∀ (his : txnSeq) (lo hi : Int),
  TSeq.len (txnSlice his lo hi) = nonnegativeLength (hi - lo + 1)
assumption [txnSliceEntry] ∀ (his : txnSeq) (lo hi k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  TSeq.nth (txnSlice his lo hi) k = readTxn his (lo + k - 1)
assumption [txnSetLength] ∀ (his : txnSeq) (k : Int) (t : txn),
  TSeq.len (txnSet his k t) = TSeq.len his
assumption [txnSetEntry] ∀ (his : txnSeq) (k i : Int) (t : txn), 1 ≤ i → i ≤ TSeq.len his →
  TSeq.nth (txnSet his k t) i = if i = k then t else TSeq.nth his i

assumption [resetAckLength] ∀ (his : txnSeq) (s : server), TSeq.len (resetAckSids his s) = TSeq.len his
assumption [resetAckEntry] ∀ (his : txnSeq) (s : server) (i : Int), 1 ≤ i → i ≤ TSeq.len his →
  let t := TSeq.nth his i
  TSeq.nth (resetAckSids his s) i = makeTxn (txnZxid t) (txnValue t) (FinSet.insert s FinSet.empty) (txnEpoch t)
assumption [addAckLength] ∀ (his : txnSeq) (bound : Int) (s : server), TSeq.len (addPrefixAck his bound s) = TSeq.len his
assumption [addAckEntry] ∀ (his : txnSeq) (bound : Int) (s : server) (i : Int), 1 ≤ i → i ≤ TSeq.len his →
  let t := TSeq.nth his i
  TSeq.nth (addPrefixAck his bound s) i =
    if i ≤ bound then makeTxn (txnZxid t) (txnValue t) (FinSet.insert s (txnAckSid t)) (txnEpoch t) else t

assumption [ackBatchesLength] ∀ packets : txnSeq, TSeq.len (ackInBatches packets) = TSeq.len packets
assumption [ackBatchesEntry] ∀ (packets : txnSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len packets →
  TSeq.nth (ackInBatches packets) i =
    makeMessage MsgType.ACK (txnZxid (TSeq.nth packets i)) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq)

-- `F[n]` over nonnegative positions. At n = 0, the recursive predecessor
-- is outside Nat and is handled by queuePackets's fixed prefix.
assumption [packetsFromBelow] ∀ (his : txnSeq) (lo committed hi : Int), hi < lo →
  packetsFrom his lo committed hi = (TSeq.empty : msgSeq)
assumption [packetsFromStep] ∀ (his : txnSeq) (lo committed hi : Int), lo ≤ hi →
  let t := readTxn his hi
  let p := msgSingleton (makeMessage MsgType.PROPOSAL (txnZxid t) (txnValue t) noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
  let c := msgSingleton (makeMessage MsgType.COMMIT (txnZxid t) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
  packetsFrom his lo committed hi =
    TSeq.concat (packetsFrom his lo committed (hi - 1)) (if hi ≤ committed then TSeq.concat p c else p)

-- Rank counts the retained notifications in the first k positions.
assumption [notifRankZero] ∀ q : notifSeq, notifRank q 0 = 0
assumption [notifRankStep] ∀ (q : notifSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len q →
  notifRank q i = notifRank q (i - 1) + if notificationType (TSeq.nth q i) ≠ NotifType.NONE then 1 else 0
assumption [removeNoneLength] ∀ q : notifSeq, TSeq.len (removeNone q) = notifRank q (TSeq.len q)
assumption [removeNoneEntry] ∀ (q : notifSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len q →
  notificationType (TSeq.nth q i) ≠ NotifType.NONE →
  TSeq.nth (removeNone q) (notifRank q i) = TSeq.nth q i

theory ghost relation matchesZxid (his : txnSeq) (z : Zxid) (i : Int) :=
  1 ≤ i ∧ i ≤ TSeq.len his ∧ zxidEqual (txnZxid (TSeq.nth his i)) z

assumption [zxidIndexZero] ∀ (his : txnSeq) (z : Zxid), zxidEqual z zeroZxid → zxidToIndex his z = 0
assumption [zxidIndexAbsent] ∀ (his : txnSeq) (z : Zxid), ¬ zxidEqual z zeroZxid →
  (¬ ∃ i : Int, matchesZxid his z i) → zxidToIndex his z = TSeq.len his + 1
assumption [zxidIndexUnique] ∀ (his : txnSeq) (z : Zxid) (i : Int), ¬ zxidEqual z zeroZxid →
  matchesZxid his z i → (∀ j : Int, matchesZxid his z j → j = i) → zxidToIndex his z = i
assumption [zxidIndexDuplicate] ∀ (his : txnSeq) (z : Zxid) (i j : Int), ¬ zxidEqual z zeroZxid →
  matchesZxid his z i → matchesZxid his z j → i ≠ j → zxidToIndex his z = (-1 : Int)

theory ghost relation greaterIndex (his : txnSeq) (z : Zxid) (lo hi i : Int) :=
  lo ≤ i ∧ i ≤ hi ∧ zxidCompare (txnZxid (TSeq.nth his i)) z

assumption [indexOfZxidAbsent] ∀ (his : txnSeq) (z : Zxid) (lo hi : Int),
  (¬ ∃ i : Int, greaterIndex his z lo hi i) → indexOfZxidHelper his z lo hi = hi
assumption [indexOfZxidLeast] ∀ (his : txnSeq) (z : Zxid) (lo hi i : Int),
  greaterIndex his z lo hi i → (∀ j : Int, greaterIndex his z lo hi j → i ≤ j) →
  indexOfZxidHelper his z lo hi = i - 1

theory ghost relation ackIndex (his : txnSeq) (s : server) (i : Int) :=
  1 ≤ i ∧ i ≤ TSeq.len his ∧ FinSet.mem s (txnAckSid (TSeq.nth his i))

assumption [ackIndexAbsent] ∀ (his : txnSeq) (s : server),
  (¬ ∃ i : Int, ackIndex his s i) → lastAckIndexFromFollower his s = (-1 : Int)
assumption [ackIndexGreatest] ∀ (his : txnSeq) (s : server) (i : Int),
  ackIndex his s i → (∀ j : Int, ackIndex his s j → j ≤ i) → lastAckIndexFromFollower his s = i

assumption [txnsAndCommittedMatchDef] ∀ (txns : txnSeq) (committed : zxidSeq),
  txnsAndCommittedMatch txns committed ↔
    TSeq.len committed ≤ TSeq.len txns ∧
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len committed →
      zxidEqual (txnZxid (TSeq.nth txns (TSeq.len txns - TSeq.len committed + i))) (TSeq.nth committed i)

assumption [hasTxnPayloadDef] ∀ (his : txnSeq) (z : Zxid) (v : Int),
  hasTxnPayload his z v ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len his ∧
    z = txnZxid (TSeq.nth his i) ∧ v = txnValue (TSeq.nth his i)

assumption [setCardNonneg] ∀ s : serverSet, 0 ≤ FinSet.card s
assumption [setIndexRange] ∀ (s : serverSet) (x : server),
  FinSet.mem x s → 0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s
assumption [setIndexInverse] ∀ (s : serverSet) (x : server), FinSet.mem x s → setAt s (setIndex s x) = x
assumption [setIndexOnto] ∀ (s : serverSet) (k : Int), 0 ≤ k → k < FinSet.card s →
  FinSet.mem (setAt s k) s ∧ setIndex s (setAt s k) = k

theory ghost relation isQuorum (s : serverSet) :=
  FinSet.card s * 2 > FinSet.card allServers

-- Every subset of the finite server carrier is available by FinSet.empty/FinSet.insert.
-- A majority subset of a set exists exactly when the set itself is a majority.
ghost relation hasReceiveVotesQuorum (i forced : server) (v : vote) (r : Int) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q →
    n = forced ∨ voteEqual (recordVote ((rowVote (receiveVoteRows i) n))) (recordRound ((rowVote (receiveVoteRows i) n))) v r

ghost relation hasOutOfElectionQuorum (i forced : server) (v : vote) (r : Int) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q →
    n = forced ∨ voteEqual (recordVote ((rowVote (outOfElectionRows i) n))) (recordRound ((rowVote (outOfElectionRows i) n))) v r

ghost relation hasRemainingLearnersQuorum (leader leaving : server) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q → learners leader n ∧ n ≠ leaving

ghost relation hasConnectingQuorum (i : server) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q → (connecting i n).present

ghost relation hasElectingQuorum (i : server) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q → (electing i n).present ∧ (electing i n).inQuorum

ghost relation hasAckldQuorum (i : server) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q → (ackldRecv i n).present

ghost relation hasBroadcastQuorum (i : server) :=
  ∃ q : serverSet, isQuorum q ∧ ∀ n : server, FinSet.mem n q → n = i ∨ (forwarding i n ∧ zabState n = ZbState.BROADCAST)

after_init {
  state S := SrvState.LOOKING
  currentEpoch S := (0 : Int)
  lastProcessed S := ({ index := 1, zxid := bootstrapZxid } : Cursor)
  history S := txnSingleton (makeTxn bootstrapZxid (0 : Int) allServers (0 : Int))
  -- `currentVote = [s |-> SelfVote(s)]`, evaluated against the initial
  -- `lastProcessed` and `currentEpoch` above.
  currentVote S := ((makeVote S true bootstrapZxid ((0 : Int))) : vote)
  logicalClock S := (0 : Int)
  receiveVoteRows S := constantVoteRow initialVotes
  outOfElectionRows S := constantVoteRow initialVotes
  recvQueue S := ((TSeq.empty : notifSeq) : notifSeq)
  waitNotmsg S := false
  leadingVoteSet S T := false
  electionMsgs S D := ((TSeq.empty : notifSeq) : notifSeq)
  zabState S := ZbState.ELECTION
  acceptedEpoch S := (0 : Int)
  lastCommitted S := ({ index := 1, zxid := bootstrapZxid } : Cursor)
  lastSnapshot S := (zeroCursor : Cursor)
  initialHistory S := txnSingleton (makeTxn bootstrapZxid (0 : Int) allServers (0 : Int))
  learners S T := false
  connecting S T := (absentConn : ConnInfo)
  electing S T := (absentElect : ElectInfo)
  ackldRecv S T := (absentConn : ConnInfo)
  forwarding S T := false
  tempMaxEpoch S := (0 : Int)
  connectInfo S := (initialConnectInfo : connection)
  backupHistory S := (txnSingleton (bootstrapTxn allServers))
  backupCommitted S := (bootstrapCursor : Cursor)
  packetsSyncNotCommitted S := ((TSeq.empty : txnSeq) : txnSeq)
  packetsSyncCommitted S := ((TSeq.empty : zxidSeq) : zxidSeq)
  msgs S D := ((TSeq.empty : msgSeq) : msgSeq)
  online S := true
  partition S T := false
  epochLeader E S := false
  -- `BootstrapProposalMsgs`: one record per server.
  proposalMsgsLog P := (proposalEpoch P) = 0 ∧ (proposalZxid P) = bootstrapZxid ∧ (proposalData P) = 0
}

/-! ## Derived operators that read the module state

These mirror `ZkV3_7_0Model.tla` operators that are defined in terms of the
variables, so they are `ghost` declarations rather than Lean functions. -/

-- `FastLeaderElection!TotalOrderPredicate`. Only valid server IDs use the
-- strict server order. Missing IdTable entries for NullPoint have fixed but
-- unconstrained comparison results; no order law is imposed on those reads.
theory ghost relation totalOrderPred (v1 : vote) (v2 : vote) :=
  (voteEpoch v1) > (voteEpoch v2)
  ∨ ((voteEpoch v1) = (voteEpoch v2)
     ∧ (zxidCompare (voteZxid v1) (voteZxid v2)
        ∨ (zxidEqual (voteZxid v1) (voteZxid v2) ∧
          (if (voteLeaderValid v1) then
            if (voteLeaderValid v2) then idGreater (voteLeader v1) (voteLeader v2) else gtNull (voteLeader v1)
           else if (voteLeaderValid v2) then nullGt (voteLeader v2) else nullNull))))

-- `ZkV3_7_0Model!LastProposed`.
ghost function lastProposedOf (i : server) : Cursor := lastOfHistory (history i)

-- `ZkV3_7_0Model!LastQueued`.
ghost function lastQueuedOf (i : server) : Cursor :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    lastOfHistory (history i)
  else
    let packetsInSync := packetsSyncNotCommitted i
    let lenSync := TSeq.len packetsInSync
    if lenSync = 0 then lastOfHistory (history i)
    else { index := TSeq.len (history i) + lenSync,
           zxid := (txnZxid (readTxn packetsInSync lenSync)) }

-- `ZkV3_7_0Model!LastCommitted`.
ghost function lastCommittedOf (i : server) : Cursor :=
  if zabState i = ZbState.BROADCAST then lastCommitted i
  else if state i = SrvState.LEADING then
    let lastInitialIndex := TSeq.len (initialHistory i)
    if lastInitialIndex = 0 then zeroCursor
    else { index := lastInitialIndex,
           zxid := (txnZxid (readTxn (history i) lastInitialIndex)) }
  else if state i = SrvState.FOLLOWING then
    let completeHis := TSeq.concat (history i) (packetsSyncNotCommitted i)
    let packetsCommitted := packetsSyncCommitted i
    let lenCommitted := TSeq.len packetsCommitted
    if lenCommitted = 0 then
      let lastIndex := TSeq.len (history i)
      let lastInitialIndex := TSeq.len (initialHistory i)
      if lastIndex = lastInitialIndex then
        (if lastIndex = 0 then zeroCursor
         else { index := lastIndex,
                zxid := (txnZxid (readTxn (history i) lastIndex)) })
      else if lastInitialIndex < (lastCommitted i).index then lastCommitted i
      else if lastInitialIndex = 0 then zeroCursor
      else { index := lastInitialIndex,
             zxid := (txnZxid (readTxn (history i) lastInitialIndex)) }
    else
      let z := TSeq.nth packetsCommitted lenCommitted
      { index := zxidToIndex completeHis z, zxid := z }
  else lastCommitted i

-- `ZkV3_7_0Model!TxnWithIndex`.
ghost function txnWithIndexOf (i : server) (idx : Int) : txn :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    readTxn (history i) idx
  else readTxn (TSeq.concat (history i) (packetsSyncNotCommitted i)) idx

-- `ZkV3_7_0Model!PendingTxns`.
ghost function pendingTxnsOf (i : server) : txnSeq :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    txnSlice (history i) ((lastCommitted i).index + 1) (TSeq.len (history i))
  else
    let completeHis := TSeq.concat (history i) (packetsSyncNotCommitted i)
    if TSeq.len (packetsSyncCommitted i) = 0 then
      txnSlice completeHis (TSeq.len (history i) + 1) (TSeq.len completeHis)
    else txnSlice completeHis ((lastCommittedOf i).index + 1)
           (TSeq.len completeHis)

-- `ZkV3_7_0Model!CommittedTxns`.
ghost function committedTxnsOf (i : server) : txnSeq :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    txnSlice (history i) 1 (lastCommitted i).index
  else
    let completeHis := TSeq.concat (history i) (packetsSyncNotCommitted i)
    if TSeq.len (packetsSyncCommitted i) = 0 then history i
    else txnSlice completeHis 1 (lastCommittedOf i).index

attribute [local nextSimp, local smtSimp]
  lastProposedOf lastQueuedOf lastCommittedOf txnWithIndexOf pendingTxnsOf committedTxnsOf

/-! ## Message helpers

`msgs[i][j]` and `electionMsgs[i][j]` are the channels from `i` to `j`.
Veil statements run in sequence while TLA+ conjuncts are simultaneous, so
where a TLA+ helper reads a primed variable the corresponding update is
performed before the helper below. -/

procedure Send (i : server) (j : server) (m : message) {
  msgs i j := TSeq.concat (msgs i j) (msgSingleton m)
}

procedure SendPackets (i : server) (j : server) (ms : msgSeq) {
  msgs i j := TSeq.concat (msgs i j) ms
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i][j] = msgs[i][j] \o ms]`:
-- both right-hand sides read the old `msgs`, so `oldIJ` is bound first (when
-- `i = j` the second update overrides the first, as in TLA+).
procedure DiscardAndSendPackets (i : server) (j : server)
    (ms : msgSeq) {
  let oldIJ := msgs i j
  msgs j i := TSeq.tail (msgs j i)
  msgs i j := TSeq.concat oldIJ ms
}

procedure Discard (i : server) (j : server) {
  if msgs i j ≠ (TSeq.empty : msgSeq) then
    msgs i j := TSeq.tail (msgs i j)
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i][j] = Append(msgs[i][j], m)]`;
-- `oldIJ` as in `DiscardAndSendPackets`.
procedure Reply (i : server) (j : server) (m : message) {
  let oldIJ := msgs i j
  msgs j i := TSeq.tail (msgs j i)
  msgs i j := TSeq.concat oldIJ (msgSingleton m)
}

procedure Clean (i : server) (j : server) {
  msgs j i := ((TSeq.empty : msgSeq) : msgSeq)
  msgs i j := ((TSeq.empty : msgSeq) : msgSeq)
}

-- `CleanInputBuffer(i)`. Its only upstream call passes `{i}` and is
-- therefore a no-op (`NodeCrash`); the procedure is kept to mirror the
-- operator but is not called.
procedure CleanInputBufferOne (i : server) {
  msgs S i := ((TSeq.empty : msgSeq) : msgSeq)
}

-- `Broadcast(i, m)`: every `forwarding[i]` member other than `i`.
procedure Broadcast (i : server) (m : message) {
  msgs i V := if forwarding i V ∧ V ≠ i then TSeq.concat (msgs i V) (msgSingleton m) else msgs i V
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i] = [v \in Server |-> ...]]`:
-- the row update reads the old row, and when `j = i` it replaces the row the
-- `Tail` was written into.  So the row is updated first and the `Tail` is
-- applied only when `j ≠ i`; for the same reason in the next two procedures.
procedure DiscardAndBroadcast (i : server) (j : server) (m : message) {
  msgs i V := if forwarding i V ∧ V ≠ i then TSeq.concat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := TSeq.tail (msgs j i)
}

-- `DiscardAndBroadcastLEADERINFO`: the connected `connecting'` sids that are
-- learners of `i`.
procedure DiscardAndBroadcastConnecting (i : server) (j : server)
    (m : message) {
  msgs i V := if (connecting i V).present ∧ (connecting i V).connected
                 ∧ learners i V ∧ V ≠ i
              then TSeq.concat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := TSeq.tail (msgs j i)
}

-- `DiscardAndBroadcastUPTODATE`: the connected `ackldRecv'` sids.
procedure DiscardAndBroadcastAckld (i : server) (j : server)
    (m : message) {
  msgs i V := if (ackldRecv i V).present ∧ (ackldRecv i V).connected
                 ∧ learners i V ∧ V ≠ i
              then TSeq.concat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := TSeq.tail (msgs j i)
}

procedure BroadcastNotmsg (i : server) (m : notification) {
  electionMsgs i V := if V ≠ i then TSeq.concat (electionMsgs i V) (notifSingleton m) else electionMsgs i V
}

procedure DiscardNotmsg (i : server) (j : server) {
  electionMsgs i j :=
    if electionMsgs i j ≠ (TSeq.empty : notifSeq) then TSeq.tail (electionMsgs i j)
    else ((TSeq.empty : notifSeq) : notifSeq)
}

-- `[electionMsgs EXCEPT ![i][j] = Append(electionMsgs[i][j], m),
--                        ![j][i] = Tail(electionMsgs[j][i])]`: both read the
-- old value, so `oldJI` is bound first.
procedure ReplyNotmsg (i : server) (j : server) (m : notification) {
  let oldJI := electionMsgs j i
  electionMsgs i j := TSeq.concat (electionMsgs i j) (notifSingleton m)
  electionMsgs j i := TSeq.tail oldJI
}

/-! ## Server-state helpers -/

-- `ZkV3_7_0Model!FollowerShutdown(i)`.  Its guard `state[i] \in
-- {LEADING, FOLLOWING}` holds at every call site, each of which requires
-- `IsFollower(i)` (a `require` inside a procedure would be an assertion, so
-- guards stay in the calling actions).  `RecoverIncompleteSnapshot({i})`
-- comes first: it reads the old `connectInfo[i]`, and `lastProcessed'` is
-- `EndOfHistory(history'[i])`, the recovered history (`EndOfHistory` is
-- `lastOfHistory`).  `lastProcessed`, `logicalClock` and `currentVote` are
-- then read primed, as upstream does.
procedure FollowerShutdown (i : server) {
  if (connectionSyncMode (connectInfo i)) = SyncMode.SNAP then
    history i := backupHistory i
    lastCommitted i := backupCommitted i
  state i := SrvState.LOOKING
  lastProcessed i := lastOfHistory (history i)
  logicalClock i := (logicalClock i + 1 : Int)
  currentVote i := ((makeVote i true ((lastProcessed i).zxid) (currentEpoch i)) : vote)
  receiveVoteRows i := constantVoteRow initialVotes
  outOfElectionRows i := constantVoteRow initialVotes
  recvQueue i := ((TSeq.empty : notifSeq) : notifSeq)
  waitNotmsg i := false
  leadingVoteSet i T := false
  BroadcastNotmsg i (makeNotification NotifType.NOTIFICATION i SrvState.LOOKING (logicalClock i) (currentVote i))
  zabState i := ZbState.ELECTION
  -- `connectInfo' = InitialConnectInfo`, whose `backup` is the bootstrap one.
  connectInfo i := (initialConnectInfo : connection)
  backupHistory i := (txnSingleton (bootstrapTxn allServers))
  backupCommitted i := (bootstrapCursor : Cursor)
}

-- `ZkV3_7_0Model!LeaderShutdown(i)` = `ZabTimeoutInCluster({i} \union
-- learners[i])` plus the `learners`/`forwarding` reset.  `learners[i]` is
-- cleared last because the earlier updates read it, while TLA+ evaluates them
-- all against the old state.  `RecoverIncompleteSnapshot(cluster)` comes
-- first: it reads the old `connectInfo`, and `lastProcessed'` reads
-- `history'`.
procedure LeaderShutdown (i : server) {
  history SS := if (SS = i ∨ learners i SS) ∧ (connectionSyncMode (connectInfo SS)) = SyncMode.SNAP
                then backupHistory SS else history SS
  lastCommitted SS := if (SS = i ∨ learners i SS)
                         ∧ (connectionSyncMode (connectInfo SS)) = SyncMode.SNAP
                      then backupCommitted SS else lastCommitted SS
  state SS := if SS = i ∨ learners i SS then SrvState.LOOKING else state SS
  lastProcessed SS := if SS = i ∨ learners i SS then lastOfHistory (history SS)
                      else lastProcessed SS
  logicalClock SS := (if SS = i ∨ learners i SS then logicalClock SS + 1
                     else logicalClock SS : Int)
  currentVote SS := if SS = i ∨ learners i SS
                    then ((makeVote SS true ((lastProcessed SS).zxid) (currentEpoch SS)) : vote)
                    else currentVote SS
  receiveVoteRows SS := if SS = i ∨ learners i SS then constantVoteRow initialVotes
                        else receiveVoteRows SS
  outOfElectionRows SS := if SS = i ∨ learners i SS then constantVoteRow initialVotes
                          else outOfElectionRows SS
  recvQueue SS := if SS = i ∨ learners i SS then (notifSingleton noneNotif)
                  else recvQueue SS
  waitNotmsg SS := if SS = i ∨ learners i SS then false else waitNotmsg SS
  leadingVoteSet SS T := if SS = i ∨ learners i SS then false
                         else leadingVoteSet SS T
  zabState SS := if SS = i ∨ learners i SS then ZbState.ELECTION else zabState SS
  connectInfo SS := if SS = i ∨ learners i SS
                    then (initialConnectInfo : connection)
                    else connectInfo SS
  backupHistory SS := if SS = i ∨ learners i SS
                      then (txnSingleton (bootstrapTxn allServers))
                      else backupHistory SS
  backupCommitted SS := if SS = i ∨ learners i SS then (bootstrapCursor : Cursor)
                        else backupCommitted SS
  msgs SS V := if V = i ∨ learners i V then ((TSeq.empty : msgSeq) : msgSeq)
               else msgs SS V
  learners i T := false
  forwarding i T := false
}

-- `ZkV3_7_0Model!RemoveLearner(i, j)`.
procedure RemoveLearner (i : server) (j : server) {
  learners i j := false
  if forwarding i j then
    forwarding i j := false
  if (electing i j).present then
    electing i j := ({ present := true, peerLastZxid := minusOneZxid,
                       inQuorum := (electing i j).inQuorum } : ElectInfo)
  if (connecting i j).present then
    connecting i j := ({ present := true, connected := false } : ConnInfo)
  if (ackldRecv i j).present then
    ackldRecv i j := ({ present := true, connected := false } : ConnInfo)
}

-- `ZkV3_7_0Model!ZabTurnToLeading(i)`; `history'[i]` is the current history.
procedure ZabTurnToLeading (i : server) {
  zabState i := ZbState.DISCOVERY
  learners i T := (if T = i then true else false)
  connecting i T := if T = i then ({ present := true, connected := true } : ConnInfo)
                    else (absentConn : ConnInfo)
  electing i T := if T = i
                  then ({ present := true, peerLastZxid := minusOneZxid,
                          inQuorum := true } : ElectInfo)
                  else (absentElect : ElectInfo)
  ackldRecv i T := if T = i then ({ present := true, connected := true } : ConnInfo)
                   else (absentConn : ConnInfo)
  forwarding i T := false
  initialHistory i := history i
  tempMaxEpoch i := (acceptedEpoch i + 1 : Int)
}

-- `ZkV3_7_0Model!ZabTurnToFollowing(i)`.
procedure ZabTurnToFollowing (i : server) {
  zabState i := ZbState.DISCOVERY
  initialHistory i := history i
  packetsSyncNotCommitted i := ((TSeq.empty : txnSeq) : txnSeq)
  packetsSyncCommitted i := ((TSeq.empty : zxidSeq) : zxidSeq)
}

-- The `LET newState == state'[i]` dispatch shared by `FLEHandleNotmsg` and
-- `FLEWaitNewNotmsg`.
procedure ZabTurnAfterElection (i : server) {
  if state i = SrvState.LEADING then
    ZabTurnToLeading i
  else if state i = SrvState.FOLLOWING then
    ZabTurnToFollowing i
}

-- `FastLeaderElection!InitHistory(i)` with `state'[i]` already assigned.
procedure InitHistoryStep (i : server) {
  if state i = SrvState.LEADING then
    history i := resetAckSids (history i) i
}

-- `FastLeaderElection!ReceivedFollowingAndLeadingNotification(i, n)`.
-- `VoteSet(i, n.msource, S, ...)` contains `n.msource` unconditionally and
-- otherwise reads only entries that `Put` leaves untouched, so the quorum
-- tests below may read the pre-`Put` row.
procedure ReceivedFollowingAndLeadingNotification (i : server) (n : notification) {
  let lc := logicalClock i
  let newAtSource := putRec ((rowVote (receiveVoteRows i) (notificationSource n))) (notificationVote n) (notificationRound n) (notificationState n)
  let hasQuorums1 : Bool :| hasQuorums1 = true ↔
    hasReceiveVotesQuorum i (notificationSource n) (notificationVote n) (notificationRound n)
  -- CheckLeader observes newVotes even when the row is not stored.
  let newVotes := putVoteInRow (receiveVoteRows i) (notificationSource n) newAtSource
  let leaderRec := rowVote newVotes (voteLeader (notificationVote n))
  let check1 : Bool := if voteLeaderValid (notificationVote n) then
      if voteLeader (notificationVote n) = i then (if notificationRound n = lc then true else false)
      else voteLeaderValid (recordVote leaderRec) && (if recordState leaderRec = SrvState.LEADING then true else false)
    else nullVoteSaysLeading newVotes
  let leaveOk1 := (notificationRound n) = lc ∧ hasQuorums1 ∧ check1
  if (notificationRound n) = lc then
    receiveVoteRows i := newVotes
  if leaveOk1 then
    if (voteLeaderValid (notificationVote n)) ∧ (voteLeader (notificationVote n)) = i then
      state i := SrvState.LEADING
      leadingVoteSet i S := (if S = (notificationSource n)
        ∨ voteEqual (recordVote ((rowVote (receiveVoteRows i) S))) (recordRound ((rowVote (receiveVoteRows i) S))) (notificationVote n) (notificationRound n) then true else false)
    else
      state i := SrvState.FOLLOWING
    currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                      : vote)
  else
    let ooNewAtSource := putRec ((rowVote (outOfElectionRows i) (notificationSource n))) (notificationVote n) (notificationRound n) (notificationState n)
    let newOutOfElection := putVoteInRow (outOfElectionRows i) (notificationSource n) ooNewAtSource
    outOfElectionRows i := newOutOfElection
    let hasQuorums2 : Bool :| hasQuorums2 = true ↔
      hasOutOfElectionQuorum i (notificationSource n) (notificationVote n) (notificationRound n)
    let ooLeaderRec := rowVote newOutOfElection (voteLeader (notificationVote n))
    let check2 : Bool := if voteLeaderValid (notificationVote n) then
        if voteLeader (notificationVote n) = i then (if notificationRound n = lc then true else false)
        else voteLeaderValid (recordVote ooLeaderRec) && (if recordState ooLeaderRec = SrvState.LEADING then true else false)
      else nullVoteSaysLeading newOutOfElection
    if hasQuorums2 ∧ check2 then
      logicalClock i := (notificationRound n)
      if (voteLeaderValid (notificationVote n)) ∧ (voteLeader (notificationVote n)) = i then
        state i := SrvState.LEADING
        leadingVoteSet i S := (if S = (notificationSource n)
          ∨ voteEqual (recordVote ((rowVote (outOfElectionRows i) S))) (recordRound ((rowVote (outOfElectionRows i) S)))
              (notificationVote n) (notificationRound n) then true else false)
      else
        state i := SrvState.FOLLOWING
      currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                        : vote)
    else if (notificationState n) = SrvState.LEADING ∧ (notificationRound n) = lc then
      if (voteLeaderValid (notificationVote n)) ∧ (voteLeader (notificationVote n)) = i then
        state i := SrvState.LEADING
      else
        state i := SrvState.FOLLOWING
      currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                        : vote)
}

/-! ## The four election actions of `ZkV3_7_0Model!Next` -/

action FLEReceiveNotmsg (i : server) (j : server) {
  require online i
  require electionMsgs j i ≠ (TSeq.empty : notifSeq)
  let notmsg := TSeq.nth (electionMsgs j i) 1
  let toSend : notification :=
    (makeNotification NotifType.NOTIFICATION i (state i) (logicalClock i) (currentVote i))
  if state i = SrvState.LOOKING then
    recvQueue i := TSeq.concat (removeNone (recvQueue i)) (notifSingleton notmsg)
    if (notificationState notmsg) = SrvState.LOOKING ∧ (notificationRound notmsg) < logicalClock i then
      ReplyNotmsg i j toSend
    else
      DiscardNotmsg j i
  else
    if (notificationState notmsg) = SrvState.LOOKING then
      ReplyNotmsg i j toSend
    else
      DiscardNotmsg j i
}

action FLENotmsgTimeout (i : server) {
  require online i
  require state i = SrvState.LOOKING
  require ∀ (J : server), electionMsgs J i = (TSeq.empty : notifSeq)
  require recvQueue i = (TSeq.empty : notifSeq)
  recvQueue i := TSeq.concat (recvQueue i) (notifSingleton noneNotif)
}

-- The `n.mstate = LOOKING` branch of `FastLeaderElection!HandleNotmsg`.
procedure HandleLookingNotmsg (i : server) (n : notification) {
  let lc := logicalClock i
  if (notificationRound n) ≥ lc then
    if (notificationRound n) > lc then
      logicalClock i := (notificationRound n)
      let selfinfo : vote :=
        (makeVote i true ((lastProcessed i).zxid) (currentEpoch i))
      if totalOrderPred (notificationVote n) selfinfo then
        currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                          : vote)
      else
        currentVote i := selfinfo
      BroadcastNotmsg i (makeNotification NotifType.NOTIFICATION i SrvState.LOOKING ((notificationRound n)) (currentVote i))
    else
      if totalOrderPred (notificationVote n) (currentVote i) then
        currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                          : vote)
        BroadcastNotmsg i (makeNotification NotifType.NOTIFICATION i SrvState.LOOKING lc ((notificationVote n)))
    -- `rcvsetModifiedTwice` selects `RvClearAndPut` over `RvPut`.
    if (notificationRound n) > lc then
      receiveVoteRows i := putVoteInRow (constantVoteRow initialVotes) (notificationSource n)
        (makeVoteRecord (notificationVote n) (notificationRound n) SrvState.LOOKING (1 : Int))
    else
      let newAtSource := putRec ((rowVote (receiveVoteRows i) (notificationSource n)))
        (notificationVote n) (notificationRound n) (notificationState n)
      receiveVoteRows i := putVoteInRow (receiveVoteRows i) (notificationSource n) newAtSource
    let hasQuorum : Bool :| hasQuorum = true ↔
      hasReceiveVotesQuorum i i (currentVote i) (notificationRound n)
    if hasQuorum then
      waitNotmsg i := true
}

action FLEHandleNotmsg (i : server) {
  require online i
  require state i = SrvState.LOOKING
  require ¬ waitNotmsg i
  require recvQueue i ≠ (TSeq.empty : notifSeq)
  let n := TSeq.nth (recvQueue i) 1
  if (notificationType n) = NotifType.NONE then
    BroadcastNotmsg i (makeNotification NotifType.NOTIFICATION i SrvState.LOOKING (logicalClock i) (currentVote i))
  else if (notificationState n) = SrvState.LOOKING then
    HandleLookingNotmsg i n
  else
    ReceivedFollowingAndLeadingNotification i n
    InitHistoryStep i
  recvQueue i := TSeq.tail (recvQueue i)
  ZabTurnAfterElection i
}

action FLEWaitNewNotmsg (i : server) {
  require online i
  require state i = SrvState.LOOKING
  require waitNotmsg i
  if recvQueue i ≠ (TSeq.empty : notifSeq) ∧ (notificationType (TSeq.nth (recvQueue i) 1)) = NotifType.NOTIFICATION then
    let n := TSeq.nth (recvQueue i) 1
    if totalOrderPred (notificationVote n) (currentVote i) then
      waitNotmsg i := false
      recvQueue i := TSeq.concat (TSeq.tail (recvQueue i)) (notifSingleton n)
    else
      recvQueue i := TSeq.tail (recvQueue i)
  else
    require recvQueue i = (TSeq.empty : notifSeq) ∨ (notificationType (TSeq.nth (recvQueue i) 1)) = NotifType.NONE
    let electedSelf := (voteLeaderValid (currentVote i)) ∧ (voteLeader (currentVote i)) = i
    let lcl := logicalClock i
    if electedSelf then
      state i := SrvState.LEADING
      leadingVoteSet i S := (if S = i
        ∨ voteEqual (recordVote ((rowVote (receiveVoteRows i) S))) (recordRound ((rowVote (receiveVoteRows i) S)))
            (currentVote i) lcl then true else false)
    else
      state i := SrvState.FOLLOWING
    InitHistoryStep i
    ZabTurnAfterElection i
}

/-! ## Synchronisation helpers (`ZkV3_7_0Model.tla`) -/

-- `ZkV3_7_0Model!UpdateAckSid(history[i], lastSeenIndex, j)`.
procedure UpdateAckSidStep (i : server) (j : server) (lastSeenIndex : Int) {
  let numToProcess := if TSeq.len (history i) ≤ lastSeenIndex then TSeq.len (history i)
                      else lastSeenIndex
  if TSeq.len (history i) ≠ 0 ∧ lastSeenIndex ≠ 0 then
    history i := addPrefixAck (history i) numToProcess j
}

-- `ZkV3_7_0Model!SendSyncMsgs(i, j, lastSeenZxid, lastSeenIndex, mode, FALSE)`.
-- `LeaderSyncFollower` is the only caller and always passes
-- `needRemoveHead = FALSE`, so only the `SendPackets` branch appears here.
procedure SendSyncMsgs (i : server) (j : server) (lastSeenZxid : Zxid)
    (lastSeenIndex : Int) (mode : MsgType) {
  let lastProposedIndex := TSeq.len (history i)
  -- `setPacketsForChecking`: the records of `his[k]`, `k \in cur..end`
  -- (empty when `lastSeenIndex >= lastProposedIndex`).
  let forChecking := txnSlice (history i) (lastSeenIndex + 1)
                       lastProposedIndex
  msgs i j := TSeq.concat (msgs i j)
    (syncMsgsOf (history i) (zabState i) (lastCommitted i).index (acceptedEpoch i)
      lastSeenZxid lastSeenIndex mode)
  proposalMsgsLog P := proposalMsgsLog P ||
    (if proposalSource P = i ∧ proposalEpoch P = acceptedEpoch i then
      hasTxnPayload forChecking (proposalZxid P) (proposalData P)
    else false)
  forwarding i j := true
  if mode = MsgType.TRUNC ∨ mode = MsgType.DIFF then
    UpdateAckSidStep i j lastSeenIndex
}

-- `ZkV3_7_0Model!SyncFollower(i, j, peerLastZxid, FALSE)`.  The upstream
-- disjunction lets both the TRUNC and the SNAP arm be enabled at once, so
-- `tieBreak` keeps that nondeterminism.
procedure SyncFollower (i : server) (j : server) (peerLastZxid : Zxid) {
  let lastProcessedZxid := (lastProcessed i).zxid
  let minCommittedIdx := (lastSnapshot i).index + 1
  let maxCommittedIdx := if zabState i = ZbState.BROADCAST
                         then (lastCommitted i).index else TSeq.len (history i)
  let committedLogEmpty := minCommittedIdx > maxCommittedIdx
  let minCommittedLog := if committedLogEmpty then lastProcessedZxid
                         else (txnZxid (readTxn (history i) minCommittedIdx))
  let maxCommittedLog := if committedLogEmpty then lastProcessedZxid
                         else if maxCommittedIdx = 0 then zeroZxid
                         else (txnZxid (readTxn (history i) maxCommittedIdx))
  if zxidEqual peerLastZxid lastProcessedZxid then
    SendSyncMsgs i j peerLastZxid (lastProcessed i).index MsgType.DIFF
  else
    let cmpMax := zxidCompare peerLastZxid maxCommittedLog
    let cmpMin := zxidCompare minCommittedLog peerLastZxid
    let tieBreak : Bool :| True
    if cmpMax ∧ (¬ cmpMin ∨ tieBreak) then
      SendSyncMsgs i j maxCommittedLog maxCommittedIdx MsgType.TRUNC
    else if cmpMin then
      SendSyncMsgs i j lastProcessedZxid maxCommittedIdx MsgType.SNAP
    else
      let lastSeenIndex := zxidToIndex (history i) peerLastZxid
      let exist := lastSeenIndex ≥ minCommittedIdx
                   ∧ lastSeenIndex ≤ TSeq.len (history i)
      let lastIndex := if exist then lastSeenIndex
                       else indexOfZxid (history i) peerLastZxid
      let lastZxid := if exist then peerLastZxid
                      else if lastIndex = 0 then zeroZxid
                      else (txnZxid (readTxn (history i) lastIndex))
      if exist then
        SendSyncMsgs i j peerLastZxid lastSeenIndex MsgType.DIFF
      else
        SendSyncMsgs i j lastZxid lastIndex MsgType.TRUNC
}

-- `ZkV3_7_0Model!TakeSnapshot(i)`.
procedure TakeSnapshot (i : server) {
  lastSnapshot i := lastCommitted i
}

/-! ## The environment actions of `ZkV3_7_0Model!Next` -/

action PartitionStart (i : server) (j : server) {
  require i ≠ j
  require online i ∧ online j
  require ¬ (partition i j ∧ partition j i)
  if state i = SrvState.LEADING ∧ learners i j then
    require state j = SrvState.FOLLOWING ∧ (connectionSidValid (connectInfo j))
            ∧ (connectionSid (connectInfo j)) = i
    if hasRemainingLearnersQuorum i j then
      RemoveLearner i j
      FollowerShutdown j
      Clean i j
    else
      LeaderShutdown i
  else
    require state i = SrvState.LOOKING ∧ state j = SrvState.LOOKING
    require idGreater i j
  partition i j := true
  partition j i := true
}

action PartitionRecover (i : server) (j : server) {
  require online i ∧ online j
  require idGreater i j
  require partition i j ∧ partition j i
  partition i j := false
  partition j i := false
}

-- `ZkV3_7_0Model!NodeCrash(i)` without its guard `IsON(i)`, which both
-- callers (`NodeCrash`, the `THEN` branch of `FollowerProcessSyncMessage`)
-- establish.
procedure NodeCrashStep (i : server) {
  online i := false
  if state i = SrvState.FOLLOWING then
    if (connectionSidValid (connectInfo i)) then
      let leader := (connectionSid (connectInfo i))
      if hasRemainingLearnersQuorum leader i then
        RemoveLearner leader i
        FollowerShutdown i
        Clean leader i
      else
        LeaderShutdown leader
    else
      FollowerShutdown i
      -- Upstream writes `CleanInputBuffer({i})`, while CleanInputBuffer(i)
      -- tests receiver v = i. Under the original review's atomic-server-ID
      -- interpretation no receiver equals {i}, so msgs' = msgs; retain that
      -- reading rather than repairing the source call. There is no call to
      -- `CleanInputBufferOne`. The no-op
      -- reading relies on the review's server-ID/set distinction; it is not
      -- proved for arbitrary TLA+ Server values by this port's assumptions.
  else if state i = SrvState.LEADING then
    LeaderShutdown i
}

action NodeCrash (i : server) {
  require online i
  NodeCrashStep i
}

action NodeStart (i : server) {
  require ¬ online i
  online i := true
  lastProcessed i := lastOfHistory (history i)
  lastCommitted i := lastSnapshot i
}

/-! ## The discovery and synchronisation actions of `ZkV3_7_0Model!Next` -/

action ConnectAndFollowerSendFOLLOWERINFO (i : server) (j : server) {
  require online i ∧ online j
  require state i = SrvState.LEADING ∧ ¬ learners i j
  require state j = SrvState.FOLLOWING ∧ ¬ (connectionSidValid (connectInfo j))
  require (voteLeaderValid (currentVote j)) ∧ (voteLeader (currentVote j)) = i
  learners i j := true
  connectInfo j := ((makeConnection i true ((connectionSyncMode (connectInfo j))) ((connectionNewLeaderReceived (connectInfo j)))) : connection)
  Send j i (makeMessage MsgType.FOLLOWERINFO ({ epoch := acceptedEpoch j, counter := 0 }) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
}

action LeaderProcessFOLLOWERINFO (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.FOLLOWERINFO
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  let lastAcceptedEpoch := (msgZxid msg).epoch
  -- `WaitingForNewEpoch(i, sid_connecting)`
  let waiting := ¬ ((connecting i i).present
                    ∧ hasConnectingQuorum i)
  if waiting then
    tempMaxEpoch i := (if lastAcceptedEpoch ≥ tempMaxEpoch i
                      then lastAcceptedEpoch + 1 else tempMaxEpoch i : Int)
    connecting i j := ({ present := true, connected := true } : ConnInfo)
    if (connecting i i).present
       ∧ hasConnectingQuorum i then
      acceptedEpoch i := tempMaxEpoch i
      DiscardAndBroadcastConnecting i j
        (makeMessage MsgType.LEADERINFO ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
    else
      Discard j i
  else
    Reply i j (makeMessage MsgType.LEADERINFO ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
}

action FollowerProcessLEADERINFO (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.LEADERINFO
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let newEpoch := (msgZxid msg).epoch
  if newEpoch ≥ acceptedEpoch i then
    if zabState i = ZbState.DISCOVERY then
      if newEpoch > acceptedEpoch i then
        acceptedEpoch i := newEpoch
        Reply i j (makeMessage MsgType.ACKEPOCH ((lastProcessed i).zxid) noData (currentEpoch i) zeroZxid zeroZxid (TSeq.empty : txnSeq))
      else
        Reply i j (makeMessage MsgType.ACKEPOCH ((lastProcessed i).zxid) noData (-1) zeroZxid zeroZxid (TSeq.empty : txnSeq))
      zabState i := ZbState.SYNCHRONIZATION
    else
      Discard j i
  else
    let leader := (connectionSid (connectInfo i))
    FollowerShutdown i
    Clean i leader
    RemoveLearner leader i
}

action LeaderProcessACKEPOCH (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.ACKEPOCH
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  -- `logOk == ~IsMoreRecentThan(followerStateSummary, leaderStateSummary)`
  let logOk := ¬ isMoreRecentThan (msgEpoch msg) (msgZxid msg) (currentEpoch i)
                   (lastProcessed i).zxid
  -- `ElectionFinished(i, sid_electing)` over the `inQuorum` entries.
  let electionFinished := (electing i i).present ∧ (electing i i).inQuorum
    ∧ hasElectingQuorum i
  if electionFinished then
    -- `UpdateElecting(@, j, (msgZxid msg), FALSE)`
    electing i j := ({ present := true, peerLastZxid := (msgZxid msg),
                       inQuorum := (electing i j).present ∧ (electing i j).inQuorum }
                     : ElectInfo)
    Discard j i
  else
    -- The `~ElectionFinished` disjunct splits on `mepoch = -1` and
    -- `mepoch > -1`, so it has no enabled arm when `mepoch < -1`.
    require (msgEpoch msg) ≥ -1
    if (msgEpoch msg) = -1 then
      electing i j := ({ present := true, peerLastZxid := (msgZxid msg),
                         inQuorum := (electing i j).present ∧ (electing i j).inQuorum }
                       : ElectInfo)
      Discard j i
    else if logOk then
      -- `UpdateElecting(@, j, (msgZxid msg), TRUE)`
      electing i j := ({ present := true, peerLastZxid := (msgZxid msg),
                         inQuorum := true } : ElectInfo)
      if (electing i i).present ∧ (electing i i).inQuorum
         ∧ hasElectingQuorum i then
        -- `LeaderTurnToSynchronization(i)`
        let newLeaderEpoch := acceptedEpoch i
        currentEpoch i := newLeaderEpoch
        zabState i := ZbState.SYNCHRONIZATION
        -- `[epochLeader EXCEPT ![e] = ...]` is a no-op when `e \notin 1..MAXEPOCH`;
        -- otherwise it adds `i` at the one `E` with `epochIdx E = e`.
        if 1 ≤ newLeaderEpoch ∧ newLeaderEpoch ≤ MAXEPOCH then
          epochLeader E i := epochLeader E i || (if epochIdx E = newLeaderEpoch then true else false)
      Discard j i
    else
      -- The action's outer `UNCHANGED lastCommitted` is conjoined with
      -- `LeaderShutdown(i)`, whose `RecoverIncompleteSnapshot` sets
      -- `lastCommitted'[s]` to `connectInfo[s].backup.committed` for every
      -- cluster member in SNAP mode.  Their conjunction enables this arm only
      -- when those two values already agree.
      require ∀ (S : server), ((S = i ∨ learners i S)
                                ∧ (connectionSyncMode (connectInfo S)) = SyncMode.SNAP) →
                              backupCommitted S = lastCommitted S
      LeaderShutdown i
}

action LeaderSyncFollower (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require (electing i i).present ∧ (electing i i).inQuorum
  require hasElectingQuorum i
  -- `\E s \in toSync: (connectionSid s) = j`
  require (electing i j).present
  require ¬ zxidEqual (electing i j).peerLastZxid minusOneZxid
  require learners i j
  let peerLastZxid := (electing i j).peerLastZxid
  SyncFollower i j peerLastZxid
  electing i j := ({ present := true, peerLastZxid := minusOneZxid,
                     inQuorum := (electing i j).inQuorum } : ElectInfo)
}

-- `ZkV3_7_0Model!FollowerProcessSyncMessageOK(i, j)` after its guards,
-- which `FollowerProcessSyncMessage` states (a `require` inside a procedure
-- would be an assertion).
procedure FollowerProcessSyncMessageOK (i : server) (j : server) {
  let msg := TSeq.nth (msgs j i) 1
  if zabState i = ZbState.SYNCHRONIZATION then
    if (msgType msg) = MsgType.DIFF then
      connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.DIFF ((connectionNewLeaderReceived (connectInfo i)))) : connection)
    else if (msgType msg) = MsgType.TRUNC then
      connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.TRUNC ((connectionNewLeaderReceived (connectInfo i)))) : connection)
      -- `truncOk` holds here; the action requires it.
      let truncIndex := zxidToIndex (history i) (msgTruncZxid msg)
      history i := if truncIndex ≤ 0 then ((TSeq.empty : txnSeq) : txnSeq)
                   else txnSlice (history i) 1 truncIndex
      initialHistory i := history i
      lastProcessed i := ({ index := truncIndex, zxid := (msgTruncZxid msg) } : Cursor)
      lastCommitted i := ({ index := truncIndex, zxid := (msgTruncZxid msg) } : Cursor)
    else
      connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.SNAP ((connectionNewLeaderReceived (connectInfo i)))) : connection)
      -- `![i].backup = [history |-> history[i], committed |-> lastCommitted[i]]`,
      -- read before both are overwritten.
      backupHistory i := history i
      backupCommitted i := lastCommitted i
      history i := (msgSnapshot msg)
      initialHistory i := history i
      lastProcessed i := ({ index := TSeq.len (history i),
                            zxid := (msgSnapZxid msg) } : Cursor)
      lastCommitted i := ({ index := TSeq.len (history i),
                            zxid := (msgSnapZxid msg) } : Cursor)
  Discard j i
}

-- `FollowerProcessSyncMessage(i, j) ==
--     IF RejectTrunc(i, j) THEN NodeCrash(i) ELSE FollowerProcessSyncMessageOK(i, j)`.
action FollowerProcessSyncMessage (i : server) (j : server) {
  -- `RejectTrunc(i, j)`: a TRUNC whose `ZxidToIndex` is outside `0..Len`.
  let rejectTrunc :=
    online i ∧ state i = SrvState.FOLLOWING
    ∧ (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
    ∧ zabState i = ZbState.SYNCHRONIZATION
    ∧ msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.TRUNC
    ∧ ¬ (0 ≤ zxidToIndex (history i) (msgTruncZxid (TSeq.nth (msgs j i) 1))
         ∧ zxidToIndex (history i) (msgTruncZxid (TSeq.nth (msgs j i) 1)) ≤ TSeq.len (history i))
  if rejectTrunc then
    NodeCrashStep i
  else
    -- The guards of `FollowerProcessSyncMessageOK(i, j)`.
    require online i
    require state i = SrvState.FOLLOWING
    require msgs j i ≠ (TSeq.empty : msgSeq)
    require (msgType (TSeq.nth (msgs j i) 1)) = MsgType.DIFF
            ∨ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.TRUNC
            ∨ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.SNAP
    require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
    -- The TRUNC arm (under `stateOk`) is `truncOk /\ ...`, with
    -- `truncOk == truncIndex >= 0 /\ truncIndex <= Len(history[i])` and no
    -- `~truncOk` alternative.
    require (zabState i = ZbState.SYNCHRONIZATION
             ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.TRUNC) →
            (0 ≤ zxidToIndex (history i) (msgTruncZxid (TSeq.nth (msgs j i) 1))
             ∧ zxidToIndex (history i) (msgTruncZxid (TSeq.nth (msgs j i) 1)) ≤ TSeq.len (history i))
    FollowerProcessSyncMessageOK i j
}

action FollowerProcessPROPOSALInSync (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.PROPOSAL
  require zabState i = ZbState.SYNCHRONIZATION
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  if isNextZxid (lastQueuedOf i).zxid (msgZxid msg) then
    packetsSyncNotCommitted i := TSeq.concat (packetsSyncNotCommitted i)
      (txnSingleton (makeTxn (msgZxid msg) (msgData msg) FinSet.empty (acceptedEpoch i)))
  Discard j i
}

action FollowerProcessCOMMITInSync (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.COMMIT
  require zabState i = ZbState.SYNCHRONIZATION
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let lc := lastCommittedOf i
  let committedIndex := lc.index + 1
  let exist := committedIndex ≤ (lastQueuedOf i).index
               ∧ isNextZxid lc.zxid (msgZxid msg)
  let matchOk := zxidEqual (msgZxid msg) (txnZxid (txnWithIndexOf i committedIndex))
  if exist ∧ matchOk then
    -- `WriteToTxnLog(i)`
    if ¬ ((connectionSyncMode (connectInfo i)) = SyncMode.DIFF ∨ (connectionNewLeaderReceived (connectInfo i))) then
      -- `packetsSync[i].notCommitted[1]` and `Tail(@)`; both are unspecified
      -- on `<< >>` and read through `outOfRangeTxn` / `tailOfEmptyTxns`.
      let committedTxn := readTxn (packetsSyncNotCommitted i) 1
      history i := TSeq.concat (history i) (txnSingleton committedTxn)
      lastCommitted i := ({ index := TSeq.len (history i),
                            zxid := (txnZxid committedTxn) } : Cursor)
      lastProcessed i := lastCommitted i
      packetsSyncNotCommitted i :=
        if packetsSyncNotCommitted i = (TSeq.empty : txnSeq) then tailOfEmptyTxns
        else TSeq.tail (packetsSyncNotCommitted i)
    else
      packetsSyncCommitted i := TSeq.concat (packetsSyncCommitted i) (zxidSingleton (msgZxid msg))
  Discard j i
}

action FollowerProcessNEWLEADER (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.NEWLEADER
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let packetsInSync := packetsSyncNotCommitted i
  let queueToSend : msgSeq := TSeq.concat
    (msgSingleton (makeMessage MsgType.ACKLD (msgZxid msg) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq)))
    (ackInBatches packetsInSync)
  -- `SnapshotNeeded(i)` reads `connectInfo[i].syncMode` before the update.
  let snapNeeded := (connectionSyncMode (connectInfo i)) = SyncMode.TRUNC
                    ∨ (connectionSyncMode (connectInfo i)) = SyncMode.SNAP
  currentEpoch i := acceptedEpoch i
  history i := TSeq.concat (history i) packetsInSync
  packetsSyncNotCommitted i := ((TSeq.empty : txnSeq) : txnSeq)
  connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.NONE true)
                    : connection)
  if snapNeeded then
    TakeSnapshot i
  DiscardAndSendPackets i j queueToSend
}

action LeaderProcessACKLD (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.ACKLD
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  let uptodate := ((makeMessage MsgType.UPTODATE ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq)) : message)
  -- `QuorumFormed(i, sid_ackldRecv)`
  let quorumFormed := (ackldRecv i i).present
    ∧ hasAckldQuorum i
  if quorumFormed then
    Reply i j uptodate
  else if zxidEqual (msgZxid msg) { epoch := acceptedEpoch i, counter := 0 } then
    ackldRecv i j := ({ present := true, connected := true } : ConnInfo)
    if (ackldRecv i i).present
       ∧ hasAckldQuorum i then
      -- `LeaderTurnToBroadcast(i)`
      let latest := lastOfHistory (history i)
      lastCommitted i := latest
      lastProcessed i := latest
      lastSnapshot i := latest
      currentVote i := ((makeVote ((voteLeader (currentVote i))) ((voteLeaderValid (currentVote i))) ((voteZxid (currentVote i))) (acceptedEpoch i)) : vote)
      zabState i := ZbState.BROADCAST
      DiscardAndBroadcastAckld i j uptodate
    else
      Discard j i
  else
    Discard j i
}

action FollowerProcessUPTODATE (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.UPTODATE
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  -- `FollowerCommitInBatches` reads `CommittedTxns(i)` and `LastCommitted(i)`
  -- on the unprimed state, so both are bound before anything is assigned.
  let packetsNotCommitted := packetsSyncNotCommitted i
  let msAck : msgSeq := ackInBatches packetsNotCommitted
  let matched := txnsAndCommittedMatch (committedTxnsOf i) (packetsSyncCommitted i)
  let lc := lastCommittedOf i
  currentVote i := ((makeVote ((voteLeader (currentVote i))) ((voteLeaderValid (currentVote i))) ((voteZxid (currentVote i))) (acceptedEpoch i)) : vote)
  history i := TSeq.concat (history i) packetsNotCommitted
  DiscardAndSendPackets i j msAck
  if matched then
    lastCommitted i := lc
    lastProcessed i := lc
  packetsSyncNotCommitted i := ((TSeq.empty : txnSeq) : txnSeq)
  packetsSyncCommitted i := ((TSeq.empty : zxidSeq) : zxidSeq)
  zabState i := ZbState.BROADCAST
}

/-! ## The broadcast actions of `ZkV3_7_0Model!Next` -/

action LeaderProcessRequest (i : server) {
  require online i
  require state i = SrvState.LEADING
  require zabState i = ZbState.BROADCAST
  -- `IsQuorum({s \in forwarding[i]: zabState[s] = BROADCAST} \union {i})`
  require hasBroadcastQuorum i
  let newZxid := incZxid (currentEpoch i) (lastOfHistory (history i)).zxid
  history i := TSeq.concat (history i)
    (txnSingleton (makeTxn newZxid RequestValue (FinSet.insert i FinSet.empty) (acceptedEpoch i)))
  -- `ShouldSnapshot(i)`
  if (lastCommitted i).index - (lastSnapshot i).index ≥ 2 then
    TakeSnapshot i
  Broadcast i (makeMessage MsgType.PROPOSAL newZxid RequestValue noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
  proposalMsgsLog ((makeProposal i (acceptedEpoch i) newZxid RequestValue)
      : proposal) := true
}

action FollowerProcessPROPOSAL (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.PROPOSAL
  require zabState i = ZbState.BROADCAST
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  if isNextZxid (lastQueuedOf i).zxid (msgZxid msg) then
    history i := TSeq.concat (history i)
      (txnSingleton (makeTxn (msgZxid msg) (msgData msg) FinSet.empty (acceptedEpoch i)))
    if (lastCommitted i).index - (lastSnapshot i).index ≥ 2 then
      TakeSnapshot i
    Reply i j (makeMessage MsgType.ACK ((msgZxid msg)) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
}

action LeaderProcessACK (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.ACK
  let msg := TSeq.nth (msgs j i) 1
  require learners i j
  let outstanding := (lastCommittedOf i).index < (lastProposedOf i).index
  let hasCommitted := ¬ zxidCompare (msgZxid msg) (lastCommittedOf i).zxid
  let index := zxidToIndex (history i) (msgZxid msg)
  let ackIndex := lastAckIndexFromFollower (history i) j
  if (index ≥ 1 ∧ index ≤ (lastProposedOf i).index)
     ∧ (ackIndex = -1 ∨ ackIndex + 1 = index) then
    let oldTxn := readTxn (history i) index
    let txnAfterAddAck :=
      ((makeTxn ((txnZxid oldTxn)) ((txnValue oldTxn)) (FinSet.insert j (txnAckSid oldTxn)) ((txnEpoch oldTxn))) : txn)
    history i := txnSet (history i) index txnAfterAddAck
    if ¬ outstanding ∨ hasCommitted then
      Discard j i
    else
      -- `LeaderTryToCommit(i, index, (msgZxid msg), txnAfterAddAck, j)`
      if ¬ ((lastCommitted i).index ≥ index - 1)
         ∨ ¬ isQuorum (txnAckSid txnAfterAddAck) then
        Discard j i
      else
        lastCommitted i := ({ index := index, zxid := (msgZxid msg) } : Cursor)
        DiscardAndBroadcast i j
          (makeMessage MsgType.COMMIT ((msgZxid msg)) noData noEpoch zeroZxid zeroZxid (TSeq.empty : txnSeq))
        lastProcessed i := ({ index := index, zxid := (msgZxid msg) } : Cursor)
  else
    Discard j i
}

action FollowerProcessCOMMIT (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ (TSeq.empty : msgSeq) ∧ (msgType (TSeq.nth (msgs j i) 1)) = MsgType.COMMIT
  require zabState i = ZbState.BROADCAST
  let msg := TSeq.nth (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let pendingTxns := pendingTxnsOf i
  let oldIndex := (lastCommitted i).index
  if TSeq.len pendingTxns ≠ 0 then
    let firstZxid := (txnZxid (readTxn pendingTxns 1))
    if zxidEqual firstZxid (msgZxid msg) then
      lastCommitted i := ({ index := oldIndex + 1, zxid := firstZxid } : Cursor)
      lastProcessed i := ({ index := oldIndex + 1, zxid := firstZxid } : Cursor)
  Discard j i
}

/-! ## The nine `ZkV3_7_0Defs.tla` safety properties

`Cardinality` appears in two of them.  `Leadership2`'s `Cardinality(S) <= 1`
is written as "all members are equal".  `LocalPrimaryOrder`'s
`Cardinality(txn_set) < 2 \/ (Cardinality(txn_set) >= 2 /\ \A txn1, txn2 ...)`
reduces to the bare `\A txn1, txn2 ...`: when the set has at most one element
the two bound variables are equal, so the body's first disjunct
`TxnEqual(txn1, txn2)` already holds.  These read the `lastCommitted`
variable, as upstream does, not the `LastCommitted(i)` operator. -/

-- `Spec => []Leadership1`
safety [Leadership1]
  ∀ (i j : server),
    (state i = SrvState.LEADING
     ∧ (zabState i = ZbState.SYNCHRONIZATION ∨ zabState i = ZbState.BROADCAST)
     ∧ state j = SrvState.LEADING
     ∧ (zabState j = ZbState.SYNCHRONIZATION ∨ zabState j = ZbState.BROADCAST)
     ∧ acceptedEpoch i = acceptedEpoch j) → i = j

-- `Spec => []Leadership2`
-- `\A epoch \in 1..MAXEPOCH` ranges over the sort `epoch` (`epochIdx`).
safety [Leadership2]
  ∀ (e : epoch) (i j : server), (epochLeader e i ∧ epochLeader e j) → i = j

-- `Spec => []PrefixConsistency`
-- `smaller = 0 \/ (smaller > 0 /\ \A index \in 1..smaller : …)` with
-- `smaller = Minimum({…})`: equivalently `smaller >= 0` and the bounded `\A`.
safety [PrefixConsistency]
  ∀ (i j : server),
    0 ≤ (lastCommitted i).index ∧ 0 ≤ (lastCommitted j).index ∧
    ∀ (idx : Int),
      (1 ≤ idx ∧ idx ≤ (lastCommitted i).index ∧ idx ≤ (lastCommitted j).index) →
        txnEqual (readTxn (history i) idx) (readTxn (history j) idx)

-- `Spec => []Integrity`
safety [Integrity]
  ∀ (i : server), (state i = SrvState.FOLLOWING ∧ (lastCommitted i).index > 0) →
    ∀ (idx : Int), (1 ≤ idx ∧ idx ≤ (lastCommitted i).index) →
      ∃ (p : proposal),
        proposalMsgsLog p
        ∧ zxidEqual (txnZxid (readTxn (history i) idx)) (proposalZxid p)
        ∧ (txnValue (readTxn (history i) idx)) = (proposalData p)

-- `Spec => []Agreement`
safety [Agreement]
  ∀ (i j : server),
    (state i = SrvState.FOLLOWING ∧ (lastCommitted i).index > 0
     ∧ state j = SrvState.FOLLOWING ∧ (lastCommitted j).index > 0) →
    ∀ (idx1 idx2 : Int),
      (1 ≤ idx1 ∧ idx1 ≤ (lastCommitted i).index
       ∧ 1 ≤ idx2 ∧ idx2 ≤ (lastCommitted j).index) →
      ((∃ (idxJ : Int), 1 ≤ idxJ ∧ idxJ ≤ (lastCommitted j).index
          ∧ txnEqual (readTxn (history j) idxJ) (readTxn (history i) idx1))
       ∨ (∃ (idxI : Int), 1 ≤ idxI ∧ idxI ≤ (lastCommitted i).index
          ∧ txnEqual (readTxn (history i) idxI) (readTxn (history j) idx2)))

-- `Spec => []TotalOrder`
safety [TotalOrder]
  ∀ (i j : server),
    ((lastCommitted i).index ≥ 2 ∧ (lastCommitted j).index ≥ 2) →
    ∀ (idxI1 idxI2 : Int),
      (1 ≤ idxI1 ∧ idxI1 ≤ (lastCommitted i).index - 1
       ∧ idxI1 + 1 ≤ idxI2 ∧ idxI2 ≤ (lastCommitted i).index) →
      ((¬ ∃ (idx : Int), 1 ≤ idx ∧ idx ≤ (lastCommitted j).index
           ∧ txnEqual (readTxn (history i) idxI2) (readTxn (history j) idx))
       ∨ (∃ (idxJ2 : Int), 1 ≤ idxJ2 ∧ idxJ2 ≤ (lastCommitted j).index
            ∧ txnEqual (readTxn (history i) idxI2) (readTxn (history j) idxJ2)
            ∧ ∃ (idxJ1 : Int), 1 ≤ idxJ1 ∧ idxJ1 ≤ idxJ2 - 1
                ∧ txnEqual (readTxn (history i) idxI1) (readTxn (history j) idxJ1)))

-- `Spec => []LocalPrimaryOrder`
safety [LocalPrimaryOrder]
  ∀ (i : server) (e : Int), (1 ≤ e ∧ e ≤ currentEpoch i) →
    ∀ (p1 p2 : proposal),
      proposalMsgsLog p1 → proposalMsgsLog p2 →
      ((proposalSource p1) = i ∧ (proposalEpoch p1) = e ∧ (proposalSource p2) = i ∧ (proposalEpoch p2) = e) →
      (((proposalZxid p1).epoch = (proposalZxid p2).epoch ∧ (proposalZxid p1).counter = (proposalZxid p2).counter
        ∧ (proposalData p1) = (proposalData p2))
       ∨ (let swap := zxidCompare (proposalZxid p1) (proposalZxid p2)
          let preZ : Zxid := if swap then (proposalZxid p2) else (proposalZxid p1)
          let preV : Int := if swap then (proposalData p2) else (proposalData p1)
          let nextZ : Zxid := if swap then (proposalZxid p1) else (proposalZxid p2)
          let nextV : Int := if swap then (proposalData p1) else (proposalData p2)
          ∀ (j : server),
            (∃ (idx : Int), 1 ≤ idx ∧ idx ≤ (lastCommitted j).index
               ∧ zxidEqual (txnZxid (readTxn (history j) idx)) nextZ
               ∧ (txnValue (readTxn (history j) idx)) = nextV) →
            (∃ (idx2 : Int), 1 ≤ idx2 ∧ idx2 ≤ (lastCommitted j).index
               ∧ zxidEqual (txnZxid (readTxn (history j) idx2)) nextZ
               ∧ (txnValue (readTxn (history j) idx2)) = nextV
               ∧ idx2 > 1
               ∧ ∃ (idx1 : Int), 1 ≤ idx1 ∧ idx1 ≤ idx2 - 1
                   ∧ zxidEqual (txnZxid (readTxn (history j) idx1)) preZ
                   ∧ (txnValue (readTxn (history j) idx1)) = preV)))

-- `Spec => []GlobalPrimaryOrder`
safety [GlobalPrimaryOrder]
  ∀ (i : server), (lastCommitted i).index ≥ 2 →
    ∀ (idx1 idx2 : Int),
      (1 ≤ idx1 ∧ idx1 ≤ (lastCommitted i).index
       ∧ 1 ≤ idx2 ∧ idx2 ≤ (lastCommitted i).index) →
      ((txnZxid (readTxn (history i) idx1)).epoch < (txnZxid (readTxn (history i) idx2)).epoch
        → idx1 < idx2)

-- `Spec => []PrimaryIntegrity`
safety [PrimaryIntegrity]
  ∀ (i j : server),
    (state i = SrvState.LEADING ∧ learners i j ∧ state j = SrvState.FOLLOWING
     ∧ (connectionSidValid (connectInfo j)) ∧ (connectionSid (connectInfo j)) = i
     ∧ zabState i = ZbState.BROADCAST ∧ zabState j = ZbState.BROADCAST
     ∧ (lastCommitted j).index ≥ 1) →
    ∀ (idxJ : Int), (1 ≤ idxJ ∧ idxJ ≤ (lastCommitted j).index) →
      ((txnZxid (readTxn (history j) idxJ)).epoch ≥ currentEpoch i
       ∨ (∃ (idxI : Int), 1 ≤ idxI ∧ idxI ≤ (lastCommitted i).index
            ∧ txnEqual (readTxn (history i) idxI) (readTxn (history j) idxJ)))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end ZooKeeper_LowLevel
