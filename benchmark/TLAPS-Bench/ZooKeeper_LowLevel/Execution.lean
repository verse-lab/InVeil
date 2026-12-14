import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FinSet


/-! Executable counterpart of ZooKeeper_LowLevel.lean.
The abstract data operations are realized by records, lists and finite
server sets. The proposal relation is represented by the set of its true
entries. Epochs, zxid components and sequence positions remain Int. -/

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

/-! Executable interpretations of the low-level ZooKeeper data operations.
The finite profile uses two servers. Sequence lengths and record fields
retain their original integer domains. -/

namespace ZkLowLevelFinite

open Zk

abbrev Server := Fin 2
abbrev Epoch := Fin 10
abbrev ServerSet := Bool × Bool

@[veil_decl] structure Txn where
  zxid : Zxid
  value : Int
  ackSid : ServerSet
  epoch : Int

abbrev TxnSeq := List Txn
abbrev ZxidSeq := List Zxid

@[veil_decl] structure Message where
  mtype : MsgType
  mzxid : Zxid
  mdata : Int
  mepoch : Int
  mtruncZxid : Zxid
  msnapZxid : Zxid
  msnapshot : List Txn

abbrev MsgSeq := List Message

@[veil_decl] structure Vote where
  leader : Server
  leaderValid : Bool
  zxid : Zxid
  epoch : Int

@[veil_decl] structure VoteRecord where
  vote : Vote
  round : Int
  state : SrvState
  version : Int

abbrev VoteRow := VoteRecord × VoteRecord

@[veil_decl] structure Notification where
  mtype : NotifType
  msource : Server
  mstate : SrvState
  mround : Int
  mvote : Vote

abbrev NotifSeq := List Notification

@[veil_decl] structure Connection where
  sid : Server
  sidValid : Bool
  syncMode : SyncMode
  nlRcv : Bool

@[veil_decl] structure Proposal where
  source : Server
  epoch : Int
  zxid : Zxid
  data : Int

abbrev ProposalSet := OrdList Proposal

def emptySet : ServerSet := (false, false)

def allServers : ServerSet := (true, true)

def inSet (server : Server) (servers : ServerSet) : Bool :=
  if server = 0 then servers.1 else servers.2

def setAdd (servers : ServerSet) (server : Server) : ServerSet :=
  if server = 0 then (true, servers.2) else (servers.1, true)

-- The ascending order on Fin 2 gives a fixed enumeration of each subset.
def setAt (servers : ServerSet) (index : Int) : Server :=
  if index = 0 ∧ servers.1 then 0 else 1

def constantVoteRow (record : VoteRecord) : VoteRow := (record, record)

def rowVote (row : VoteRow) (server : Server) : VoteRecord :=
  if server = 0 then row.1 else row.2

def putVoteInRow (row : VoteRow) (server : Server) (record : VoteRecord) : VoteRow :=
  if server = 0 then (record, row.2) else (row.1, record)

-- Fixed out-of-domain reads for this instance.
def readNullVote (_ : VoteRow) : VoteRecord := default

def outOfRangeTxn (_ : TxnSeq) (_ : Int) : Txn := default

def outOfRangeQueue (_ : TxnSeq) (_ _ _ : Int) : MsgSeq := []

def seqLen (entries : List α) : Int := entries.length

def seqAt [Inhabited α] (entries : List α) (index : Int) : α :=
  if 1 ≤ index then entries[(index - 1).toNat]?.getD default else default

def singleton (entry : α) : List α := [entry]

def concat (left right : List α) : List α := left ++ right

def readTxn (history : TxnSeq) (index : Int) : Txn :=
  if 1 ≤ index ∧ index ≤ seqLen history then seqAt history index
  else outOfRangeTxn history index

def txnSlice (history : TxnSeq) (lo hi : Int) : TxnSeq :=
  (List.range (hi - lo + 1).toNat).map fun (offset : Nat) => readTxn history (lo + offset)

def txnSet (history : TxnSeq) (index : Int) (txn : Txn) : TxnSeq :=
  if 1 ≤ index then history.set (index - 1).toNat txn else history

def resetAckSids (history : TxnSeq) (server : Server) : TxnSeq :=
  history.map fun txn => { txn with ackSid := setAdd emptySet server }

def addPrefixAck (history : TxnSeq) (bound : Int) (server : Server) : TxnSeq :=
  let updated := (history.take bound.toNat).map fun txn => { txn with ackSid := setAdd txn.ackSid server }
  updated ++ history.drop bound.toNat

def ackInBatches (history : TxnSeq) : MsgSeq :=
  history.map fun txn => ⟨MsgType.ACK, txn.zxid, noData, noEpoch, zeroZxid, zeroZxid, []⟩

def packetsFrom (history : TxnSeq) (lo committed hi : Int) : MsgSeq :=
  (List.range (hi - lo + 1).toNat).flatMap fun (offset : Nat) =>
    let index := lo + (offset : Int)
    let txn := readTxn history index
    let proposal : Message := ⟨MsgType.PROPOSAL, txn.zxid, txn.value, noEpoch, zeroZxid, zeroZxid, []⟩
    let commit : Message := ⟨MsgType.COMMIT, txn.zxid, noData, noEpoch, zeroZxid, zeroZxid, []⟩
    if index ≤ committed then [proposal, commit] else [proposal]

def keepNotif (notification : Notification) : Bool :=
  decide (notification.mtype ≠ NotifType.NONE)

def removeNone (queue : NotifSeq) : NotifSeq := queue.filter keepNotif

def zxidToIndex (history : TxnSeq) (zxid : Zxid) : Int :=
  if zxidEqual zxid zeroZxid then 0
  else
    match (List.range history.length).filter (fun (k : Nat) => zxidEqual (seqAt history (k + 1)).zxid zxid) with
    | [] => seqLen history + 1
    | [k] => (k : Int) + 1
    | _ => -1

def indexOfZxidHelper (history : TxnSeq) (zxid : Zxid) (lo hi : Int) : Int :=
  let found := (List.range (hi - lo + 1).toNat).find? fun (offset : Nat) =>
    zxidCompare (seqAt history (lo + offset)).zxid zxid
  match found with
  | none => hi
  | some offset => lo + (offset : Int) - 1

def lastAckIndexFromFollower (history : TxnSeq) (server : Server) : Int :=
  match (List.range history.length).reverse.find?
      (fun (k : Nat) => inSet server (seqAt history (k + 1)).ackSid) with
  | none => -1
  | some k => (k : Int) + 1

def txnsAndCommittedMatch (txns : TxnSeq) (committed : ZxidSeq) : Bool :=
  committed.length ≤ txns.length &&
    (List.zip ((txns.drop (txns.length - committed.length)).map Txn.zxid) committed).all
      (fun (txnZxid, committedZxid) => zxidEqual txnZxid committedZxid)

def bootstrapProposals : ProposalSet :=
  OrdList.ofList [⟨0, 0, bootstrapZxid, 0⟩, ⟨1, 0, bootstrapZxid, 0⟩]

end ZkLowLevelFinite

open Zk

open scoped Zk ZkLowLevelFinite

namespace ZkLowLevelInstance

abbrev server := ZkLowLevelFinite.Server
abbrev serverSet := ZkLowLevelFinite.ServerSet
abbrev epoch := ZkLowLevelFinite.Epoch
abbrev txnSeq := ZkLowLevelFinite.TxnSeq
abbrev msgSeq := ZkLowLevelFinite.MsgSeq
abbrev notifSeq := ZkLowLevelFinite.NotifSeq
abbrev zxidSeq := ZkLowLevelFinite.ZxidSeq
abbrev txn := ZkLowLevelFinite.Txn
abbrev message := ZkLowLevelFinite.Message
abbrev vote := ZkLowLevelFinite.Vote
abbrev voteRecord := ZkLowLevelFinite.VoteRecord
abbrev notification := ZkLowLevelFinite.Notification
abbrev connection := ZkLowLevelFinite.Connection
abbrev proposal := ZkLowLevelFinite.Proposal
abbrev voteRow := ZkLowLevelFinite.VoteRow
abbrev proposalSet := ZkLowLevelFinite.ProposalSet

abbrev pSet : TSet proposal proposalSet := inferInstance

def makeTxn : Zxid → Int → serverSet → Int → txn := ZkLowLevelFinite.Txn.mk

def txnZxid : txn → Zxid := ZkLowLevelFinite.Txn.zxid

def txnValue : txn → Int := ZkLowLevelFinite.Txn.value

def txnAckSid : txn → serverSet := ZkLowLevelFinite.Txn.ackSid

def txnEpoch : txn → Int := ZkLowLevelFinite.Txn.epoch

def makeMessage : MsgType → Zxid → Int → Int → Zxid → Zxid → txnSeq → message := ZkLowLevelFinite.Message.mk

def msgType : message → MsgType := ZkLowLevelFinite.Message.mtype

def msgZxid : message → Zxid := ZkLowLevelFinite.Message.mzxid

def msgData : message → Int := ZkLowLevelFinite.Message.mdata

def msgEpoch : message → Int := ZkLowLevelFinite.Message.mepoch

def msgTruncZxid : message → Zxid := ZkLowLevelFinite.Message.mtruncZxid

def msgSnapZxid : message → Zxid := ZkLowLevelFinite.Message.msnapZxid

def msgSnapshot : message → txnSeq := ZkLowLevelFinite.Message.msnapshot

def makeVote : server → Bool → Zxid → Int → vote := ZkLowLevelFinite.Vote.mk

def voteLeader : vote → server := ZkLowLevelFinite.Vote.leader

def voteLeaderValid : vote → Bool := ZkLowLevelFinite.Vote.leaderValid

def voteZxid : vote → Zxid := ZkLowLevelFinite.Vote.zxid

def voteEpoch : vote → Int := ZkLowLevelFinite.Vote.epoch

def makeVoteRecord : vote → Int → SrvState → Int → voteRecord := ZkLowLevelFinite.VoteRecord.mk

def recordVote : voteRecord → vote := ZkLowLevelFinite.VoteRecord.vote

def recordRound : voteRecord → Int := ZkLowLevelFinite.VoteRecord.round

def recordState : voteRecord → SrvState := ZkLowLevelFinite.VoteRecord.state

def recordVersion : voteRecord → Int := ZkLowLevelFinite.VoteRecord.version

def constantVoteRow : voteRecord → voteRow := ZkLowLevelFinite.constantVoteRow

def rowVote : voteRow → server → voteRecord := ZkLowLevelFinite.rowVote

def putVoteInRow : voteRow → server → voteRecord → voteRow := ZkLowLevelFinite.putVoteInRow

def readNullVote : voteRow → voteRecord := ZkLowLevelFinite.readNullVote

def makeNotification : NotifType → server → SrvState → Int → vote → notification := ZkLowLevelFinite.Notification.mk

def notificationType : notification → NotifType := ZkLowLevelFinite.Notification.mtype

def notificationSource : notification → server := ZkLowLevelFinite.Notification.msource

def notificationState : notification → SrvState := ZkLowLevelFinite.Notification.mstate

def notificationRound : notification → Int := ZkLowLevelFinite.Notification.mround

def notificationVote : notification → vote := ZkLowLevelFinite.Notification.mvote

def makeConnection : server → Bool → SyncMode → Bool → connection := ZkLowLevelFinite.Connection.mk

def connectionSid : connection → server := ZkLowLevelFinite.Connection.sid

def connectionSidValid : connection → Bool := ZkLowLevelFinite.Connection.sidValid

def connectionSyncMode : connection → SyncMode := ZkLowLevelFinite.Connection.syncMode

def connectionNewLeaderReceived : connection → Bool := ZkLowLevelFinite.Connection.nlRcv

def makeProposal : server → Int → Zxid → Int → proposal := ZkLowLevelFinite.Proposal.mk

def proposalSource : proposal → server := ZkLowLevelFinite.Proposal.source

def proposalEpoch : proposal → Int := ZkLowLevelFinite.Proposal.epoch

def proposalZxid : proposal → Zxid := ZkLowLevelFinite.Proposal.zxid

def proposalData : proposal → Int := ZkLowLevelFinite.Proposal.data

def initialProposalLog : proposalSet := ZkLowLevelFinite.bootstrapProposals

def txnEmpty : txnSeq := []

def txnLen : txnSeq → Int := ZkLowLevelFinite.seqLen

def txnAt : txnSeq → Int → txn := ZkLowLevelFinite.seqAt

def txnSingleton : txn → txnSeq := ZkLowLevelFinite.singleton

def txnConcat : txnSeq → txnSeq → txnSeq := ZkLowLevelFinite.concat

def txnTail : txnSeq → txnSeq := List.tail

def txnItems : txnSeq → List txn := id

def msgEmpty : msgSeq := []

def msgAt : msgSeq → Int → message := ZkLowLevelFinite.seqAt

def msgSingleton : message → msgSeq := ZkLowLevelFinite.singleton

def msgConcat : msgSeq → msgSeq → msgSeq := ZkLowLevelFinite.concat

def msgTail : msgSeq → msgSeq := List.tail

def notifEmpty : notifSeq := []

def notifAt : notifSeq → Int → notification := ZkLowLevelFinite.seqAt

def notifSingleton : notification → notifSeq := ZkLowLevelFinite.singleton

def notifConcat : notifSeq → notifSeq → notifSeq := ZkLowLevelFinite.concat

def notifTail : notifSeq → notifSeq := List.tail

def zxidEmpty : zxidSeq := []

def zxidLen : zxidSeq → Int := ZkLowLevelFinite.seqLen

def zxidAt : zxidSeq → Int → Zxid := ZkLowLevelFinite.seqAt

def zxidSingleton : Zxid → zxidSeq := ZkLowLevelFinite.singleton

def zxidConcat : zxidSeq → zxidSeq → zxidSeq := ZkLowLevelFinite.concat

def txnSlice : txnSeq → Int → Int → txnSeq := ZkLowLevelFinite.txnSlice

def txnSet : txnSeq → Int → txn → txnSeq := ZkLowLevelFinite.txnSet

def resetAckSids : txnSeq → server → txnSeq := ZkLowLevelFinite.resetAckSids

def addPrefixAck : txnSeq → Int → server → txnSeq := ZkLowLevelFinite.addPrefixAck

def ackInBatches : txnSeq → msgSeq := ZkLowLevelFinite.ackInBatches

def packetsFrom : txnSeq → Int → Int → Int → msgSeq := ZkLowLevelFinite.packetsFrom

def removeNone : notifSeq → notifSeq := ZkLowLevelFinite.removeNone

def zxidToIndex : txnSeq → Zxid → Int := ZkLowLevelFinite.zxidToIndex

def indexOfZxidHelper : txnSeq → Zxid → Int → Int → Int := ZkLowLevelFinite.indexOfZxidHelper

def lastAckIndexFromFollower : txnSeq → server → Int := ZkLowLevelFinite.lastAckIndexFromFollower

def txnsAndCommittedMatch : txnSeq → zxidSeq → Bool := ZkLowLevelFinite.txnsAndCommittedMatch

def nullServer : server := 0

def MAXEPOCH : Int := 10

def RequestValue : Int := 0

def idGreater : server → server → Bool := fun a b => a.val < b.val

def nullGt : server → Bool := fun b => (0 : Nat) < b.val

def gtNull : server → Bool := fun a => a.val < (0 : Nat)

def nullNull : Bool := false

def inSet : server → serverSet → Bool := ZkLowLevelFinite.inSet

def emptySet : serverSet := ZkLowLevelFinite.emptySet

def allServers : serverSet := ZkLowLevelFinite.allServers

def setAdd : serverSet → server → serverSet := ZkLowLevelFinite.setAdd

def setAt : serverSet → Int → server := ZkLowLevelFinite.setAt

def outOfRangeTxn : txnSeq → Int → txn := ZkLowLevelFinite.outOfRangeTxn

def outOfRangeQueue : txnSeq → Int → Int → Int → msgSeq := ZkLowLevelFinite.outOfRangeQueue

def tailOfEmptyTxns : txnSeq := []

def epochIdx : epoch → Int := fun e => (e.val : Int) + 1

def txnEqual (t1 t2 : txn) : Bool :=
  zxidEqual (txnZxid t1) (txnZxid t2) && (txnValue t1) == (txnValue t2)

def initialVote : vote :=
  (makeVote nullServer false zeroZxid 0)

def initialVotes : voteRecord :=
  (makeVoteRecord initialVote 0 SrvState.LOOKING 0)

def nullVoteSaysLeading (row : voteRow) : Bool :=
  voteLeaderValid (recordVote (readNullVote row)) &&
    decide (recordState (readNullVote row) = SrvState.LEADING)

def putRec (old : voteRecord) (mvote : vote) (mround : Int) (mstate : SrvState) : voteRecord :=
  if (recordRound old) < mround then
    (makeVoteRecord mvote mround mstate 1)
  else if (recordRound old) = mround then
    (makeVoteRecord mvote ((recordRound old)) mstate ((recordVersion old) + 1))
  else old

def noneNotif : notification :=
  (makeNotification NotifType.NONE nullServer SrvState.LOOKING 0 initialVote)

def initialConnectInfo : connection :=
  (makeConnection nullServer false SyncMode.NONE false)

def bootstrapTxn (all : serverSet) : txn :=
  (makeTxn bootstrapZxid 0 all 0)

def voteEqual (v1 : vote) (r1 : Int) (v2 : vote) (r2 : Int) : Bool :=
  ((voteLeaderValid v1) == (voteLeaderValid v2))
  && (!(voteLeaderValid v1) || (voteLeader v1) == (voteLeader v2))
  && zxidEqual (voteZxid v1) (voteZxid v2) && (voteEpoch v1) == (voteEpoch v2) && r1 == r2

-- With exactly two servers, the entire set is the only strict majority.
def bothServers (predicate : server → Bool) : Bool := predicate 0 && predicate 1

def isQuorum (servers : serverSet) : Bool := bothServers fun server => inSet server servers

def hasVotesQuorum (row : voteRow) (forced : server) (v : vote) (round : Int) : Bool :=
  let supports (n : server) :=
    n == forced || voteEqual (recordVote (rowVote row n)) (recordRound (rowVote row n)) v round
  bothServers supports

def readTxn (his : txnSeq) (i : Int) : txn :=
  if 1 ≤ i ∧ i ≤ txnLen his then txnAt his i else outOfRangeTxn his i

def indexOfZxid (his : txnSeq) (z : Zxid) : Int :=
  if txnLen his = 0 then 0 else
    let idx := zxidToIndex his z
    if idx ≤ txnLen his then idx else indexOfZxidHelper his z 1 (txnLen his)

def lastOfHistory (his : txnSeq) : Cursor :=
  if txnLen his = 0 then zeroCursor else
    { index := txnLen his, zxid := txnZxid (txnAt his (txnLen his)) }

def queuePackets (his : txnSeq) (cur committed endIdx : Int) : msgSeq :=
  if endIdx < cur then msgEmpty
  else if endIdx < 0 then outOfRangeQueue his cur committed endIdx
  else if 1 ≤ cur then packetsFrom his cur committed endIdx
  else msgConcat (outOfRangeQueue his cur committed (-1)) (packetsFrom his 0 committed endIdx)

def syncMsgsOf (his : txnSeq) (zab : ZbState) (lastCommittedIdx acceptedEpoch : Int)
    (lastSeenZxid : Zxid) (lastSeenIndex : Int) (mode : MsgType) : msgSeq :=
  let lastCommittedIndex := if zab = ZbState.BROADCAST then lastCommittedIdx else txnLen his
  let lastProposedIndex := txnLen his
  let queueOrigin := if lastSeenIndex ≥ lastProposedIndex then msgEmpty else
    queuePackets his (lastSeenIndex + 1) lastCommittedIndex lastProposedIndex
  let snapshot := if lastSeenIndex ≤ 0 then txnEmpty else txnSlice his 1 lastSeenIndex
  let syncMsg : message :=
    if mode = MsgType.TRUNC then
      (makeMessage MsgType.TRUNC zeroZxid noData noEpoch lastSeenZxid zeroZxid txnEmpty)
    else if mode = MsgType.DIFF then
      (makeMessage MsgType.DIFF lastSeenZxid noData noEpoch zeroZxid zeroZxid txnEmpty)
    else
      (makeMessage MsgType.SNAP zeroZxid noData noEpoch zeroZxid lastSeenZxid snapshot)
  let newLeaderMsg : message :=
    (makeMessage MsgType.NEWLEADER ({ epoch := acceptedEpoch, counter := 0 }) noData noEpoch zeroZxid zeroZxid txnEmpty)
  msgConcat (msgConcat (msgSingleton syncMsg) queueOrigin) (msgSingleton newLeaderMsg)

def totalOrderPred (v1 : vote) (v2 : vote) : Bool :=
  decide (voteEpoch v1 > voteEpoch v2) ||
    (voteEpoch v1 == voteEpoch v2 &&
      (zxidCompare (voteZxid v1) (voteZxid v2) ||
        (zxidEqual (voteZxid v1) (voteZxid v2) &&
          (if voteLeaderValid v1 then
            if voteLeaderValid v2 then idGreater (voteLeader v1) (voteLeader v2)
            else gtNull (voteLeader v1)
           else if voteLeaderValid v2 then nullGt (voteLeader v2) else nullNull))))

def appendTxnProposals (log : proposalSet) (leader : server) (accepted : Int)
    (entries : txnSeq) : proposalSet :=
  (txnItems entries).foldl (fun log txn =>
    pSet.insert (makeProposal leader accepted (txnZxid txn) (txnValue txn)) log) log

/-- Select the sync mode and last transaction sent.
The nondeterministic tie is provided by the calling procedure. -/
def syncTarget (his : txnSeq) (zab : ZbState) (processed committed snapshot : Cursor)
    (peer : Zxid) (tieBreak : Bool) : Zxid × Int × MsgType :=
  if zxidEqual peer processed.zxid then
    (peer, processed.index, MsgType.DIFF)
  else
    let minCommittedIdx := snapshot.index + 1
    let maxCommittedIdx := if zab = ZbState.BROADCAST then committed.index else txnLen his
    let committedLogEmpty := minCommittedIdx > maxCommittedIdx
    let minCommittedLog := if committedLogEmpty then processed.zxid
                           else txnZxid (readTxn his minCommittedIdx)
    let maxCommittedLog := if committedLogEmpty then processed.zxid
                           else if maxCommittedIdx = 0 then zeroZxid
                           else txnZxid (readTxn his maxCommittedIdx)
    let cmpMax := zxidCompare peer maxCommittedLog
    let cmpMin := zxidCompare minCommittedLog peer
    if cmpMax ∧ (¬ cmpMin ∨ tieBreak) then
      (maxCommittedLog, maxCommittedIdx, MsgType.TRUNC)
    else if cmpMin then
      (processed.zxid, maxCommittedIdx, MsgType.SNAP)
    else
      let lastSeenIndex := zxidToIndex his peer
      if lastSeenIndex ≥ minCommittedIdx ∧ lastSeenIndex ≤ txnLen his then
        (peer, lastSeenIndex, MsgType.DIFF)
      else
        let lastIndex := indexOfZxid his peer
        let lastZxid := if lastIndex = 0 then zeroZxid else txnZxid (readTxn his lastIndex)
        (lastZxid, lastIndex, MsgType.TRUNC)

end ZkLowLevelInstance

open ZkLowLevelInstance

veil module ZooKeeper_LowLevel

-- `veil module` resets `maxRecDepth` to 1024, which a state this wide
-- exceeds while elaborating the initializer; raise it again inside.
set_option maxRecDepth 400000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
-- This counterpart is used for execution. Defer generating symbolic VCs.
set_option veil.deferVCGeneration true
set_option Elab.async false

immutable individual startFromSyncSeed : Bool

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
individual proposalMsgsLog : proposalSet

#gen_state

-- Every source quorum has to contain both servers in this instance.
ghost relation hasConnectingQuorum (i : server) :=
  bothServers fun n => (connecting i n).present

ghost relation hasElectingQuorum (i : server) :=
  bothServers fun n => (electing i n).present && (electing i n).inQuorum

ghost relation hasAckldQuorum (i : server) :=
  bothServers fun n => (ackldRecv i n).present

ghost relation hasBroadcastQuorum (i : server) :=
  bothServers fun n => n == i || (forwarding i n && decide (zabState n = ZbState.BROADCAST))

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
  recvQueue S := (notifEmpty : notifSeq)
  waitNotmsg S := false
  leadingVoteSet S T := false
  electionMsgs S D := (notifEmpty : notifSeq)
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
  packetsSyncNotCommitted S := (txnEmpty : txnSeq)
  packetsSyncCommitted S := (zxidEmpty : zxidSeq)
  msgs S D := (msgEmpty : msgSeq)
  online S := true
  partition S T := false
  epochLeader E S := false
  -- `BootstrapProposalMsgs`: one record per server.
  proposalMsgsLog := initialProposalLog
  if startFromSyncSeed then
    -- Last state of tlc-seed-proposal-in-sync.trace.txt (state 18).
    -- The TLC profile maps s1 to Fin 2 index 0 and s2 to index 1.
    let s1 : server := setAt allServers (0 : Int)
    let s2 : server := setAt allServers (1 : Int)

    let zxid11 : Zxid := { epoch := 1, counter := 1 }
    let zxid12 : Zxid := { epoch := 1, counter := 2 }
    let zxid20 : Zxid := { epoch := 2, counter := 0 }
    let leaderOnly : serverSet := setAdd emptySet s1
    let bootstrapHistory : txnSeq := txnSingleton (bootstrapTxn allServers)
    let leaderTail : txnSeq := txnSingleton (makeTxn zxid12 0 leaderOnly 1)
    let leaderHistory : txnSeq :=
      txnConcat bootstrapHistory
        (txnConcat (txnSingleton (makeTxn zxid11 0 allServers 1)) leaderTail)
    let leaderInitialHistory : txnSeq :=
      txnConcat (txnSingleton (bootstrapTxn leaderOnly))
        (txnConcat (txnSingleton (makeTxn zxid11 0 leaderOnly 1)) leaderTail)
    let followerHistory : txnSeq :=
      txnConcat bootstrapHistory (txnSingleton (makeTxn zxid11 0 emptySet 1))
    let leaderVote : vote := makeVote s1 true zxid12 1
    let received : voteRecord := makeVoteRecord leaderVote 1 SrvState.LOOKING 1
    let blankRow : voteRow := constantVoteRow initialVotes
    let connected : ConnInfo := { present := true, connected := true }
    let elected : ElectInfo := { present := true, peerLastZxid := minusOneZxid, inQuorum := true }
    let syncQueue : msgSeq :=
      msgConcat
        (msgSingleton (makeMessage MsgType.PROPOSAL zxid12 0 noEpoch zeroZxid zeroZxid txnEmpty))
        (msgConcat
          (msgSingleton (makeMessage MsgType.COMMIT zxid12 noData noEpoch zeroZxid zeroZxid txnEmpty))
          (msgSingleton (makeMessage MsgType.NEWLEADER zxid20 noData noEpoch zeroZxid zeroZxid txnEmpty)))

    state S := if S = s1 then SrvState.LEADING else SrvState.FOLLOWING
    currentEpoch S := (if S = s1 then 2 else 1 : Int)
    lastProcessed S := (if S = s1 then { index := 3, zxid := zxid12 }
                         else { index := 2, zxid := zxid11 } : Cursor)
    history S := if S = s1 then leaderHistory else followerHistory
    currentVote S := leaderVote
    logicalClock S := (1 : Int)
    receiveVoteRows S := putVoteInRow blankRow (if S = s1 then s2 else s1) received
    outOfElectionRows S := blankRow
    recvQueue S := (notifEmpty : notifSeq)
    waitNotmsg S := true
    leadingVoteSet S T := decide (S = s1)
    electionMsgs S T := (notifEmpty : notifSeq)
    zabState S := ZbState.SYNCHRONIZATION
    acceptedEpoch S := (2 : Int)
    lastCommitted S := (bootstrapCursor : Cursor)
    lastSnapshot S := (if S = s1 then bootstrapCursor else zeroCursor : Cursor)
    initialHistory S := if S = s1 then leaderInitialHistory else followerHistory
    learners S T := decide (S = s1)
    connecting S T := if S = s1 then connected else absentConn
    electing S T := if S = s1 then elected else absentElect
    ackldRecv S T := if S = s1 ∧ T = s1 then connected else absentConn
    forwarding S T := decide (S = s1 ∧ T = s2)
    tempMaxEpoch S := (if S = s1 then 2 else 0 : Int)
    connectInfo S := if S = s1 then initialConnectInfo else makeConnection s1 true SyncMode.DIFF false
    backupHistory S := bootstrapHistory
    backupCommitted S := (bootstrapCursor : Cursor)
    packetsSyncNotCommitted S := (txnEmpty : txnSeq)
    packetsSyncCommitted S := (zxidEmpty : zxidSeq)
    msgs S T := if S = s1 ∧ T = s2 then syncQueue else msgEmpty
    online S := true
    partition S T := decide (S ≠ T)
    epochLeader E S := decide (S = s1 ∧ (epochIdx E = 1 ∨ epochIdx E = 2))
    proposalMsgsLog :=
      pSet.insert (makeProposal s1 0 bootstrapZxid 0)
        (pSet.insert (makeProposal s2 0 bootstrapZxid 0)
          (pSet.insert (makeProposal s1 1 zxid11 0)
            (pSet.insert (makeProposal s1 1 zxid12 0)
              (pSet.insert (makeProposal s1 2 zxid12 0) pSet.empty))))
}

/-! ## Derived operators that read the module state

These mirror `ZkV3_7_0Model.tla` operators that are defined in terms of the
variables, so they are `ghost` declarations rather than Lean functions. -/

-- `ZkV3_7_0Model!LastProposed`.
ghost function lastProposedOf (i : server) : Cursor := lastOfHistory (history i)

-- `ZkV3_7_0Model!LastQueued`.
ghost function lastQueuedOf (i : server) : Cursor :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    lastOfHistory (history i)
  else
    let packetsInSync := packetsSyncNotCommitted i
    let lenSync := txnLen packetsInSync
    if lenSync = 0 then lastOfHistory (history i)
    else { index := txnLen (history i) + lenSync,
           zxid := (txnZxid (readTxn packetsInSync lenSync)) }

-- `ZkV3_7_0Model!LastCommitted`.
ghost function lastCommittedOf (i : server) : Cursor :=
  if zabState i = ZbState.BROADCAST then lastCommitted i
  else if state i = SrvState.LEADING then
    let lastInitialIndex := txnLen (initialHistory i)
    if lastInitialIndex = 0 then zeroCursor
    else { index := lastInitialIndex,
           zxid := (txnZxid (readTxn (history i) lastInitialIndex)) }
  else if state i = SrvState.FOLLOWING then
    let completeHis := txnConcat (history i) (packetsSyncNotCommitted i)
    let packetsCommitted := packetsSyncCommitted i
    let lenCommitted := zxidLen packetsCommitted
    if lenCommitted = 0 then
      let lastIndex := txnLen (history i)
      let lastInitialIndex := txnLen (initialHistory i)
      if lastIndex = lastInitialIndex then
        (if lastIndex = 0 then zeroCursor
         else { index := lastIndex,
                zxid := (txnZxid (readTxn (history i) lastIndex)) })
      else if lastInitialIndex < (lastCommitted i).index then lastCommitted i
      else if lastInitialIndex = 0 then zeroCursor
      else { index := lastInitialIndex,
             zxid := (txnZxid (readTxn (history i) lastInitialIndex)) }
    else
      let z := zxidAt packetsCommitted lenCommitted
      { index := zxidToIndex completeHis z, zxid := z }
  else lastCommitted i

-- `ZkV3_7_0Model!TxnWithIndex`.
ghost function txnWithIndexOf (i : server) (idx : Int) : txn :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    readTxn (history i) idx
  else readTxn (txnConcat (history i) (packetsSyncNotCommitted i)) idx

-- `ZkV3_7_0Model!PendingTxns`.
ghost function pendingTxnsOf (i : server) : txnSeq :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    txnSlice (history i) ((lastCommitted i).index + 1) (txnLen (history i))
  else
    let completeHis := txnConcat (history i) (packetsSyncNotCommitted i)
    if zxidLen (packetsSyncCommitted i) = 0 then
      txnSlice completeHis (txnLen (history i) + 1) (txnLen completeHis)
    else txnSlice completeHis ((lastCommittedOf i).index + 1)
           (txnLen completeHis)

-- `ZkV3_7_0Model!CommittedTxns`.
ghost function committedTxnsOf (i : server) : txnSeq :=
  if state i ≠ SrvState.FOLLOWING ∨ zabState i ≠ ZbState.SYNCHRONIZATION then
    txnSlice (history i) 1 (lastCommitted i).index
  else
    let completeHis := txnConcat (history i) (packetsSyncNotCommitted i)
    if zxidLen (packetsSyncCommitted i) = 0 then history i
    else txnSlice completeHis 1 (lastCommittedOf i).index

attribute [local nextSimp, local smtSimp]
  lastProposedOf lastQueuedOf lastCommittedOf txnWithIndexOf pendingTxnsOf committedTxnsOf

/-! ## Message helpers

`msgs[i][j]` and `electionMsgs[i][j]` are the channels from `i` to `j`.
Veil statements run in sequence while TLA+ conjuncts are simultaneous, so
where a TLA+ helper reads a primed variable the corresponding update is
performed before the helper below. -/

procedure Send (i : server) (j : server) (m : message) {
  msgs i j := msgConcat (msgs i j) (msgSingleton m)
}

procedure SendPackets (i : server) (j : server) (ms : msgSeq) {
  msgs i j := msgConcat (msgs i j) ms
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i][j] = msgs[i][j] \o ms]`:
-- both right-hand sides read the old `msgs`, so `oldIJ` is bound first (when
-- `i = j` the second update overrides the first, as in TLA+).
procedure DiscardAndSendPackets (i : server) (j : server)
    (ms : msgSeq) {
  let oldIJ := msgs i j
  msgs j i := msgTail (msgs j i)
  msgs i j := msgConcat oldIJ ms
}

procedure Discard (i : server) (j : server) {
  if msgs i j ≠ msgEmpty then
    msgs i j := msgTail (msgs i j)
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i][j] = Append(msgs[i][j], m)]`;
-- `oldIJ` as in `DiscardAndSendPackets`.
procedure Reply (i : server) (j : server) (m : message) {
  let oldIJ := msgs i j
  msgs j i := msgTail (msgs j i)
  msgs i j := msgConcat oldIJ (msgSingleton m)
}

procedure Clean (i : server) (j : server) {
  msgs j i := (msgEmpty : msgSeq)
  msgs i j := (msgEmpty : msgSeq)
}

-- `CleanInputBuffer(i)`. Its only upstream call passes `{i}` and is
-- therefore a no-op (`NodeCrash`); the procedure is kept to mirror the
-- operator but is not called.
procedure CleanInputBufferOne (i : server) {
  msgs S i := (msgEmpty : msgSeq)
}

-- `Broadcast(i, m)`: every `forwarding[i]` member other than `i`.
procedure Broadcast (i : server) (m : message) {
  msgs i V := if forwarding i V ∧ V ≠ i then msgConcat (msgs i V) (msgSingleton m) else msgs i V
}

-- `[msgs EXCEPT ![j][i] = Tail(msgs[j][i]), ![i] = [v \in Server |-> ...]]`:
-- the row update reads the old row, and when `j = i` it replaces the row the
-- `Tail` was written into.  So the row is updated first and the `Tail` is
-- applied only when `j ≠ i`; for the same reason in the next two procedures.
procedure DiscardAndBroadcast (i : server) (j : server) (m : message) {
  msgs i V := if forwarding i V ∧ V ≠ i then msgConcat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := msgTail (msgs j i)
}

-- `DiscardAndBroadcastLEADERINFO`: the connected `connecting'` sids that are
-- learners of `i`.
procedure DiscardAndBroadcastConnecting (i : server) (j : server)
    (m : message) {
  msgs i V := if (connecting i V).present ∧ (connecting i V).connected
                 ∧ learners i V ∧ V ≠ i
              then msgConcat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := msgTail (msgs j i)
}

-- `DiscardAndBroadcastUPTODATE`: the connected `ackldRecv'` sids.
procedure DiscardAndBroadcastAckld (i : server) (j : server)
    (m : message) {
  msgs i V := if (ackldRecv i V).present ∧ (ackldRecv i V).connected
                 ∧ learners i V ∧ V ≠ i
              then msgConcat (msgs i V) (msgSingleton m) else msgs i V
  if j ≠ i then
    msgs j i := msgTail (msgs j i)
}

procedure BroadcastNotmsg (i : server) (m : notification) {
  electionMsgs i V := if V ≠ i then notifConcat (electionMsgs i V) (notifSingleton m) else electionMsgs i V
}

procedure DiscardNotmsg (i : server) (j : server) {
  electionMsgs i j :=
    if electionMsgs i j ≠ notifEmpty then notifTail (electionMsgs i j)
    else (notifEmpty : notifSeq)
}

-- `[electionMsgs EXCEPT ![i][j] = Append(electionMsgs[i][j], m),
--                        ![j][i] = Tail(electionMsgs[j][i])]`: both read the
-- old value, so `oldJI` is bound first.
procedure ReplyNotmsg (i : server) (j : server) (m : notification) {
  let oldJI := electionMsgs j i
  electionMsgs i j := notifConcat (electionMsgs i j) (notifSingleton m)
  electionMsgs j i := notifTail oldJI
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
  recvQueue i := (notifEmpty : notifSeq)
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
  msgs SS V := if V = i ∨ learners i V then (msgEmpty : msgSeq)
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
  learners i T := decide (T = i)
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
  packetsSyncNotCommitted i := (txnEmpty : txnSeq)
  packetsSyncCommitted i := (zxidEmpty : zxidSeq)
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
  let hasQuorums1 := hasVotesQuorum (receiveVoteRows i)
    (notificationSource n) (notificationVote n) (notificationRound n)
  -- CheckLeader observes newVotes even when the row is not stored.
  let newVotes := putVoteInRow (receiveVoteRows i) (notificationSource n) newAtSource
  let leaderRec := rowVote newVotes (voteLeader (notificationVote n))
  let check1 : Bool := if voteLeaderValid (notificationVote n) then
      if voteLeader (notificationVote n) = i then decide (notificationRound n = lc)
      else voteLeaderValid (recordVote leaderRec) && decide (recordState leaderRec = SrvState.LEADING)
    else nullVoteSaysLeading newVotes
  let leaveOk1 := (notificationRound n) = lc ∧ hasQuorums1 ∧ check1
  if (notificationRound n) = lc then
    receiveVoteRows i := newVotes
  if leaveOk1 then
    if (voteLeaderValid (notificationVote n)) ∧ (voteLeader (notificationVote n)) = i then
      state i := SrvState.LEADING
      leadingVoteSet i S := decide (S = (notificationSource n)
        ∨ voteEqual (recordVote ((rowVote (receiveVoteRows i) S))) (recordRound ((rowVote (receiveVoteRows i) S))) (notificationVote n) (notificationRound n))
    else
      state i := SrvState.FOLLOWING
    currentVote i := ((makeVote ((voteLeader (notificationVote n))) ((voteLeaderValid (notificationVote n))) ((voteZxid (notificationVote n))) ((voteEpoch (notificationVote n))))
                      : vote)
  else
    let ooNewAtSource := putRec ((rowVote (outOfElectionRows i) (notificationSource n))) (notificationVote n) (notificationRound n) (notificationState n)
    let newOutOfElection := putVoteInRow (outOfElectionRows i) (notificationSource n) ooNewAtSource
    outOfElectionRows i := newOutOfElection
    let hasQuorums2 := hasVotesQuorum (outOfElectionRows i)
      (notificationSource n) (notificationVote n) (notificationRound n)
    let ooLeaderRec := rowVote newOutOfElection (voteLeader (notificationVote n))
    let check2 : Bool := if voteLeaderValid (notificationVote n) then
        if voteLeader (notificationVote n) = i then decide (notificationRound n = lc)
        else voteLeaderValid (recordVote ooLeaderRec) && decide (recordState ooLeaderRec = SrvState.LEADING)
      else nullVoteSaysLeading newOutOfElection
    if hasQuorums2 ∧ check2 then
      logicalClock i := (notificationRound n)
      if (voteLeaderValid (notificationVote n)) ∧ (voteLeader (notificationVote n)) = i then
        state i := SrvState.LEADING
        leadingVoteSet i S := decide (S = (notificationSource n)
          ∨ voteEqual (recordVote ((rowVote (outOfElectionRows i) S))) (recordRound ((rowVote (outOfElectionRows i) S)))
              (notificationVote n) (notificationRound n))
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
  require electionMsgs j i ≠ notifEmpty
  let notmsg := notifAt (electionMsgs j i) 1
  let toSend : notification :=
    (makeNotification NotifType.NOTIFICATION i (state i) (logicalClock i) (currentVote i))
  if state i = SrvState.LOOKING then
    recvQueue i := notifConcat (removeNone (recvQueue i)) (notifSingleton notmsg)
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
  require ∀ (J : server), electionMsgs J i = notifEmpty
  require recvQueue i = notifEmpty
  recvQueue i := notifConcat (recvQueue i) (notifSingleton noneNotif)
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
    let hasQuorum := hasVotesQuorum (receiveVoteRows i) i (currentVote i) (notificationRound n)
    if hasQuorum then
      waitNotmsg i := true
}

action FLEHandleNotmsg (i : server) {
  require online i
  require state i = SrvState.LOOKING
  require ¬ waitNotmsg i
  require recvQueue i ≠ notifEmpty
  let n := notifAt (recvQueue i) 1
  if (notificationType n) = NotifType.NONE then
    BroadcastNotmsg i (makeNotification NotifType.NOTIFICATION i SrvState.LOOKING (logicalClock i) (currentVote i))
  else if (notificationState n) = SrvState.LOOKING then
    HandleLookingNotmsg i n
  else
    ReceivedFollowingAndLeadingNotification i n
    InitHistoryStep i
  recvQueue i := notifTail (recvQueue i)
  ZabTurnAfterElection i
}

action FLEWaitNewNotmsg (i : server) {
  require online i
  require state i = SrvState.LOOKING
  require waitNotmsg i
  if recvQueue i ≠ notifEmpty ∧ (notificationType (notifAt (recvQueue i) 1)) = NotifType.NOTIFICATION then
    let n := notifAt (recvQueue i) 1
    if totalOrderPred (notificationVote n) (currentVote i) then
      waitNotmsg i := false
      recvQueue i := notifConcat (notifTail (recvQueue i)) (notifSingleton n)
    else
      recvQueue i := notifTail (recvQueue i)
  else
    require recvQueue i = notifEmpty ∨ (notificationType (notifAt (recvQueue i) 1)) = NotifType.NONE
    let electedSelf := (voteLeaderValid (currentVote i)) ∧ (voteLeader (currentVote i)) = i
    let lcl := logicalClock i
    if electedSelf then
      state i := SrvState.LEADING
      leadingVoteSet i S := decide (S = i
        ∨ voteEqual (recordVote ((rowVote (receiveVoteRows i) S))) (recordRound ((rowVote (receiveVoteRows i) S)))
            (currentVote i) lcl)
    else
      state i := SrvState.FOLLOWING
    InitHistoryStep i
    ZabTurnAfterElection i
}

/-! ## Synchronisation helpers (`ZkV3_7_0Model.tla`) -/

-- `ZkV3_7_0Model!UpdateAckSid(history[i], lastSeenIndex, j)`.
procedure UpdateAckSidStep (i : server) (j : server) (lastSeenIndex : Int) {
  let numToProcess := if txnLen (history i) ≤ lastSeenIndex then txnLen (history i)
                      else lastSeenIndex
  if txnLen (history i) ≠ 0 ∧ lastSeenIndex ≠ 0 then
    history i := addPrefixAck (history i) numToProcess j
}

-- `ZkV3_7_0Model!SendSyncMsgs(i, j, lastSeenZxid, lastSeenIndex, mode, FALSE)`.
-- `LeaderSyncFollower` is the only caller and always passes
-- `needRemoveHead = FALSE`, so only the `SendPackets` branch appears here.
procedure SendSyncMsgs (i : server) (j : server) (lastSeenZxid : Zxid)
    (lastSeenIndex : Int) (mode : MsgType) {
  let lastProposedIndex := txnLen (history i)
  -- `setPacketsForChecking`: the records of `his[k]`, `k \in cur..end`
  -- (empty when `lastSeenIndex >= lastProposedIndex`).
  let forChecking := txnSlice (history i) (lastSeenIndex + 1)
                       lastProposedIndex
  msgs i j := msgConcat (msgs i j)
    (syncMsgsOf (history i) (zabState i) (lastCommitted i).index (acceptedEpoch i)
      lastSeenZxid lastSeenIndex mode)
  proposalMsgsLog := appendTxnProposals proposalMsgsLog i (acceptedEpoch i) forChecking
  forwarding i j := true
  if mode = MsgType.TRUNC ∨ mode = MsgType.DIFF then
    UpdateAckSidStep i j lastSeenIndex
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
    -- Removing either server leaves no strict majority.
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
  let role := state i
  let conn := connectInfo i
  if role = SrvState.FOLLOWING ∧ ¬ connectionSidValid conn then
    FollowerShutdown i
    -- Upstream writes `CleanInputBuffer({i})`. With atomic server IDs the
    -- singleton set never equals a receiver, so the message buffer is kept.
  else if role = SrvState.FOLLOWING ∨ role = SrvState.LEADING then
    -- The remaining learners cannot form a strict majority when i leaves.
    let leader := if role = SrvState.LEADING then i else connectionSid conn
    LeaderShutdown leader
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
  Send j i (makeMessage MsgType.FOLLOWERINFO ({ epoch := acceptedEpoch j, counter := 0 }) noData noEpoch zeroZxid zeroZxid txnEmpty)
}

action LeaderProcessFOLLOWERINFO (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.FOLLOWERINFO
  let msg := msgAt (msgs j i) 1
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
        (makeMessage MsgType.LEADERINFO ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid txnEmpty)
    else
      Discard j i
  else
    Reply i j (makeMessage MsgType.LEADERINFO ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid txnEmpty)
}

action FollowerProcessLEADERINFO (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.LEADERINFO
  let msg := msgAt (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let newEpoch := (msgZxid msg).epoch
  if newEpoch ≥ acceptedEpoch i then
    if zabState i = ZbState.DISCOVERY then
      if newEpoch > acceptedEpoch i then
        acceptedEpoch i := newEpoch
        Reply i j (makeMessage MsgType.ACKEPOCH ((lastProcessed i).zxid) noData (currentEpoch i) zeroZxid zeroZxid txnEmpty)
      else
        Reply i j (makeMessage MsgType.ACKEPOCH ((lastProcessed i).zxid) noData (-1) zeroZxid zeroZxid txnEmpty)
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
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.ACKEPOCH
  let msg := msgAt (msgs j i) 1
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
          epochLeader E i := epochLeader E i || decide (epochIdx E = newLeaderEpoch)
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
  -- Both TRUNC and SNAP can be enabled when the inequalities overlap.
  -- In the equal-zxid DIFF case both choices give the same target.
  let processed := lastProcessed i
  let tieBreak : Bool :| True
  let target := syncTarget (history i) (zabState i) processed (lastCommitted i)
                  (lastSnapshot i) peerLastZxid tieBreak
  SendSyncMsgs i j target.1 target.2.1 target.2.2
  electing i j := ({ present := true, peerLastZxid := minusOneZxid,
                     inQuorum := (electing i j).inQuorum } : ElectInfo)
}

-- `ZkV3_7_0Model!FollowerProcessSyncMessageOK(i, j)` after its guards,
-- which `FollowerProcessSyncMessage` states (a `require` inside a procedure
-- would be an assertion).
procedure FollowerProcessSyncMessageOK (i : server) (j : server) {
  let msg := msgAt (msgs j i) 1
  if zabState i = ZbState.SYNCHRONIZATION then
    if (msgType msg) = MsgType.DIFF then
      connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.DIFF ((connectionNewLeaderReceived (connectInfo i)))) : connection)
    else if (msgType msg) = MsgType.TRUNC then
      connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.TRUNC ((connectionNewLeaderReceived (connectInfo i)))) : connection)
      -- `truncOk` holds here; the action requires it.
      let truncIndex := zxidToIndex (history i) (msgTruncZxid msg)
      history i := if truncIndex ≤ 0 then (txnEmpty : txnSeq)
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
      lastProcessed i := ({ index := txnLen (history i),
                            zxid := (msgSnapZxid msg) } : Cursor)
      lastCommitted i := ({ index := txnLen (history i),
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
    ∧ msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.TRUNC
    ∧ ¬ (0 ≤ zxidToIndex (history i) (msgTruncZxid (msgAt (msgs j i) 1))
         ∧ zxidToIndex (history i) (msgTruncZxid (msgAt (msgs j i) 1)) ≤ txnLen (history i))
  if rejectTrunc then
    NodeCrashStep i
  else
    -- The guards of `FollowerProcessSyncMessageOK(i, j)`.
    require online i
    require state i = SrvState.FOLLOWING
    require msgs j i ≠ msgEmpty
    require (msgType (msgAt (msgs j i) 1)) = MsgType.DIFF
            ∨ (msgType (msgAt (msgs j i) 1)) = MsgType.TRUNC
            ∨ (msgType (msgAt (msgs j i) 1)) = MsgType.SNAP
    require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
    -- The TRUNC arm (under `stateOk`) is `truncOk /\ ...`, with
    -- `truncOk == truncIndex >= 0 /\ truncIndex <= Len(history[i])` and no
    -- `~truncOk` alternative.
    require (zabState i = ZbState.SYNCHRONIZATION
             ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.TRUNC) →
            (0 ≤ zxidToIndex (history i) (msgTruncZxid (msgAt (msgs j i) 1))
             ∧ zxidToIndex (history i) (msgTruncZxid (msgAt (msgs j i) 1)) ≤ txnLen (history i))
    FollowerProcessSyncMessageOK i j
}

action FollowerProcessPROPOSALInSync (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.PROPOSAL
  require zabState i = ZbState.SYNCHRONIZATION
  let msg := msgAt (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  if isNextZxid (lastQueuedOf i).zxid (msgZxid msg) then
    packetsSyncNotCommitted i := txnConcat (packetsSyncNotCommitted i)
      (txnSingleton (makeTxn (msgZxid msg) (msgData msg) emptySet (acceptedEpoch i)))
  Discard j i
}

action FollowerProcessCOMMITInSync (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.COMMIT
  require zabState i = ZbState.SYNCHRONIZATION
  let msg := msgAt (msgs j i) 1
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
      history i := txnConcat (history i) (txnSingleton committedTxn)
      lastCommitted i := ({ index := txnLen (history i),
                            zxid := (txnZxid committedTxn) } : Cursor)
      lastProcessed i := lastCommitted i
      packetsSyncNotCommitted i :=
        if packetsSyncNotCommitted i = txnEmpty then tailOfEmptyTxns
        else txnTail (packetsSyncNotCommitted i)
    else
      packetsSyncCommitted i := zxidConcat (packetsSyncCommitted i) (zxidSingleton (msgZxid msg))
  Discard j i
}

action FollowerProcessNEWLEADER (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.NEWLEADER
  let msg := msgAt (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let packetsInSync := packetsSyncNotCommitted i
  let queueToSend : msgSeq := msgConcat
    (msgSingleton (makeMessage MsgType.ACKLD (msgZxid msg) noData noEpoch zeroZxid zeroZxid txnEmpty))
    (ackInBatches packetsInSync)
  -- `SnapshotNeeded(i)` reads `connectInfo[i].syncMode` before the update.
  let snapNeeded := (connectionSyncMode (connectInfo i)) = SyncMode.TRUNC
                    ∨ (connectionSyncMode (connectInfo i)) = SyncMode.SNAP
  currentEpoch i := acceptedEpoch i
  history i := txnConcat (history i) packetsInSync
  packetsSyncNotCommitted i := (txnEmpty : txnSeq)
  connectInfo i := ((makeConnection ((connectionSid (connectInfo i))) ((connectionSidValid (connectInfo i))) SyncMode.NONE true)
                    : connection)
  if snapNeeded then
    TakeSnapshot i
  DiscardAndSendPackets i j queueToSend
}

action LeaderProcessACKLD (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.ACKLD
  let msg := msgAt (msgs j i) 1
  require learners i j
  let uptodate := ((makeMessage MsgType.UPTODATE ({ epoch := acceptedEpoch i, counter := 0 }) noData noEpoch zeroZxid zeroZxid txnEmpty) : message)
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
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.UPTODATE
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  -- `FollowerCommitInBatches` reads `CommittedTxns(i)` and `LastCommitted(i)`
  -- on the unprimed state, so both are bound before anything is assigned.
  let packetsNotCommitted := packetsSyncNotCommitted i
  let msAck : msgSeq := ackInBatches packetsNotCommitted
  let matched := txnsAndCommittedMatch (committedTxnsOf i) (packetsSyncCommitted i)
  let lc := lastCommittedOf i
  currentVote i := ((makeVote ((voteLeader (currentVote i))) ((voteLeaderValid (currentVote i))) ((voteZxid (currentVote i))) (acceptedEpoch i)) : vote)
  history i := txnConcat (history i) packetsNotCommitted
  DiscardAndSendPackets i j msAck
  if matched then
    lastCommitted i := lc
    lastProcessed i := lc
  packetsSyncNotCommitted i := (txnEmpty : txnSeq)
  packetsSyncCommitted i := (zxidEmpty : zxidSeq)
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
  history i := txnConcat (history i)
    (txnSingleton (makeTxn newZxid RequestValue (setAdd emptySet i) (acceptedEpoch i)))
  -- `ShouldSnapshot(i)`
  if (lastCommitted i).index - (lastSnapshot i).index ≥ 2 then
    TakeSnapshot i
  Broadcast i (makeMessage MsgType.PROPOSAL newZxid RequestValue noEpoch zeroZxid zeroZxid txnEmpty)
  proposalMsgsLog := pSet.insert
    (makeProposal i (acceptedEpoch i) newZxid RequestValue) proposalMsgsLog
}

action FollowerProcessPROPOSAL (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.PROPOSAL
  require zabState i = ZbState.BROADCAST
  let msg := msgAt (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  if isNextZxid (lastQueuedOf i).zxid (msgZxid msg) then
    history i := txnConcat (history i)
      (txnSingleton (makeTxn (msgZxid msg) (msgData msg) emptySet (acceptedEpoch i)))
    if (lastCommitted i).index - (lastSnapshot i).index ≥ 2 then
      TakeSnapshot i
    Reply i j (makeMessage MsgType.ACK ((msgZxid msg)) noData noEpoch zeroZxid zeroZxid txnEmpty)
}

action LeaderProcessACK (i : server) (j : server) {
  require online i
  require state i = SrvState.LEADING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.ACK
  let msg := msgAt (msgs j i) 1
  require learners i j
  let outstanding := (lastCommittedOf i).index < (lastProposedOf i).index
  let hasCommitted := ¬ zxidCompare (msgZxid msg) (lastCommittedOf i).zxid
  let index := zxidToIndex (history i) (msgZxid msg)
  let ackIndex := lastAckIndexFromFollower (history i) j
  if (index ≥ 1 ∧ index ≤ (lastProposedOf i).index)
     ∧ (ackIndex = -1 ∨ ackIndex + 1 = index) then
    let oldTxn := readTxn (history i) index
    let txnAfterAddAck :=
      ((makeTxn ((txnZxid oldTxn)) ((txnValue oldTxn)) (setAdd (txnAckSid oldTxn) j) ((txnEpoch oldTxn))) : txn)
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
          (makeMessage MsgType.COMMIT ((msgZxid msg)) noData noEpoch zeroZxid zeroZxid txnEmpty)
        lastProcessed i := ({ index := index, zxid := (msgZxid msg) } : Cursor)
  else
    Discard j i
}

action FollowerProcessCOMMIT (i : server) (j : server) {
  require online i
  require state i = SrvState.FOLLOWING
  require msgs j i ≠ msgEmpty ∧ (msgType (msgAt (msgs j i) 1)) = MsgType.COMMIT
  require zabState i = ZbState.BROADCAST
  let msg := msgAt (msgs j i) 1
  require (connectionSidValid (connectInfo i)) ∧ (connectionSid (connectInfo i)) = j
  let pendingTxns := pendingTxnsOf i
  let oldIndex := (lastCommitted i).index
  if txnLen pendingTxns ≠ 0 then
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
        pSet.contains p proposalMsgsLog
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
      pSet.contains p1 proposalMsgsLog → pSet.contains p2 proposalMsgsLog →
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
/-- `\A x \in 1..n : P(x)`. -/
instance (priority := high) zkDecIntRange (n : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ x : Int, (1 ≤ x ∧ x ≤ n) → P x) :=
  decidable_of_iff ((List.range n.toNat).all fun k => decide (P ((k : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x hx
      have := h (x - 1).toNat (by omega)
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega] at this
    · intro h k hk
      exact h _ ⟨by omega, by omega⟩)

/-- `PrefixConsistency`: `\A x \in 1..Minimum({a, b}) : P(x)`. -/
instance (priority := high) zkDecIntRangeMin (a b : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ x : Int, (1 ≤ x ∧ x ≤ a ∧ x ≤ b) → P x) :=
  decidable_of_iff ((List.range a.toNat).all fun k => decide ((k : Int) + 1 ≤ b → P ((k : Int) + 1)))
    (by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h x hx
        have := h (x - 1).toNat (by omega)
        rw [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega] at this
        exact this hx.2.2
      · intro h k hk hb
        exact h _ ⟨by omega, by omega, hb⟩)

/-- `\E x \in 1..n : P(x)`. -/
instance (priority := high) zkDecIntRangeExists (n : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ x : Int, 1 ≤ x ∧ x ≤ n ∧ P x) :=
  decidable_of_iff ((List.range n.toNat).any fun k => decide (P ((k : Int) + 1))) (by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hp⟩
      exact ⟨(k : Int) + 1, by omega, by omega, hp⟩
    · rintro ⟨x, h1, h2, hp⟩
      refine ⟨(x - 1).toNat, by omega, ?_⟩
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega])

/-- `Agreement`, `GlobalPrimaryOrder`: `\A x \in 1..a, y \in 1..b : P(x, y)`. -/
instance (priority := high) zkDecIntRange2 (a b : Int) (P : Int → Int → Prop)
    [∀ x y, Decidable (P x y)] :
    Decidable (∀ x y : Int, (1 ≤ x ∧ x ≤ a ∧ 1 ≤ y ∧ y ≤ b) → P x y) :=
  decidable_of_iff ((List.range a.toNat).all fun k => (List.range b.toNat).all fun l =>
      decide (P ((k : Int) + 1) ((l : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x y hxy
      have := h (x - 1).toNat (by omega) (y - 1).toNat (by omega)
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega,
        show (((y - 1).toNat : Nat) : Int) + 1 = y by omega] at this
    · intro h k hk l hl
      exact h _ _ ⟨by omega, by omega, by omega, by omega⟩)

/-- `TotalOrder`: `\A x \in 1..m : \A y \in (x + 1)..n : P(x, y)`. -/
instance (priority := high) zkDecIntRangeTri (m n : Int) (P : Int → Int → Prop)
    [∀ x y, Decidable (P x y)] :
    Decidable (∀ x y : Int, (1 ≤ x ∧ x ≤ m ∧ x + 1 ≤ y ∧ y ≤ n) → P x y) :=
  decidable_of_iff ((List.range m.toNat).all fun k => (List.range n.toNat).all fun l =>
      decide ((k : Int) + 1 + 1 ≤ (l : Int) + 1 → P ((k : Int) + 1) ((l : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x y hxy
      have := h (x - 1).toNat (by omega) (y - 1).toNat (by omega)
      rw [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega,
        show (((y - 1).toNat : Nat) : Int) + 1 = y by omega] at this
      exact this hxy.2.2.1
    · intro h k hk l hl hkl
      exact h _ _ ⟨by omega, by omega, hkl, by omega⟩)

/-- `Integrity`: `\E p \in proposalMsgsLog : P(p)`. -/
instance (priority := high) zkDecBex {α κ : Type} [TSet α κ] (s : κ) (P : α → Prop)
    [DecidablePred P] : Decidable (∃ a : α, TSet.contains a s = true ∧ P a) :=
  decidable_of_iff ((TSet.toList s).any fun a => decide (P a)) (by
    simp only [List.any_eq_true, decide_eq_true_eq, ← TSet.toList_contains_iff])

/-- `LocalPrimaryOrder`: `\A p1, p2 \in proposalMsgsLog : P(p1, p2)`. -/
instance (priority := high) zkDecBall2 {α κ : Type} [TSet α κ] (s : κ) (P : α → α → Prop)
    [∀ a b, Decidable (P a b)] :
    Decidable (∀ a b : α, TSet.contains a s = true → TSet.contains b s = true → P a b) :=
  decidable_of_iff ((TSet.toList s).all fun a => (TSet.toList s).all fun b => decide (P a b)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, ← TSet.toList_contains_iff]
    exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩)

#gen_executable
#register_module

-- INVEIL_CHECK

end ZooKeeper_LowLevel
