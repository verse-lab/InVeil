/-! The port's vocabulary on this counterpart's states (α). The port's sorts
are the counterpart's abbreviations (`server` is `Fin 2`, `serverSet` is
`Bool × Bool`, `epoch` is `Fin 10`, sequences are lists, records are
structures). The theory symbols the counterpart defines under the port's names and
types are passed through at the end. -/

set_option autoImplicit false

-- The port's sorts that the counterpart keeps as abbreviations of the same name.
abbrev port_server := server
abbrev port_serverSet := serverSet
abbrev port_epoch := epoch
abbrev port_txnSeq := txnSeq
abbrev port_msgSeq := msgSeq
abbrev port_notifSeq := notifSeq
abbrev port_zxidSeq := zxidSeq
abbrev port_txn := txn
abbrev port_message := message
abbrev port_vote := vote
abbrev port_voteRecord := voteRecord
abbrev port_notification := notification
abbrev port_connection := connection
abbrev port_proposal := proposal
abbrev port_voteRow := voteRow

instance : TLA.FinSet server serverSet where
  mem := inSet
  empty := emptySet
  insert s ss := setAdd ss s
  remove s ss := if s = 0 then (false, ss.2) else (ss.1, false)
  inter ss ts := (ss.1 && ts.1, ss.2 && ts.2)
  union ss ts := (ss.1 || ts.1, ss.2 || ts.2)
  diff ss ts := (ss.1 && !ts.1, ss.2 && !ts.2)
  card ss := (if ss.1 then 1 else 0) + (if ss.2 then 1 else 0)

-- `proposalMsgsLog`: the port's set of logged proposals, as membership in the
-- ordered list.
def port_proposalMsgsLog (proposalMsgsLog : proposalSet) : proposal → Bool :=
  fun p => pSet.contains p proposalMsgsLog

-- `proposal` is infinite here (it holds `Int`s): quantifiers over the logged
-- proposals are decided over the list.
instance (proposalMsgsLog : proposalSet) (P : proposal → Prop) [DecidablePred P] :
    Decidable (∃ x, port_proposalMsgsLog proposalMsgsLog x = true ∧ P x) :=
  decidable_of_iff (∃ x ∈ pSet.toList proposalMsgsLog, P x) (by simp [port_proposalMsgsLog, pSet.toList_contains_iff])
instance (proposalMsgsLog : proposalSet) (P : proposal → Prop) [DecidablePred P] :
    Decidable (∀ x, port_proposalMsgsLog proposalMsgsLog x = true → P x) :=
  decidable_of_iff (∀ x ∈ pSet.toList proposalMsgsLog, P x) (by simp [port_proposalMsgsLog, pSet.toList_contains_iff])

-- `notifRank q i`: how many of the first `i` notifications are not `NONE`
-- (the port's `notifRankZero` and `notifRankStep`; `i` is clamped to
-- 0..length, where the port leaves it unconstrained).
def port_notifRank : notifSeq → Int → Int :=
  fun q i => ((q.take i.toNat).filter ZkLowLevelFinite.keepNotif).length

-- `hasTxnPayload`: some entry of the history has this zxid and value.
def port_hasTxnPayload : txnSeq → Zxid → Int → Bool :=
  fun his z v => his.any fun t => decide (z = txnZxid t ∧ v = txnValue t)

-- `setIndex`: a member's position among the members in server order, the
-- inverse of the counterpart's `setAt` (0 for a non-member, which the port
-- leaves unconstrained).
def port_setIndex : serverSet → server → Int :=
  fun s x => if x = 1 ∧ s.1 then 1 else 0

-- Theory symbols the counterpart provides as definitions of the same name
-- and type (not as theory symbols), passed through.
def port_makeTxn : Zxid → Int → port_serverSet → Int → port_txn := makeTxn
def port_txnZxid : port_txn → Zxid := txnZxid
def port_txnValue : port_txn → Int := txnValue
def port_txnAckSid : port_txn → port_serverSet := txnAckSid
def port_txnEpoch : port_txn → Int := txnEpoch
def port_makeMessage : MsgType → Zxid → Int → Int → Zxid → Zxid → port_txnSeq → port_message := makeMessage
def port_msgType : port_message → MsgType := msgType
def port_msgZxid : port_message → Zxid := msgZxid
def port_msgData : port_message → Int := msgData
def port_msgEpoch : port_message → Int := msgEpoch
def port_msgTruncZxid : port_message → Zxid := msgTruncZxid
def port_msgSnapZxid : port_message → Zxid := msgSnapZxid
def port_msgSnapshot : port_message → port_txnSeq := msgSnapshot
def port_makeVote : port_server → Bool → Zxid → Int → port_vote := makeVote
def port_voteLeader : port_vote → port_server := voteLeader
def port_voteLeaderValid : port_vote → Bool := voteLeaderValid
def port_voteZxid : port_vote → Zxid := voteZxid
def port_voteEpoch : port_vote → Int := voteEpoch
def port_makeVoteRecord : port_vote → Int → SrvState → Int → port_voteRecord := makeVoteRecord
def port_recordVote : port_voteRecord → port_vote := recordVote
def port_recordRound : port_voteRecord → Int := recordRound
def port_recordState : port_voteRecord → SrvState := recordState
def port_recordVersion : port_voteRecord → Int := recordVersion
def port_constantVoteRow : port_voteRecord → port_voteRow := constantVoteRow
def port_rowVote : port_voteRow → port_server → port_voteRecord := rowVote
def port_putVoteInRow : port_voteRow → port_server → port_voteRecord → port_voteRow := putVoteInRow
def port_readNullVote : port_voteRow → port_voteRecord := readNullVote
def port_makeNotification : NotifType → port_server → SrvState → Int → port_vote → port_notification := makeNotification
def port_notificationType : port_notification → NotifType := notificationType
def port_notificationSource : port_notification → port_server := notificationSource
def port_notificationState : port_notification → SrvState := notificationState
def port_notificationRound : port_notification → Int := notificationRound
def port_notificationVote : port_notification → port_vote := notificationVote
def port_makeConnection : port_server → Bool → SyncMode → Bool → port_connection := makeConnection
def port_connectionSid : port_connection → port_server := connectionSid
def port_connectionSidValid : port_connection → Bool := connectionSidValid
def port_connectionSyncMode : port_connection → SyncMode := connectionSyncMode
def port_connectionNewLeaderReceived : port_connection → Bool := connectionNewLeaderReceived
def port_makeProposal : port_server → Int → Zxid → Int → port_proposal := makeProposal
def port_proposalSource : port_proposal → port_server := proposalSource
def port_proposalEpoch : port_proposal → Int := proposalEpoch
def port_proposalZxid : port_proposal → Zxid := proposalZxid
def port_proposalData : port_proposal → Int := proposalData
def port_txnSingleton : port_txn → port_txnSeq := txnSingleton
def port_msgSingleton : port_message → port_msgSeq := msgSingleton
def port_notifSingleton : port_notification → port_notifSeq := notifSingleton
def port_zxidSingleton : Zxid → port_zxidSeq := zxidSingleton
def port_txnSlice : port_txnSeq → Int → Int → port_txnSeq := txnSlice
def port_txnSet : port_txnSeq → Int → port_txn → port_txnSeq := txnSet
def port_resetAckSids : port_txnSeq → port_server → port_txnSeq := resetAckSids
def port_addPrefixAck : port_txnSeq → Int → port_server → port_txnSeq := addPrefixAck
def port_ackInBatches : port_txnSeq → port_msgSeq := ackInBatches
def port_packetsFrom : port_txnSeq → Int → Int → Int → port_msgSeq := packetsFrom
def port_removeNone : port_notifSeq → port_notifSeq := removeNone
def port_zxidToIndex : port_txnSeq → Zxid → Int := zxidToIndex
def port_indexOfZxidHelper : port_txnSeq → Zxid → Int → Int → Int := indexOfZxidHelper
def port_lastAckIndexFromFollower : port_txnSeq → port_server → Int := lastAckIndexFromFollower
def port_txnsAndCommittedMatch : port_txnSeq → port_zxidSeq → Bool := txnsAndCommittedMatch
def port_nullServer : port_server := nullServer
def port_MAXEPOCH : Int := MAXEPOCH
def port_RequestValue : Int := RequestValue
def port_idGreater : port_server → port_server → Bool := idGreater
def port_nullGt : port_server → Bool := nullGt
def port_gtNull : port_server → Bool := gtNull
def port_nullNull : Bool := nullNull
def port_allServers : port_serverSet := allServers
def port_setAt : port_serverSet → Int → port_server := setAt
def port_outOfRangeTxn : port_txnSeq → Int → port_txn := outOfRangeTxn
def port_outOfRangeQueue : port_txnSeq → Int → Int → Int → port_msgSeq := outOfRangeQueue
def port_tailOfEmptyTxns : port_txnSeq := tailOfEmptyTxns
def port_epochIdx : port_epoch → Int := epochIdx
