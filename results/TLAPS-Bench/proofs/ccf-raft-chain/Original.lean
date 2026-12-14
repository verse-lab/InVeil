import VeilRefinement.AssumptionWitness
import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.FinSetOfTSet

/-! TLAPS-Bench CCF Raft, pinned to 596963bbaff1b46b88c4962bb442764888c5d291.
The benchmark fixes Guarantee = OrderedNoDup. Logs and destination queues are
1-based TLA+ sequences, and configurations are finite functions of log indices.
The selector arguments on receive actions retain the source disjunctions. -/

veil module CCF_v0

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

open TLA

type server
type serverSet
type entry
type entrySeq
type message
type messageSeq
type configurationMap
type acknowledgements

enum lstateT = {Follower, PreVoteCandidate, Candidate, Leader, LsNone}
enum prevoteT = {PreVoteDisabled, PreVoteCapable, PreVoteEnabled}
enum rvRespT = {RVHandle, RVDropNotInState, RVDropStale}
enum aeReqT = {AEReject, AEReturnToFollower, AEAlreadyDone, AENoConflict,
               AEConflictThenAlreadyDone, AEConflictThenNoConflict}
enum aeRespT = {AERHandle, AERDropNotInState, AERDropStale}

@[veil_decl] inductive MState
| Active
| RetirementOrdered
| RetirementSigned
| RetirementCompleted
| RetiredCommitted
deriving instance Veil.Enumeration for MState
deriving instance Inhabited for MState

@[veil_decl] inductive ContentType
| TypeEntry
| TypeSignature
| TypeReconfiguration
| TypeRetired
deriving instance Veil.Enumeration for ContentType
deriving instance Inhabited for ContentType

@[veil_decl] inductive MsgKind
| RequestVoteRequest
| RequestVoteResponse
| AppendEntriesRequest
| AppendEntriesResponse
| ProposeVoteRequest
deriving instance Veil.Enumeration for MsgKind
deriving instance Inhabited for MsgKind

instantiate servers : FinSet server serverSet
instantiate entries : TSeq entry entrySeq
instantiate queues : TSeq message messageSeq
instantiate configs : FinMap Int serverSet configurationMap

immutable function makeEntry : Int → ContentType → serverSet → serverSet → entry
immutable function entryTerm : entry → Int
immutable function entryKind : entry → ContentType
immutable function entryConfig : entry → serverSet
immutable function entryRetired : entry → serverSet

immutable function makeMsg : MsgKind → Int → Int → Int → Bool → Bool → Int → Int → entrySeq → Int → Bool → Int → server → server → message
immutable function mtype : message → MsgKind
immutable function mterm : message → Int
immutable function mlastCommittableTerm : message → Int
immutable function mlastCommittableIndex : message → Int
immutable function misPreVote : message → Bool
immutable function mvoteGranted : message → Bool
immutable function mprevLogIndex : message → Int
immutable function mprevLogTerm : message → Int
immutable function mentries : message → entrySeq
immutable function mcommitIndex : message → Int
immutable function msuccess : message → Bool
immutable function mlastLogIndex : message → Int
immutable function msource : message → server
immutable function mdest : message → server

immutable individual allServers : serverSet
immutable individual nilServer : server
immutable function setUnion : serverSet → serverSet → serverSet
immutable function setDifference : serverSet → serverSet → serverSet
immutable function setIndex : serverSet → server → Int
immutable function setAt : serverSet → Int → server

immutable individual zeroAcks : acknowledgements
immutable function ack : acknowledgements → server → Int
immutable function putAck : acknowledgements → server → Int → acknowledgements
immutable function matching : acknowledgements → Int → serverSet

immutable function maxCommittableIndex : entrySeq → Int
immutable function lastTermAtMost : entrySeq → Int → Int
immutable function maxConfigIndex : configurationMap → Int
immutable relation multipleConfigs : configurationMap → Bool
immutable function nextConfigIndex : configurationMap → Int
immutable function lastConfigToIndex : configurationMap → Int → Int
immutable function restrictConfigLower : configurationMap → Int → configurationMap
immutable function restrictConfigUpper : configurationMap → Int → configurationMap
immutable function configUnion : configurationMap → serverSet
immutable function highestConfigWithNode : configurationMap → server → Int
immutable function mergeReconfigs : configurationMap → Int → entrySeq → configurationMap
immutable function retirementIndexLog : entrySeq → server → Int
immutable function calcMembershipState : entrySeq → Int → server → MState
immutable function allRetired : entrySeq → serverSet
immutable function allRetiredCommittedTxns : entrySeq → serverSet
immutable relation isRetiredCommittedLog : entrySeq → Int → server → Bool
immutable function finishRetirements : serverSet → entrySeq → Int → serverSet
immutable relation hasConsensusWatermark : configurationMap → acknowledgements → server → Int → Bool
immutable function highestCommittableIndex : entrySeq → Int → Int → configurationMap → acknowledgements → server → Int
immutable function firstFrom : messageSeq → server → Int
immutable relation hasMessage : messageSeq → message → Bool
immutable function eraseFirst : messageSeq → message → messageSeq
immutable relation isPrefixSeq : entrySeq → entrySeq → Bool
immutable relation canBecomeCandidate : configurationMap → Int → server → Bool
immutable relation hasVotes : configurationMap → serverSet → Bool
immutable relation termsAgree : entrySeq → Int → entrySeq → Bool
immutable relation hasConflict : entrySeq → Int → entrySeq → Bool
immutable relation entriesAgree : entrySeq → Int → entrySeq → Bool

relation preVoteStatus : server → prevoteT → Bool
function messages : server → messageSeq
function configurations : server → configurationMap
relation hasJoined : server → Bool
function retirementCompleted : server → serverSet
function currentTerm : server → Int
function leadershipState : server → lstateT
function membershipState : server → MState
function votedFor : server → server
relation votedForNil : server → Bool
relation isNewFollower : server → Bool
function logs : server → entrySeq
function commitIndex : server → Int
function votesGranted : server → serverSet
function sentIndex : server → server → Int
function matchIndex : server → acknowledgements
individual committedLogViolated : Bool

private abbrev Constructor (server entrySeq message : Type) :=
  MsgKind → Int → Int → Int → Bool → Bool → Int → Int → entrySeq → Int → Bool → Int → server → server → message

local instance {server entrySeq message : Type} [Inhabited message] :
    Inhabited (Constructor server entrySeq message) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => default⟩

local instance {server entrySeq message : Type} [Nonempty message] :
    Nonempty (Constructor server entrySeq message) := by
  obtain ⟨m⟩ := (inferInstance : Nonempty message)
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => m⟩

#gen_state

prove_on_instantiation { serverSet := Finset server, entrySeq := List entry, messageSeq := List message, configurationMap := Finmap (fun _ : Int => Finset server) }

assumption [entry_reads] ∀ t k c r,
  entryTerm (makeEntry t k c r) = t ∧ entryKind (makeEntry t k c r) = k ∧
  entryConfig (makeEntry t k c r) = c ∧ entryRetired (makeEntry t k c r) = r
assumption [entry_eta] ∀ e, makeEntry (entryTerm e) (entryKind e) (entryConfig e) (entryRetired e) = e
assumption [message_reads] ∀ k t lt li pv vg pi pt es ci ok li' s d,
  let m := makeMsg k t lt li pv vg pi pt es ci ok li' s d
  mtype m = k ∧ mterm m = t ∧ mlastCommittableTerm m = lt ∧ mlastCommittableIndex m = li ∧
  misPreVote m = pv ∧ mvoteGranted m = vg ∧ mprevLogIndex m = pi ∧ mprevLogTerm m = pt ∧
  mentries m = es ∧ mcommitIndex m = ci ∧ msuccess m = ok ∧ mlastLogIndex m = li' ∧
  msource m = s ∧ mdest m = d
assumption [message_eta] ∀ m,
  makeMsg (mtype m) (mterm m) (mlastCommittableTerm m) (mlastCommittableIndex m)
    (misPreVote m) (mvoteGranted m) (mprevLogIndex m) (mprevLogTerm m)
    (mentries m) (mcommitIndex m) (msuccess m) (mlastLogIndex m) (msource m) (mdest m) = m

assumption [entry_seq_length_nonneg] ∀ (s : entrySeq), 0 ≤ TSeq.len s
assumption [entry_seq_empty_length] TSeq.len (TSeq.empty : entrySeq) = 0
assumption [entry_seq_ext] ∀ (s t : entrySeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [entry_seq_append_length] ∀ (s : entrySeq) (e : entry), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [entry_seq_append_before] ∀ (s : entrySeq) (e : entry) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [entry_seq_append_last] ∀ (s : entrySeq) (e : entry),
  TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [entry_seq_concat_length] ∀ (s t : entrySeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [entry_seq_concat_left] ∀ (s t : entrySeq) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [entry_seq_concat_right] ∀ (s t : entrySeq) (i : Int),
  TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [entry_seq_head] ∀ (s : entrySeq), 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [entry_seq_tail_length] ∀ (s : entrySeq), 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [entry_seq_tail_nth] ∀ (s : entrySeq) (i : Int),
  0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 → TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [entry_seq_subseq_length] ∀ (s : entrySeq) (m n : Int),
  0 ≤ n - m + 1 → TSeq.len (TSeq.subSeq s m n) = n - m + 1
assumption [entry_seq_subseq_empty] ∀ (s : entrySeq) (m n : Int),
  n - m + 1 < 0 → TSeq.len (TSeq.subSeq s m n) = 0
assumption [entry_seq_subseq_nth] ∀ (s : entrySeq) (m n i : Int),
  1 ≤ i → i ≤ n - m + 1 → TSeq.nth (TSeq.subSeq s m n) i = TSeq.nth s (m + i - 1)

assumption [message_seq_length_nonneg] ∀ (s : messageSeq), 0 ≤ TSeq.len s
assumption [message_seq_empty_length] TSeq.len (TSeq.empty : messageSeq) = 0
assumption [message_seq_ext] ∀ (s t : messageSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [message_seq_append_length] ∀ (s : messageSeq) (e : message), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [message_seq_append_before] ∀ (s : messageSeq) (e : message) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [message_seq_append_last] ∀ (s : messageSeq) (e : message),
  TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [message_seq_concat_length] ∀ (s t : messageSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [message_seq_concat_left] ∀ (s t : messageSeq) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [message_seq_concat_right] ∀ (s t : messageSeq) (i : Int),
  TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [message_seq_head] ∀ (s : messageSeq), 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [message_seq_tail_length] ∀ (s : messageSeq), 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [message_seq_tail_nth] ∀ (s : messageSeq) (i : Int),
  0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 → TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [message_seq_subseq_length] ∀ (s : messageSeq) (m n : Int),
  0 ≤ n - m + 1 → TSeq.len (TSeq.subSeq s m n) = n - m + 1
assumption [message_seq_subseq_empty] ∀ (s : messageSeq) (m n : Int),
  n - m + 1 < 0 → TSeq.len (TSeq.subSeq s m n) = 0
assumption [message_seq_subseq_nth] ∀ (s : messageSeq) (m n i : Int),
  1 ≤ i → i ≤ n - m + 1 → TSeq.nth (TSeq.subSeq s m n) i = TSeq.nth s (m + i - 1)

assumption [all_servers_total] ∀ s : server, FinSet.mem s allServers
assumption [set_ext] ∀ (a b : serverSet), (∀ s : server, FinSet.mem s a = FinSet.mem s b) → a = b
assumption [set_empty] ∀ s : server, ¬ FinSet.mem s (FinSet.empty : serverSet)
assumption [set_insert] ∀ (s n : server) (a : serverSet), FinSet.mem s (FinSet.insert n a) ↔ s = n ∨ FinSet.mem s a
assumption [set_remove] ∀ (s n : server) (a : serverSet), FinSet.mem s (FinSet.remove n a) ↔ s ≠ n ∧ FinSet.mem s a
assumption [set_inter] ∀ (s : server) (a b : serverSet), FinSet.mem s (FinSet.inter a b) ↔ FinSet.mem s a ∧ FinSet.mem s b
assumption [set_union] ∀ (s : server) a b, FinSet.mem s (setUnion a b) ↔ FinSet.mem s a ∨ FinSet.mem s b
assumption [set_difference] ∀ (s : server) a b, FinSet.mem s (setDifference a b) ↔ FinSet.mem s a ∧ ¬ FinSet.mem s b
assumption [set_card_nonneg] ∀ a : serverSet, 0 ≤ FinSet.card a
assumption [set_card_empty] FinSet.card (FinSet.empty : serverSet) = 0
assumption [set_card_insert] ∀ (s : server) (a : serverSet),
  FinSet.card (FinSet.insert s a) = FinSet.card a + if FinSet.mem s a then 0 else 1
assumption [set_card_remove] ∀ (s : server) (a : serverSet),
  FinSet.card (FinSet.remove s a) = FinSet.card a - if FinSet.mem s a then 1 else 0
assumption [set_index_range] ∀ a s, FinSet.mem s a → 0 ≤ setIndex a s ∧ setIndex a s < FinSet.card a
assumption [set_index_inverse] ∀ a s, FinSet.mem s a → setAt a (setIndex a s) = s
assumption [set_index_onto] ∀ a k, 0 ≤ k → k < FinSet.card a →
  FinSet.mem (setAt a k) a ∧ setIndex a (setAt a k) = k

assumption [ack_zero] ∀ s, ack zeroAcks s = 0
assumption [ack_put_self] ∀ m s i, ack (putAck m s i) s = i
assumption [ack_put_other] ∀ m s n i, n ≠ s → ack (putAck m s i) n = ack m n
assumption [ack_ext] ∀ a b, (∀ s, ack a s = ack b s) → a = b
assumption [matching_members] ∀ m i s, FinSet.mem s (matching m i) ↔ i ≤ ack m s

assumption [config_ext] ∀ (a b : configurationMap), (∀ k : Int, FinMap.has k a = FinMap.has k b) →
  (∀ k : Int, FinMap.has k a → FinMap.lookup a k = FinMap.lookup b k) → a = b
assumption [config_empty] ∀ k : Int, ¬ FinMap.has k (FinMap.empty : configurationMap)
assumption [config_put_has] ∀ (c : configurationMap) (k j : Int) (s : serverSet),
  FinMap.has k (FinMap.put c j s) ↔ k = j ∨ FinMap.has k c
assumption [config_put_same] ∀ (c : configurationMap) (k : Int) (s : serverSet), FinMap.lookup (FinMap.put c k s) k = s
assumption [config_put_other] ∀ (c : configurationMap) (k j : Int) (s : serverSet),
  k ≠ j → FinMap.lookup (FinMap.put c j s) k = FinMap.lookup c k
assumption [config_lower] ∀ c (k i : Int), FinMap.has k (restrictConfigLower c i) ↔ FinMap.has k c ∧ i ≤ k
assumption [config_upper] ∀ c (k i : Int), FinMap.has k (restrictConfigUpper c i) ↔ FinMap.has k c ∧ k ≤ i
assumption [config_lower_lookup] ∀ c (k i : Int), FinMap.has k (restrictConfigLower c i) →
  FinMap.lookup (restrictConfigLower c i) k = FinMap.lookup c k
assumption [config_upper_lookup] ∀ c (k i : Int), FinMap.has k (restrictConfigUpper c i) →
  FinMap.lookup (restrictConfigUpper c i) k = FinMap.lookup c k

theory ghost function maxI (a b : Int) : Int := if a ≥ b then a else b
theory ghost function minI (a b : Int) : Int := if a ≤ b then a else b
theory ghost function termAt (s : entrySeq) (i : Int) : Int := entryTerm (TSeq.nth s i)
theory ghost function maxCommittableIndexAt (s : entrySeq) (i : Int) : Int :=
  maxCommittableIndex (TSeq.subSeq s 1 (minI i (TSeq.len s)))
-- Unfold these pure helpers before SMT sees their module parameters.
attribute [local nextSimp, local smtSimp] maxI minI maxCommittableIndexAt termAt

theory ghost function maxCommittableTerm (s : entrySeq) : Int :=
  if maxCommittableIndex s = 0 then 0 else termAt s (maxCommittableIndex s)
theory ghost function lastCommittableIndex (s : entrySeq) (i : Int) : Int :=
  maxI i (maxCommittableIndex s)
theory ghost function lastCommittableTerm (s : entrySeq) (i : Int) : Int :=
  if lastCommittableIndex s i = 0 then 0 else termAt s (lastCommittableIndex s i)
theory ghost function findHighestPossibleMatch (s : entrySeq) (i t : Int) : Int :=
  lastTermAtMost (TSeq.subSeq s 1 (minI i (TSeq.len s))) t

assumption [max_signature_member] ∀ (s : entrySeq),
  maxCommittableIndex s = 0 ∨ (1 ≤ maxCommittableIndex s ∧ maxCommittableIndex s ≤ TSeq.len s ∧
    entryKind (TSeq.nth s (maxCommittableIndex s)) = .TypeSignature)
assumption [max_signature_greatest] ∀ (s : entrySeq) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → entryKind (TSeq.nth s i) = .TypeSignature → i ≤ maxCommittableIndex s
assumption [last_term_match_member] ∀ (s : entrySeq) t,
  lastTermAtMost s t = 0 ∨ (1 ≤ lastTermAtMost s t ∧ lastTermAtMost s t ≤ TSeq.len s ∧
    termAt s (lastTermAtMost s t) ≤ t)
assumption [last_term_match_greatest] ∀ (s : entrySeq) t (i : Int),
  1 ≤ i → i ≤ TSeq.len s → termAt s i ≤ t → i ≤ lastTermAtMost s t

assumption [max_config_member] ∀ c (i : Int), FinMap.has i c → FinMap.has (maxConfigIndex c) c
assumption [max_config_greatest] ∀ c (i : Int), FinMap.has i c → i ≤ maxConfigIndex c
assumption [multiple_configs] ∀ c, multipleConfigs c ↔
  ∃ i j : Int, FinMap.has i c ∧ FinMap.has j c ∧ i ≠ j
assumption [next_config] ∀ c, multipleConfigs c →
  FinMap.has (nextConfigIndex c) c ∧
    (∃ k : Int, FinMap.has k c ∧ k < nextConfigIndex c) ∧
    ∀ (i j : Int), FinMap.has i c → FinMap.has j c → i < j → nextConfigIndex c ≤ j
assumption [last_config_member] ∀ c (i : Int),
  (lastConfigToIndex c i = 0 ∧ ¬ ∃ j : Int, FinMap.has j c ∧ j ≤ i) ∨
  (FinMap.has (lastConfigToIndex c i) c ∧ lastConfigToIndex c i ≤ i)
assumption [last_config_greatest] ∀ c (i j : Int), FinMap.has j c → j ≤ i → j ≤ lastConfigToIndex c i
assumption [config_union_members] ∀ c s, FinSet.mem s (configUnion c) ↔
  ∃ i : Int, FinMap.has i c ∧ FinSet.mem s (FinMap.lookup c i)
assumption [highest_config_member] ∀ c s,
  highestConfigWithNode c s = 0 ∨
    (FinMap.has (highestConfigWithNode c s) c ∧ FinSet.mem s (FinMap.lookup c (highestConfigWithNode c s)))
assumption [highest_config_greatest] ∀ c s (i : Int),
  0 ≤ highestConfigWithNode c s ∧
    (FinMap.has i c → FinSet.mem s (FinMap.lookup c i) → i ≤ highestConfigWithNode c s)

theory ghost relation reconfigEntryAt (s : entrySeq) (prev i : Int) :=
  prev < i ∧ i ≤ prev + TSeq.len s ∧ entryKind (TSeq.nth s (i - prev)) = .TypeReconfiguration

assumption [merge_config_domain] ∀ c (prev i : Int) s,
  FinMap.has i (mergeReconfigs c prev s) ↔ FinMap.has i c ∨ reconfigEntryAt s prev i
assumption [merge_config_lookup] ∀ c (prev i : Int) s, FinMap.has i (mergeReconfigs c prev s) →
  FinMap.lookup (mergeReconfigs c prev s) i =
    if FinMap.has i c then FinMap.lookup c i else entryConfig (TSeq.nth s (i - prev))

theory ghost relation logConfiguration (l : entrySeq) (i : Int) :=
  1 ≤ i ∧ i ≤ TSeq.len l ∧ entryKind (TSeq.nth l i) = .TypeReconfiguration

theory ghost relation retirementPosition (l : entrySeq) (n : server) (k : Int) :=
  logConfiguration l k ∧ ¬ FinSet.mem n (entryConfig (TSeq.nth l k)) ∧
  (∃ i : Int, logConfiguration l i ∧ FinSet.mem n (entryConfig (TSeq.nth l i))) ∧
  ∀ i : Int, logConfiguration l i → FinSet.mem n (entryConfig (TSeq.nth l i)) → i < k

assumption [retirement_index_result] ∀ l n,
  (retirementIndexLog l n = 0 ∧ ¬ ∃ k : Int, retirementPosition l n k) ∨
  retirementPosition l n (retirementIndexLog l n)
assumption [retirement_index_least] ∀ l n k, retirementPosition l n k → retirementIndexLog l n ≤ k
assumption [all_retired_members] ∀ l n, FinSet.mem n (allRetired l) ↔ retirementIndexLog l n ≠ 0
assumption [retirement_txn_members] ∀ (l : entrySeq) n,
  FinSet.mem n (allRetiredCommittedTxns l) ↔ ∃ i : Int,
    1 ≤ i ∧ i ≤ TSeq.len l ∧ entryKind (TSeq.nth l i) = .TypeRetired ∧
      FinSet.mem n (entryRetired (TSeq.nth l i))
assumption [is_retired_committed] ∀ (l : entrySeq) (ci : Int) n,
  isRetiredCommittedLog l ci n ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ ci ∧
    entryKind (TSeq.nth l i) = .TypeRetired ∧ FinSet.mem n (entryRetired (TSeq.nth l i))

assumption [membership_from_log] ∀ l ci n,
  let ri := retirementIndexLog l n
  calcMembershipState l ci n =
    if ri = 0 then .Active
    else if ri ≤ ci then if isRetiredCommittedLog l ci n then .RetiredCommitted else .RetirementCompleted
    else if ri < maxCommittableIndex l then .RetirementSigned else .RetirementOrdered

assumption [finished_retirement_members] ∀ rc l ci n,
  FinSet.mem n (finishRetirements rc l ci) ↔
    FinSet.mem n rc ∧ calcMembershipState l ci n = .RetiredCommitted

theory ghost function nextRetirementCompleted (rc : serverSet) (c : configurationMap)
    (l : entrySeq) (ci : Int) : serverSet :=
  let k := lastConfigToIndex c ci
  let removed := if 0 < k then setDifference (configUnion (restrictConfigUpper c (k - 1))) (FinMap.lookup c k)
    else (FinSet.empty : serverSet)
  setDifference (setUnion rc removed) (finishRetirements rc l ci)

theory ghost relation majoritarian (v s : serverSet) :=
  2 * FinSet.card (FinSet.inter v s) > FinSet.card s

assumption [watermark] ∀ c m s (i : Int), hasConsensusWatermark c m s i ↔
  ∀ k : Int, FinMap.has k c → k ≤ i →
    majoritarian (FinSet.insert s (matching m i)) (FinMap.lookup c k)
assumption [candidate_config] ∀ c i s, canBecomeCandidate c i s ↔
  ∃ k : Int, FinMap.has k c ∧ k ≤ i ∧ FinSet.mem s (FinMap.lookup c k)
assumption [votes_by_configuration] ∀ c v, hasVotes c v ↔
  ∀ k : Int, FinMap.has k c → majoritarian v (FinMap.lookup c k)

theory ghost relation canCommit (l : entrySeq) (ci term : Int) (c : configurationMap)
    (m : acknowledgements) (s : server) (i : Int) :=
  1 ≤ i ∧ ci < i ∧ i ≤ TSeq.len l ∧ termAt l i = term ∧ entryKind (TSeq.nth l i) = .TypeSignature ∧
    hasConsensusWatermark c m s i

assumption [highest_commit_member] ∀ l ci term c m s,
  highestCommittableIndex l ci term c m s = 0 ∨
    canCommit l ci term c m s (highestCommittableIndex l ci term c m s)
assumption [highest_commit_greatest] ∀ l ci term c m s i, canCommit l ci term c m s i →
  i ≤ highestCommittableIndex l ci term c m s
assumption [highest_commit_nonneg] ∀ l ci term c m s, 0 ≤ highestCommittableIndex l ci term c m s

assumption [first_from_member] ∀ (q : messageSeq) s,
  firstFrom q s = 0 ∨ (1 ≤ firstFrom q s ∧ firstFrom q s ≤ TSeq.len q ∧ msource (TSeq.nth q (firstFrom q s)) = s)
assumption [first_from_least] ∀ (q : messageSeq) s (i : Int),
  1 ≤ i → i ≤ TSeq.len q → msource (TSeq.nth q i) = s → 1 ≤ firstFrom q s ∧ firstFrom q s ≤ i
assumption [message_membership] ∀ (q : messageSeq) m, hasMessage q m ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len q ∧ TSeq.nth q i = m
assumption [erase_missing] ∀ (q : messageSeq) m, ¬ hasMessage q m → eraseFirst q m = q
assumption [erase_first] ∀ (q : messageSeq) m (i : Int),
  1 ≤ i → i ≤ TSeq.len q → TSeq.nth q i = m →
  (∀ j : Int, 1 ≤ j → j < i → TSeq.nth q j ≠ m) →
  eraseFirst q m = TSeq.concat (TSeq.subSeq q 1 (i - 1)) (TSeq.subSeq q (i + 1) (TSeq.len q))

theory ghost function withMsg (q : messageSeq) (m : message) : messageSeq :=
  if hasMessage q m then q else TSeq.append q m

assumption [log_prefix] ∀ (a b : entrySeq), isPrefixSeq a b ↔ TSeq.len a ≤ TSeq.len b ∧
  ∀ (k : Int), 1 ≤ k → k ≤ TSeq.len a → TSeq.nth a k = TSeq.nth b k
assumption [agree_term] ∀ (l : entrySeq) (i : Int) (es : entrySeq),
  termsAgree l i es ↔ ∀ (k : Int), 1 ≤ k → k ≤ TSeq.len es → termAt l (i + k - 1) = termAt es k
assumption [conflict_term] ∀ (l : entrySeq) (i : Int) (es : entrySeq), hasConflict l i es ↔
  ∃ k : Int, 1 ≤ k ∧ k ≤ TSeq.len es ∧ 1 ≤ i + k - 1 ∧ i + k - 1 ≤ TSeq.len l ∧
    termAt l (i + k - 1) ≠ termAt es k
assumption [agree_entry] ∀ (l : entrySeq) (p : Int) (es : entrySeq),
  entriesAgree l p es ↔ ∀ (k : Int), 1 ≤ k → k ≤ TSeq.len l - p →
    TSeq.nth l (p + k) = TSeq.nth es k

theory ghost function appendReply (t : Int) (ok : Bool) (i : Int) (s d : server) : message :=
  makeMsg .AppendEntriesResponse t 0 0 false false 0 0 (TSeq.empty : entrySeq) 0 ok i s d
theory ghost function proposeVote (t : Int) (s d : server) : message :=
  makeMsg .ProposeVoteRequest t 0 0 false false 0 0 (TSeq.empty : entrySeq) 0 false 0 s d
theory ghost function voteReply (t : Int) (p g : Bool) (s d : server) : message :=
  makeMsg .RequestVoteResponse t 0 0 p g 0 0 (TSeq.empty : entrySeq) 0 false 0 s d
theory ghost function voteRequest (t lt li : Int) (p : Bool) (s d : server) : message :=
  makeMsg .RequestVoteRequest t lt li p false 0 0 (TSeq.empty : entrySeq) 0 false 0 s d
theory ghost function appendRequest (t p pt : Int) (es : entrySeq) (ci : Int) (s d : server) : message :=
  makeMsg .AppendEntriesRequest t 0 0 false false p pt es ci false 0 s d

theory ghost relation plausibleSuccessor (c : configurationMap) (m : acknowledgements) (i j : server) :=
  FinSet.mem j (configUnion c) ∧ j ≠ i ∧
  ∀ k, FinSet.mem k (configUnion c) → k ≠ i →
    (ack m k < ack m j ∨ (ack m k = ack m j ∧
      highestConfigWithNode c k ≤ highestConfigWithNode c j))

after_init {
  let sn ← pick server
  let none := (FinSet.empty : serverSet)
  let snSet := FinSet.insert sn none
  let emptyLog := (TSeq.empty : entrySeq)
  let startLog := TSeq.append (TSeq.append emptyLog (makeEntry 2 .TypeReconfiguration snSet none))
    (makeEntry 2 .TypeSignature none none)
  votedFor S := nilServer
  votedForNil S := true
  isNewFollower S := true
  currentTerm S := if S = sn then (2 : Int) else (0 : Int)
  logs S := if S = sn then startLog else emptyLog
  leadershipState S := if S = sn then Leader else LsNone
  membershipState S := .Active
  commitIndex S := if S = sn then (2 : Int) else (0 : Int)
  hasJoined S := S = sn
  sentIndex S T := if S = sn then (2 : Int) else (0 : Int)
  let emptyConfig := (FinMap.empty : configurationMap)
  configurations S := if S = sn then FinMap.put emptyConfig 1 snSet else emptyConfig
  retirementCompleted S := none
  messages S := (TSeq.empty : messageSeq)
  votesGranted S := none
  matchIndex S := zeroAcks
  preVoteStatus S K := K = PreVoteDisabled
  committedLogViolated := false
}

-- Check the upstream step condition after all updates to this server.
procedure recordCommittedLogViolation (i : server) (oldCommitted : entrySeq) {
  let newCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  if ¬ isPrefixSeq oldCommitted newCommitted then
    committedLogViolated := true
}

procedure send (m : message) {
  let d := mdest m
  messages d := withMsg (messages d) m
}

procedure discard (m : message) {
  let d := mdest m
  messages d := eraseFirst (messages d) m
}

procedure reply (resp req : message) {
  send resp
  discard req
}

procedure becomeCandidate (i : server) {
  assume membershipState i ≠ .RetiredCommitted
  assume leadershipState i = Follower ∨ leadershipState i = PreVoteCandidate ∨ leadershipState i = Candidate
  assume canBecomeCandidate (configurations i) (maxCommittableIndex (logs i)) i ∨ FinSet.mem i (retirementCompleted i)
  leadershipState i := Candidate
  currentTerm i := currentTerm i + 1
  votedFor i := i
  votedForNil i := false
  votesGranted i := FinSet.insert i (FinSet.empty : serverSet)
}

procedure appendEntriesAlreadyDone (i j : server) (index : Int) (m : message) {
  let es := mentries m
  assume TSeq.len es = 0 ∨
    (index + TSeq.len es - 1 ≤ TSeq.len (logs i) ∧ termsAgree (logs i) index es)
  let requestEndIndex := mprevLogIndex m + TSeq.len es
  let newCommitIndex := maxI (maxCommittableIndexAt (logs i) (minI (mcommitIndex m) requestEndIndex)) (commitIndex i)
  let oldCfgs := configurations i
  let newConfigurationIndex := lastConfigToIndex oldCfgs newCommitIndex
  commitIndex i := newCommitIndex
  configurations i := restrictConfigLower oldCfgs newConfigurationIndex
  retirementCompleted i := nextRetirementCompleted (retirementCompleted i) oldCfgs (logs i) newCommitIndex
  membershipState i := calcMembershipState (logs i) newCommitIndex i
  reply (appendReply (currentTerm i) true requestEndIndex i j) m
}

procedure conflictAppendEntriesRequest (i : server) (index : Int) (m : message) {
  let es := mentries m
  assume 0 < TSeq.len es
  assume hasConflict (logs i) index es
  assume isNewFollower i
  let newLog := TSeq.subSeq (logs i) 1 (mprevLogIndex m)
  logs i := newLog
  configurations i := restrictConfigUpper (configurations i) (TSeq.len newLog)
  membershipState i := calcMembershipState newLog (commitIndex i) i
  isNewFollower i := false
}

procedure noConflictAppendEntriesRequest (i j : server) (m : message) {
  let es := mentries m
  let p := mprevLogIndex m
  let len := TSeq.len (logs i)
  assume 0 < TSeq.len es
  assume p ≤ len
  assume len < p + TSeq.len es
  assume entriesAgree (logs i) p es
  let newLog := TSeq.concat (TSeq.subSeq (logs i) 1 p) es
  let newCommitIndex := maxI (maxCommittableIndexAt newLog (minI (mcommitIndex m) (p + TSeq.len es))) (commitIndex i)
  let oldCfgs := configurations i
  let newConfigs := mergeReconfigs oldCfgs p es
  let newConfIndex := lastConfigToIndex newConfigs newCommitIndex
  logs i := newLog
  commitIndex i := newCommitIndex
  configurations i := restrictConfigLower newConfigs newConfIndex
  retirementCompleted i := nextRetirementCompleted (retirementCompleted i) oldCfgs newLog newCommitIndex
  if leadershipState i = LsNone ∧ FinSet.mem i (configUnion newConfigs) then
    leadershipState i := Follower
    -- SANY parses the membershipState' conjunct into the ELSE arm.
    membershipState S := *
  else
    membershipState i := calcMembershipState newLog newCommitIndex i
  reply (appendReply (currentTerm i) true (TSeq.len newLog) i j) m
}

theory ghost relation matchesPrevious (l : entrySeq) (m : message) :=
  mprevLogIndex m = 0 ∨
  (0 < mprevLogIndex m ∧ mprevLogIndex m ≤ TSeq.len l ∧ mprevLogTerm m = termAt l (mprevLogIndex m))

procedure acceptGuards (i : server) (m : message) {
  assume mterm m = currentTerm i
  assume leadershipState i = Follower ∨ leadershipState i = LsNone
  assume matchesPrevious (logs i) m
  assume commitIndex i ≤ mprevLogIndex m
}

action Timeout (i : server) {
  if ¬ preVoteStatus i PreVoteEnabled then
    becomeCandidate i
  else
    require membershipState i ≠ .RetiredCommitted
    require leadershipState i = Follower ∨ leadershipState i = PreVoteCandidate ∨ leadershipState i = Candidate
    require canBecomeCandidate (configurations i) (maxCommittableIndex (logs i)) i ∨ FinSet.mem i (retirementCompleted i)
    leadershipState i := PreVoteCandidate
    votesGranted i := FinSet.insert i (FinSet.empty : serverSet)
}

action BecomeCandidateFromPreVoteCandidate (i : server) {
  require preVoteStatus i PreVoteEnabled
  require leadershipState i = PreVoteCandidate
  require hasVotes (configurations i) (votesGranted i)
  becomeCandidate i
}

action BecomeLeader (i : server) {
  require leadershipState i = Candidate
  require hasVotes (configurations i) (votesGranted i)
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  let newLog := TSeq.subSeq (logs i) 1 (maxCommittableIndex (logs i))
  leadershipState i := Leader
  logs i := newLog
  sentIndex i J := TSeq.len newLog
  matchIndex i := zeroAcks
  configurations i := restrictConfigUpper (configurations i) (TSeq.len newLog)
  if membershipState i = .RetirementOrdered then
    membershipState i := .Active
  recordCommittedLogViolation i oldCommitted
}

action ClientRequest (i : server) {
  require leadershipState i = Leader
  require membershipState i ≠ .RetiredCommitted
  let e := (FinSet.empty : serverSet)
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  logs i := TSeq.append (logs i) (makeEntry (currentTerm i) .TypeEntry e e)
  recordCommittedLogViolation i oldCommitted
}

action SignCommittableMessages (i : server) {
  require leadershipState i = Leader
  require membershipState i ≠ .RetiredCommitted
  require 0 < TSeq.len (logs i)
  let e := (FinSet.empty : serverSet)
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  logs i := TSeq.append (logs i) (makeEntry (currentTerm i) .TypeSignature e e)
  if membershipState i = .RetirementOrdered then
    membershipState i := .RetirementSigned
  recordCommittedLogViolation i oldCommitted
}

action ChangeConfiguration (i : server) (newConfiguration : serverSet) {
  let empty := (FinSet.empty : serverSet)
  require newConfiguration ≠ empty
  require leadershipState i = Leader
  let c := configurations i
  let maxConf := FinMap.lookup c (maxConfigIndex c)
  require newConfiguration ≠ maxConf
  let addedNodes := setDifference newConfiguration maxConf
  require ∀ n, FinSet.mem n addedNodes → ¬ hasJoined n
  let oldLen := TSeq.len (logs i)
  let newLog := TSeq.append (logs i) (makeEntry (currentTerm i) .TypeReconfiguration newConfiguration empty)
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  hasJoined N := hasJoined N ∨ FinSet.mem N addedNodes
  sentIndex i K := if FinSet.mem K addedNodes then oldLen else sentIndex i K
  logs i := newLog
  -- The left argument of @@ wins on keys already present.
  if ¬ FinMap.has (TSeq.len newLog) c then
    configurations i := FinMap.put c (TSeq.len newLog) newConfiguration
  if membershipState i = .Active ∧ ¬ FinSet.mem i newConfiguration then
    membershipState i := .RetirementOrdered
  recordCommittedLogViolation i oldCommitted
}

action AppendRetiredCommitted (i : server) {
  require leadershipState i = Leader
  require membershipState i ≠ .RetiredCommitted
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  let retire := setDifference (allRetired oldCommitted) (allRetiredCommittedTxns (logs i))
  require retire ≠ (FinSet.empty : serverSet)
  logs i := TSeq.append (logs i) (makeEntry (currentTerm i) .TypeRetired (FinSet.empty : serverSet) retire)
  recordCommittedLogViolation i oldCommitted
}

action AdvanceCommitIndex (i : server) (j : server) {
  require leadershipState i = Leader
  let oldCfgs := configurations i
  let oldMs := membershipState i
  let hci := highestCommittableIndex (logs i) (commitIndex i) (currentTerm i) oldCfgs (matchIndex i) i
  require commitIndex i < hci
  let newMs := calcMembershipState (logs i) hci i
  let oldCommitted := TSeq.subSeq (logs i) 1 (commitIndex i)
  commitIndex i := hci
  membershipState i := newMs
  if newMs = .RetiredCommitted then
    leadershipState i := Follower
  if multipleConfigs oldCfgs ∧ nextConfigIndex oldCfgs ≤ hci then
    configurations i := restrictConfigLower oldCfgs (lastConfigToIndex oldCfgs hci)
  if oldMs = .RetirementCompleted ∧ newMs = .RetiredCommitted then
    require plausibleSuccessor oldCfgs (matchIndex i) i j
    send (proposeVote (currentTerm i) i j)
  retirementCompleted i := nextRetirementCompleted (retirementCompleted i) oldCfgs (logs i) hci
  recordCommittedLogViolation i oldCommitted
}

action CheckQuorum (i : server) {
  require leadershipState i = Leader
  require ∃ n, FinSet.mem n (configUnion (configurations i)) ∧ n ≠ i
  leadershipState i := Follower
  isNewFollower i := true
}

action SigTermProposeVote (i : server) (j : server) {
  require leadershipState i = Leader
  require plausibleSuccessor (configurations i) (matchIndex i) i j
  send (proposeVote (currentTerm i) i j)
}

action RequestVote (i : server) (j : server) {
  require i ≠ j
  require leadershipState i = PreVoteCandidate ∨ leadershipState i = Candidate
  require FinSet.mem j (configUnion (configurations i))
  let lci := lastCommittableIndex (logs i) (commitIndex i)
  let lct := lastCommittableTerm (logs i) (commitIndex i)
  let pv := if leadershipState i = PreVoteCandidate then true else false
  send (voteRequest (currentTerm i) lct lci pv i j)
}

action AppendEntries (i : server) (j : server) {
  require leadershipState i = Leader
  require i ≠ j
  require FinSet.mem j (configUnion (configurations i)) ∨ FinSet.mem j (retirementCompleted i)
  let prev := sentIndex i j
  let len := TSeq.len (logs i)
  let pt := if 1 ≤ prev ∧ prev ≤ len then termAt (logs i) prev else (0 : Int)
  let index := prev + 1
  let es := TSeq.subSeq (logs i) index (minI len index)
  require membershipState i ≠ .RetiredCommitted ∨ 0 < TSeq.len es
  send (appendRequest (currentTerm i) prev pt es (commitIndex i) i j)
  sentIndex i j := prev + TSeq.len es
}

action RcvDropIgnoredMessage (i : server) (j : server) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  let k := mdest m
  let s := msource m
  require mtype m ≠ .RequestVoteRequest
  require (leadershipState k = LsNone ∧ mtype m ≠ .AppendEntriesRequest) ∨
          (mtype m = .ProposeVoteRequest ∧ mterm m ≠ currentTerm k) ∨
          (leadershipState k ≠ LsNone ∧ ¬ FinSet.mem s (configUnion (configurations k))) ∨
          (membershipState k = .RetiredCommitted ∧ mtype m ≠ .AppendEntriesRequest) ∨
          (mtype m = .AppendEntriesRequest ∧ mprevLogIndex m < commitIndex k)
  discard m
}

action RcvUpdateTerm (i : server) (j : server) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  let k := mdest m
  require mtype m ≠ .ProposeVoteRequest
  require currentTerm k < mterm m
  currentTerm k := mterm m
  if leadershipState k = Leader ∨ leadershipState k = Candidate ∨
     leadershipState k = PreVoteCandidate ∨ leadershipState k = LsNone then
    leadershipState k := Follower
  isNewFollower k := true
  votedFor k := nilServer
  votedForNil k := true
}

action RcvRequestVoteRequest (i : server) (j : server) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  require mtype m = .RequestVoteRequest
  let k := mdest m
  let s := msource m
  let lt := maxCommittableTerm (logs k)
  let logOk := lt < mlastCommittableTerm m ∨ (lt = mlastCommittableTerm m ∧ maxCommittableIndex (logs k) ≤ mlastCommittableIndex m)
  let voteFree := votedForNil k ∨ votedFor k = s
  let grantDisabled := mterm m = currentTerm k ∧ logOk ∧ voteFree
  let grantCapable := logOk ∧ (if ¬ misPreVote m then mterm m = currentTerm k ∧ voteFree else currentTerm k ≤ mterm m)
  let grant := if preVoteStatus k PreVoteDisabled then grantDisabled else grantCapable
  require mterm m ≤ currentTerm k
  if grant then
    if ¬ (preVoteStatus k PreVoteCapable ∧ misPreVote m) then
      votedFor k := s
      votedForNil k := false
    reply (voteReply (currentTerm k) (misPreVote m) true k s) m
  else
    reply (voteReply (currentTerm k) (misPreVote m) false k s) m
}

procedure handleRequestVoteResponse (m : message) {
  let k := mdest m
  let s := msource m
  assume mterm m = currentTerm k
  assume (misPreVote m ∧ leadershipState k = PreVoteCandidate) ∨ (¬ misPreVote m ∧ leadershipState k = Candidate)
  if mvoteGranted m then
    votesGranted k := FinSet.insert s (votesGranted k)
  discard m
}

procedure dropResponseWhenNotInState (m : message) {
  let k := mdest m
  assume (mtype m = .AppendEntriesResponse ∧ leadershipState k ≠ Leader) ∨
    (mtype m = .RequestVoteResponse ∧
      ((misPreVote m ∧ leadershipState k ≠ PreVoteCandidate) ∨ (¬ misPreVote m ∧ leadershipState k ≠ Candidate)))
  discard m
}

procedure dropStaleResponse (m : message) {
  assume mterm m < currentTerm (mdest m)
  discard m
}

procedure rejectAppendEntriesRequest (m : message) {
  let k := mdest m
  let s := msource m
  let len := TSeq.len (logs k)
  if mterm m < currentTerm k then
    reply (appendReply (currentTerm k) false len k s) m
  else
    assume leadershipState k = Follower
    assume ¬ matchesPrevious (logs k) m
    -- This reads the last term in the receiver's log, as in the source.
    let prevTerm := if mprevLogIndex m = 0 ∨ len < mprevLogIndex m then (0 : Int) else termAt (logs k) len
    assume mprevLogTerm m ≠ prevTerm
    if prevTerm = 0 then
      reply (appendReply (currentTerm k) false len k s) m
    else
      let lli := findHighestPossibleMatch (logs k) (mprevLogIndex m) (mprevLogTerm m)
      let t := if lli = 0 then (2 : Int) else termAt (logs k) lli
      reply (appendReply t false lli k s) m
}

procedure returnToFollowerState (m : message) {
  let k := mdest m
  assume mterm m = currentTerm k
  assume leadershipState k = PreVoteCandidate ∨ leadershipState k = Candidate
  leadershipState k := Follower
  isNewFollower k := true
}

procedure handleAppendEntriesResponse (m : message) {
  let k := mdest m
  let s := msource m
  let mm := matchIndex k
  if msuccess m then
    assume mterm m = currentTerm k
    assume leadershipState k = Leader
    matchIndex k := putAck mm s (maxI (ack mm s) (mlastLogIndex m))
  else
    let tm := findHighestPossibleMatch (logs k) (mlastLogIndex m) (mterm m)
    sentIndex k s := maxI (minI tm (sentIndex k s)) (ack mm s)
  discard m
}

action RcvRequestVoteResponse (i : server) (j : server) (d : rvRespT) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  require mtype m = .RequestVoteResponse
  if d = RVHandle then handleRequestVoteResponse m
  else if d = RVDropNotInState then dropResponseWhenNotInState m
  else dropStaleResponse m
}

action RcvAppendEntriesRequest (i : server) (j : server) (d : aeReqT) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  require mtype m = .AppendEntriesRequest
  let k := mdest m
  let s := msource m
  require mterm m ≤ currentTerm k
  let oldCommitted := TSeq.subSeq (logs k) 1 (commitIndex k)
  if d = AEReject then
    rejectAppendEntriesRequest m
  else if d = AEReturnToFollower then
    returnToFollowerState m
  else
    acceptGuards k m
    let index := mprevLogIndex m + 1
    if d = AEAlreadyDone then
      appendEntriesAlreadyDone k s index m
    else if d = AENoConflict then
      noConflictAppendEntriesRequest k s m
    else if d = AEConflictThenAlreadyDone then
      conflictAppendEntriesRequest k index m
      appendEntriesAlreadyDone k s index m
    else
      conflictAppendEntriesRequest k index m
      noConflictAppendEntriesRequest k s m
  recordCommittedLogViolation k oldCommitted
}

action RcvAppendEntriesResponse (i : server) (j : server) (d : aeRespT) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  require mtype m = .AppendEntriesResponse
  if d = AERHandle then handleAppendEntriesResponse m
  else if d = AERDropNotInState then dropResponseWhenNotInState m
  else
    require msuccess m
    dropStaleResponse m
}

action RcvProposeVoteRequest (i : server) (j : server) {
  let q := messages i
  let pos := firstFrom q j
  require pos ≠ 0
  let m := TSeq.nth q pos
  require mtype m = .ProposeVoteRequest
  require mterm m = currentTerm i
  becomeCandidate (mdest m)
  discard m
}

ghost function committed (i : server) : entrySeq := TSeq.subSeq (logs i) 1 (commitIndex i)

safety [LogInv]
  ∀ (i j : server), isPrefixSeq (committed i) (committed j) ∨ isPrefixSeq (committed j) (committed i)

safety [CommittedLogAppendOnlyProp] ¬ committedLogViolated

#gen_spec
#register_module

end CCF_v0
