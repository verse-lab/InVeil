import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

-- The source's Min and Max use ordinary integer order.
def minI (a b : Int) : Int := if a ≤ b then a else b
def maxI (a b : Int) : Int := if a ≥ b then a else b

/-! Translation of HashicorpRaftRuntime.tla, TLAPS-Bench
3c2c23c1e53b08f3c33192853d173d58caf2f5e5. All six safety targets are retained.

The specification shares its transition definitions between SMT and finite checking.

Sequences and finite server sets are extensional sorts. Lengths, indices,
terms, set cardinalities and message multiplicities use integer arithmetic.
Histories use finite sets, and the network stores only messages with positive multiplicity. See PORTING_NOTES.md for the interpretation and checks. -/

/-! The enums the chain's versions share (step 0). -/
namespace HashicorpRaftShared

@[veil_decl] inductive role
| Follower
| Candidate
| Leader
deriving instance Veil.Enumeration for role
deriving instance Inhabited for role

@[veil_decl] inductive EntryKind
| ValueEntry
| ConfigEntry
deriving instance Veil.Enumeration for EntryKind
deriving instance Inhabited for EntryKind

@[veil_decl] inductive MsgKind
| RequestVoteRequest
| RequestVoteResponse
| AppendEntriesRequest
| AppendEntriesResponse
deriving instance Veil.Enumeration for MsgKind
deriving instance Inhabited for MsgKind

@[veil_decl] inductive SubKind
| Replicate
| Heartbeat
| NoSub
deriving instance Veil.Enumeration for SubKind
deriving instance Inhabited for SubKind

end HashicorpRaftShared

veil module HashicorpRaft_v0

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

type server
type value
type serverSet

enum role = {Follower, Candidate, Leader}

@[veil_decl] inductive EntryKind
| ValueEntry
| ConfigEntry
deriving instance Veil.Enumeration for EntryKind
deriving instance Inhabited for EntryKind

@[veil_decl] inductive MsgKind
| RequestVoteRequest
| RequestVoteResponse
| AppendEntriesRequest
| AppendEntriesResponse
deriving instance Veil.Enumeration for MsgKind
deriving instance Inhabited for MsgKind

/-- `msubtype` is present only on `AppendEntries` records upstream; `NoSub`
marks its absence. -/
@[veil_decl] inductive SubKind
| Replicate
| Heartbeat
| NoSub
deriving instance Veil.Enumeration for SubKind
deriving instance Inhabited for SubKind

type logEntry
-- TLA+ sequences of log entries: `TLA.TSeq` (`lq`) below.
type logSeq
type message
type electionRec
type commitRec

immutable function makeEntry : Int → EntryKind → serverSet → value → logEntry
immutable function entryTerm : logEntry → Int
immutable function entryKind : logEntry → EntryKind
immutable function entryConfig : logEntry → serverSet
immutable function entryValue : logEntry → value
immutable function makeMessage : MsgKind → SubKind → Int → Int → Int → Bool → Int → Int → logSeq → Int → Bool → Int → server → server → message
immutable function mtype : message → MsgKind
immutable function msubtype : message → SubKind
immutable function mterm : message → Int
immutable function mlastLogTerm : message → Int
immutable function mlastLogIndex : message → Int
immutable function mvoteGranted : message → Bool
immutable function mprevLogIndex : message → Int
immutable function mprevLogTerm : message → Int
immutable function mentries : message → logSeq
immutable function mcommitIndex : message → Int
immutable function msuccess : message → Bool
immutable function mmatchIndex : message → Int
immutable function msource : message → server
immutable function mdest : message → server
immutable function makeElection : server → Int → logSeq → electionRec
immutable function eserver : electionRec → server
immutable function eterm : electionRec → Int
immutable function eentries : electionRec → logSeq
immutable function makeCommit : server → Int → logSeq → commitRec
immutable function cserver : commitRec → server
immutable function cterm : commitRec → Int
immutable function centries : commitRec → logSeq

/-! Extensional finite server sets, `TLA.FinSet` (`VeilRefinement/TLA/FinSet.lean`):
the operations membership, `{}`, insertion, removal, intersection and
`Cardinality`; their laws are the `set_*` assumptions below. Hand proofs see
`serverSet` as `Finset server` (`prove_on_instantiation` below); SMT sees the
sort, the operations and the assumptions. The index/at
bijection makes `FinSet.card` exact cardinality, including arbitrary sets,
without a list enumeration law. AllServers is finite and nonempty;
insertion/removal/intersection are ordinary set algebra, not an abstract quorum
family. -/
instantiate ss : TLA.FinSet server serverSet
immutable function setIndex : serverSet → server → Int
immutable function setAt : serverSet → Int → server
/-! Logs are TLA+ sequences, `TLA.TSeq` (`VeilRefinement/TLA/Sequences.lean`):
1-based, `SubSeq` of length max(0, hi-lo+1), reads outside a log's domain
unspecified. Hand proofs see `logSeq` as `List logEntry` (`prove_on_instantiation`
below); SMT sees the sort and the sequence assumptions below. -/
instantiate lq : TLA.TSeq logEntry logSeq
open TLA
-- Choose the first mismatch, or one past the incoming entries when all match.
immutable function firstNew : logSeq → logSeq → Int → Int
immutable function latestConfigIdxIn : logSeq → Int → Int
immutable individual allServers : serverSet
immutable relation isValue : value → Bool
immutable individual NilValue : value
immutable individual nilServer : server

type messageBag
type commitSet
type electionSet
instantiate storedMessages : TLA.BagMembership message messageBag
instantiate committed : TLA.FinSet commitRec commitSet
instantiate elected : TLA.FinSet electionRec electionSet

immutable individual emptyBag : messageBag
immutable function insertMessage : message → messageBag → messageBag
immutable function removeMessage : message → messageBag → messageBag
immutable function multiplicity : messageBag → message → Int
immutable function sendVoteRequests : messageBag → serverSet → server → Int → Int → Int → messageBag
function currentTerm : server → Int
function votedFor : server → server
relation votedForDef : server → Bool
function logs : server → logSeq
function pcRole : server → role
function commitIndex : server → Int
function nextIndex : server → server → Int
function matchIndex : server → server → Int
function votesGranted : server → serverSet
individual networkMessages : messageBag
function leaseContact : server → serverSet
relation diskBlocked : server → Bool
function committedConfig : server → serverSet
function committedConfigIndex : server → Int
function latestConfigIndex : server → Int
function latestConfig : server → serverSet
function persistedTerm : server → Int
function persistedVoteTerm : server → Int
function persistedVotedFor : server → server
relation persistedVotedForDef : server → Bool
relation pendingVoteDef : server → Bool
function pendingVoteCand : server → server
function pendingVoteTerm : server → Int
individual elections : electionSet
individual commits : commitSet

-- Explicit instances for Veil's generated Theory record. Lean's default
-- typeclass search does not synthesize these for the 14-argument field.
private abbrev MessageConstructor (server logSeq message : Type) :=
  MsgKind → SubKind → Int → Int → Int → Bool → Int → Int → logSeq →
    Int → Bool → Int → server → server → message

local instance {server logSeq message : Type} [Inhabited message] :
    Inhabited (MessageConstructor server logSeq message) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => default⟩

local instance {server logSeq message : Type} [Nonempty message] :
    Nonempty (MessageConstructor server logSeq message) := by
  obtain ⟨m⟩ := (inferInstance : Nonempty message)
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => m⟩

#gen_state

prove_on_instantiation { logSeq := List logEntry, serverSet := Finset server }

ghost function messages (m : message) : Int := multiplicity networkMessages m
ghost relation commitHistory (c : commitRec) := FinSet.mem c commits
ghost relation electionHistory (e : electionRec) := FinSet.mem e elections

attribute [local nextSimp, local smtSimp] messages commitHistory electionHistory

assumption [messages_empty] ∀ m : message, multiplicity (emptyBag : messageBag) m = 0
assumption [messages_nonnegative] ∀ (b : messageBag) (m : message),
  0 ≤ multiplicity b m
assumption [messages_contains] ∀ (b : messageBag) (m : message),
  TLA.BagMembership.contains m b ↔ 0 < multiplicity b m
assumption [messages_insert] ∀ (b : messageBag) (m q : message),
  multiplicity (insertMessage m b) q = multiplicity b q + if q = m then 1 else 0
assumption [messages_remove] ∀ (b : messageBag) (m q : message), 0 < multiplicity b m →
  multiplicity (removeMessage m b) q = multiplicity b q - if q = m then 1 else 0
assumption [messages_request_votes] ∀ (b : messageBag) (targets : serverSet) (src : server)
    (t lt li : Int) (m : message),
  multiplicity (sendVoteRequests b targets src t lt li) m =
    multiplicity b m +
      (if mdest m ≠ src ∧ FinSet.mem (mdest m) targets ∧
          m = makeMessage .RequestVoteRequest .NoSub t lt li false 0 0 TSeq.empty 0 false 0 src (mdest m)
       then 1 else 0)
assumption [commits_empty] ∀ c : commitRec, ¬ FinSet.mem c (FinSet.empty : commitSet)
assumption [commits_insert] ∀ (h : commitSet) (c d : commitRec),
  FinSet.mem d (FinSet.insert c h) ↔ d = c ∨ FinSet.mem d h
assumption [elections_empty] ∀ e : electionRec, ¬ FinSet.mem e (FinSet.empty : electionSet)
assumption [elections_insert] ∀ (h : electionSet) (e f : electionRec),
  FinSet.mem f (FinSet.insert e h) ↔ f = e ∨ FinSet.mem f h

assumption [logEntry_reads] ∀ a0 a1 a2 a3,
  entryTerm (makeEntry a0 a1 a2 a3) = a0 ∧
  entryKind (makeEntry a0 a1 a2 a3) = a1 ∧
  entryConfig (makeEntry a0 a1 a2 a3) = a2 ∧
  entryValue (makeEntry a0 a1 a2 a3) = a3

assumption [logEntry_eta] ∀ r,
  makeEntry (entryTerm r) (entryKind r) (entryConfig r) (entryValue r) = r

assumption [message_reads] ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
  mtype (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a0 ∧
  msubtype (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a1 ∧
  mterm (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a2 ∧
  mlastLogTerm (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a3 ∧
  mlastLogIndex (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a4 ∧
  mvoteGranted (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a5 ∧
  mprevLogIndex (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a6 ∧
  mprevLogTerm (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a7 ∧
  mentries (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a8 ∧
  mcommitIndex (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a9 ∧
  msuccess (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a10 ∧
  mmatchIndex (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a11 ∧
  msource (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a12 ∧
  mdest (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a13

assumption [message_eta] ∀ r,
  makeMessage (mtype r) (msubtype r) (mterm r) (mlastLogTerm r) (mlastLogIndex r) (mvoteGranted r) (mprevLogIndex r) (mprevLogTerm r) (mentries r) (mcommitIndex r) (msuccess r) (mmatchIndex r) (msource r) (mdest r) = r

assumption [electionRec_reads] ∀ a0 a1 a2,
  eserver (makeElection a0 a1 a2) = a0 ∧
  eterm (makeElection a0 a1 a2) = a1 ∧
  eentries (makeElection a0 a1 a2) = a2

assumption [electionRec_eta] ∀ r,
  makeElection (eserver r) (eterm r) (eentries r) = r

assumption [commitRec_reads] ∀ a0 a1 a2,
  cserver (makeCommit a0 a1 a2) = a0 ∧
  cterm (makeCommit a0 a1 a2) = a1 ∧
  centries (makeCommit a0 a1 a2) = a2

assumption [commitRec_eta] ∀ r,
  makeCommit (cserver r) (cterm r) (centries r) = r

assumption [set_extensional] ∀ (a b : serverSet), (∀ x : server, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_empty] ∀ x : server, ¬ FinSet.mem x (FinSet.empty : serverSet)
assumption [set_insert] ∀ (x y : server) (s : serverSet), FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [set_remove] ∀ (x y : server) (s : serverSet), FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s
assumption [set_inter] ∀ (x : server) (a b : serverSet), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : serverSet, 0 ≤ FinSet.card s
assumption [set_card_empty] FinSet.card (FinSet.empty : serverSet) = 0
assumption [set_card_insert] ∀ (x : server) (s : serverSet),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [set_card_remove] ∀ (x : server) (s : serverSet),
  FinSet.card (FinSet.remove x s) = FinSet.card s - if FinSet.mem x s then 1 else 0
assumption [set_index_range] ∀ s x, FinSet.mem x s → 0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s
assumption [set_index_inverse] ∀ s x, FinSet.mem x s → setAt s (setIndex s x) = x
assumption [set_index_onto] ∀ s (k : Int), 0 ≤ k → k < FinSet.card s →
  FinSet.mem (setAt s k) s ∧ setIndex s (setAt s k) = k

assumption [seq_length_nonneg] ∀ (s : logSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : logSeq) = 0
assumption [seq_extensional] ∀ (s t : logSeq), TSeq.len s = TSeq.len t →
  (∀ k : Int, 1 ≤ k → k ≤ TSeq.len s → TSeq.nth s k = TSeq.nth t k) → s = t
assumption [seq_append_length] ∀ (s : logSeq) e, TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : logSeq) e (k : Int), 1 ≤ k → k ≤ TSeq.len s →
  TSeq.nth (TSeq.append s e) k = TSeq.nth s k
assumption [seq_append_last] ∀ (s : logSeq) e, TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [seq_concat_length] ∀ (s t : logSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ (s t : logSeq) (k : Int), 1 ≤ k → k ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) k = TSeq.nth s k
assumption [seq_concat_right] ∀ (s t : logSeq) (k : Int), TSeq.len s < k → k ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) k = TSeq.nth t (k - TSeq.len s)
assumption [subseq_length] ∀ (s : logSeq) lo hi, TSeq.len (TSeq.subSeq s lo hi) = maxI 0 (hi - lo + 1)
assumption [subseq_entry] ∀ (s : logSeq) lo hi (k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  1 ≤ lo + k - 1 → lo + k - 1 ≤ TSeq.len s →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)

assumption [first_new_range] ∀ old entries prev, 0 ≤ prev →
  1 ≤ firstNew old entries prev ∧ firstNew old entries prev ≤ TSeq.len entries + 1
assumption [first_new_before] ∀ old entries prev (j : Int), 0 ≤ prev →
  1 ≤ j → j < firstNew old entries prev →
  prev + j ≤ TSeq.len old ∧ (entryTerm (TSeq.nth old (prev + j))) = (entryTerm (TSeq.nth entries j))
assumption [first_new_mismatch] ∀ old entries prev, 0 ≤ prev →
  firstNew old entries prev ≤ TSeq.len entries →
  (TSeq.len old < prev + firstNew old entries prev ∨
    (entryTerm (TSeq.nth old (prev + firstNew old entries prev))) ≠
      (entryTerm (TSeq.nth entries (firstNew old entries prev))))

theory ghost function logTermAt (s : logSeq) (k : Int) : Int :=
  if 1 ≤ k ∧ k ≤ TSeq.len s then (entryTerm (TSeq.nth s k)) else 0
theory ghost function lastLogTermOf (s : logSeq) : Int := logTermAt s (TSeq.len s)
theory ghost relation configIndex (s : logSeq) (k : Int) :=
  1 ≤ k ∧ k ≤ TSeq.len s ∧ (entryKind (TSeq.nth s k)) = EntryKind.ConfigEntry
assumption [latest_config_empty] ∀ s bound,
  latestConfigIdxIn s bound = 0 ↔ ¬ ∃ k : Int, configIndex s k ∧ k ≤ bound
assumption [latest_config_member] ∀ s bound, latestConfigIdxIn s bound ≠ 0 →
  configIndex s (latestConfigIdxIn s bound) ∧ latestConfigIdxIn s bound ≤ bound
assumption [latest_config_greatest] ∀ s bound (k : Int), configIndex s k → k ≤ bound →
  k ≤ latestConfigIdxIn s bound

theory ghost function lastConfigIndex (s : logSeq) : Int := latestConfigIdxIn s (TSeq.len s)
theory ghost function previousConfigIndex (s : logSeq) : Int :=
  latestConfigIdxIn s (lastConfigIndex s - 1)
theory ghost function configAt (allS : serverSet) (s : logSeq) (k : Int) : serverSet :=
  if k = 0 then allS else (entryConfig (TSeq.nth s k))
theory ghost function mergeEntries (old entries : logSeq) (prev : Int) : logSeq :=
  if TSeq.len entries = 0 then old else
    if firstNew old entries prev = TSeq.len entries + 1 then old else
      TSeq.concat (TSeq.subSeq old 1 (prev + firstNew old entries prev - 1))
        (TSeq.subSeq entries (firstNew old entries prev) (TSeq.len entries))
theory ghost relation isPrefixSeq (a b : logSeq) :=
  TSeq.len a ≤ TSeq.len b ∧ a = TSeq.subSeq b 1 (TSeq.len a)

-- Expand these definitions in action VCs and SMT goals while their theory is in scope.
attribute [local smtSimp] id_eq instIsSubReaderOfRefl.readFrom_id
attribute [local nextSimp, local smtSimp]
  lastConfigIndex lastLogTermOf logTermAt mergeEntries configAt previousConfigIndex

assumption [all_servers_total] ∀ s, FinSet.mem s allServers
assumption [values_nonempty] ∃ v, isValue v
assumption [nil_not_value] ¬ isValue NilValue

-- Set comprehension Agree(idx), expressed relationally. Finite set algebra
-- supplies its unique extension; no predicate/function is passed to a filter.
ghost relation agreeQuorum (i : server) (voters : serverSet) (idx : Int) :=
  ∃ a : serverSet,
    (∀ s, FinSet.mem s a ↔ s = i ∨ matchIndex i s ≥ idx) ∧
    FinSet.card (FinSet.inter a voters) * 2 > FinSet.card voters

after_init {
  currentTerm S := (0 : Int)
  votedFor S := nilServer
  votedForDef S := false
  logs S := TSeq.empty
  pcRole S := Follower
  commitIndex S := (0 : Int)
  nextIndex S T := (1 : Int)
  matchIndex S T := (0 : Int)
  votesGranted S := FinSet.empty
  networkMessages := emptyBag
  leaseContact S := FinSet.empty
  diskBlocked S := false
  committedConfig S := allServers
  latestConfig S := allServers
  committedConfigIndex S := (0 : Int)
  latestConfigIndex S := (0 : Int)
  persistedTerm S := (0 : Int)
  persistedVoteTerm S := (0 : Int)
  persistedVotedFor S := nilServer
  persistedVotedForDef S := false
  pendingVoteDef S := false
  pendingVoteCand S := nilServer
  pendingVoteTerm S := (0 : Int)
  elections := FinSet.empty
  commits := FinSet.empty
}

action Timeout (i : server) {
  require pcRole i = Follower ∨ pcRole i = Candidate
  require FinSet.mem i (latestConfig i)
  require ¬ pendingVoteDef i
  let newTerm := currentTerm i + (1 : Int)
  let lastT := lastLogTermOf (logs i)
  let lastI := TSeq.len (logs i)
  let targets := latestConfig i
  currentTerm i := newTerm
  pcRole i := Candidate
  votedFor i := i
  votedForDef i := true
  votesGranted i := FinSet.insert i FinSet.empty
  persistedTerm i := newTerm
  persistedVoteTerm i := newTerm
  persistedVotedFor i := i
  persistedVotedForDef i := true
  -- SetToBag adds exactly one request for each eligible destination.
  networkMessages := sendVoteRequests networkMessages targets i newTerm lastT lastI
}

/-! `HandleRequestVoteRequest` is a four-way disjunction whose first branch
(reject while `Follower`) overlaps the other three, so the branches become four
separate actions rather than one `if`-chain. -/

action HandleRequestVoteRequest_FollowerReject {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  require pcRole i = Follower
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  networkMessages := removeMessage m networkMessages
  networkMessages := insertMessage reply networkMessages
}

action HandleRequestVoteRequest_Reject {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  let oldTerm := currentTerm i
  let logOk := (mlastLogTerm m) > lastLogTermOf (logs i) ∨
    ((mlastLogTerm m) = lastLogTermOf (logs i) ∧ (mlastLogIndex m) ≥ (TSeq.len (logs i)))
  let canGrant := logOk ∧
    ((mterm m) > oldTerm ∨
     ((mterm m) = oldTerm ∧ (¬ votedForDef i ∨ votedFor i = (msource m))))
  require (mterm m) < oldTerm ∨ ((mterm m) ≥ oldTerm ∧ ¬ canGrant)
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (maxI oldTerm (mterm m)) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  networkMessages := removeMessage m networkMessages
  networkMessages := insertMessage reply networkMessages
  if (mterm m) > oldTerm then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
    persistedTerm i := (mterm m)
}

action HandleRequestVoteRequest_GrantSameTerm {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  let logOk := (mlastLogTerm m) > lastLogTermOf (logs i) ∨
    ((mlastLogTerm m) = lastLogTermOf (logs i) ∧ (mlastLogIndex m) ≥ (TSeq.len (logs i)))
  require (mterm m) = currentTerm i
  require logOk ∧ (¬ votedForDef i ∨ votedFor i = (msource m))
  votedFor i := (msource m)
  votedForDef i := true
  persistedVoteTerm i := (mterm m)
  persistedVotedFor i := (msource m)
  persistedVotedForDef i := true
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
    0 true 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  networkMessages := removeMessage m networkMessages
  networkMessages := insertMessage reply networkMessages
}

action HandleRequestVoteRequest_GrantHigherTerm {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  let logOk := (mlastLogTerm m) > lastLogTermOf (logs i) ∨
    ((mlastLogTerm m) = lastLogTermOf (logs i) ∧ (mlastLogIndex m) ≥ (TSeq.len (logs i)))
  require (mterm m) > currentTerm i
  require logOk
  currentTerm i := (mterm m)
  votedFor i := (msource m)
  votedForDef i := true
  pcRole i := Follower
  persistedTerm i := (mterm m)
  pendingVoteDef i := true
  pendingVoteCand i := (msource m)
  pendingVoteTerm i := (mterm m)
  networkMessages := removeMessage m networkMessages
}

action CompletePersistVote (i : server) {
  require pendingVoteDef i
  let cand := pendingVoteCand i
  let trm := pendingVoteTerm i
  persistedVoteTerm i := trm
  persistedVotedFor i := cand
  persistedVotedForDef i := true
  pendingVoteDef i := false
  pendingVoteCand i := nilServer
  pendingVoteTerm i := (0 : Int)
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) trm 0
    0 true 0 0
    TSeq.empty 0 false 0
    i cand)
  networkMessages := insertMessage reply networkMessages
}

action HandleRequestVoteResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.RequestVoteResponse)
  let i := (mdest m)
  require pcRole i = Candidate
  if (mterm m) > currentTerm i then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
    persistedTerm i := (mterm m)
  else
    if (mterm m) = currentTerm i ∧ (mvoteGranted m) then
      votesGranted i := FinSet.insert (msource m) (votesGranted i)
  networkMessages := removeMessage m networkMessages
}

action BecomeLeader (i : server) {
  require pcRole i = Candidate
  let voters := latestConfig i
  require FinSet.card (FinSet.inter (votesGranted i) voters) * 2 > FinSet.card voters
  pcRole i := Leader
  nextIndex i J := (TSeq.len (logs i)) + (1 : Int)
  matchIndex i J := (0 : Int)
  leaseContact i := FinSet.empty
  -- RecordEvents: this is the only action that makes a server a Leader.
  elections := FinSet.insert (makeElection i (currentTerm i) (logs i)) elections
}

action ClientRequest (i : server) (v : value) {
  require isValue v
  require pcRole i = Leader
  require ¬ diskBlocked i
  logs i := TSeq.append (logs i)
    (makeEntry (currentTerm i) (.ValueEntry) FinSet.empty v)
}

action ProposeConfigChange (i : server) (s : server) {
  require pcRole i = Leader
  require ¬ diskBlocked i
  require committedConfigIndex i = latestConfigIndex i
  require commitIndex i > 0
  let ciTerm := (entryTerm (TSeq.nth (logs i) (commitIndex i)))
  require ciTerm = currentTerm i
  require (¬ FinSet.mem s (latestConfig i)) ∨
    (FinSet.mem s (latestConfig i) ∧ FinSet.card (latestConfig i) > 1)
  let oldCfg := latestConfig i
  let newConfig := if FinSet.mem s oldCfg then FinSet.remove s oldCfg
                   else FinSet.insert s oldCfg
  let newLog := TSeq.append (logs i)
    (makeEntry (currentTerm i) (.ConfigEntry) newConfig NilValue)
  logs i := newLog
  latestConfig i := newConfig
  latestConfigIndex i := (TSeq.len newLog)
  matchIndex i J := if FinSet.mem J newConfig ∧ FinSet.mem J oldCfg
                    then matchIndex i J else (0 : Int)
}

action ReplicateEntries (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
  require ¬ diskBlocked i
  let prevIdx := nextIndex i j - (1 : Int)
  let prevTerm := logTermAt (logs i) prevIdx
  let lastIdx := TSeq.len (logs i)
  -- At nextIndex = 0, the slice has one extra, unspecified first entry;
  -- its predecessor remains -1, and logOk rejects that message.
  let entries := TSeq.subSeq (logs i) (nextIndex i j) lastIdx
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Replicate) (currentTerm i) 0
    0 false prevIdx prevTerm
    entries (commitIndex i) false 0
    i j)
  networkMessages := insertMessage reply networkMessages
}

action SendHeartbeat (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i j)
  networkMessages := insertMessage reply networkMessages
}

-- The three disjuncts are guarded by `mterm < currentTerm`, `≥ ∧ ¬logOk` and
-- `≥ ∧ logOk`, which are mutually exclusive, so one `if`-chain suffices.
action HandleAppendEntriesRequest {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.AppendEntriesRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i ∨ (msubtype m) = (.Heartbeat)
  let oldTerm := currentTerm i
  let oldCommit := commitIndex i
  let logOk := (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ (TSeq.len (logs i)) ∧
     logTermAt (logs i) (mprevLogIndex m) = (mprevLogTerm m))
  if (mterm m) < oldTerm then
    let reply :=
      (makeMessage (.AppendEntriesResponse) ((msubtype m)) oldTerm 0
      0 false 0 0
      TSeq.empty 0 false 0
      i ((msource m)))
    networkMessages := removeMessage m networkMessages
    networkMessages := insertMessage reply networkMessages
  else
    if ¬ logOk then
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i ((msource m)))
      networkMessages := removeMessage m networkMessages
      networkMessages := insertMessage reply networkMessages
      currentTerm i := (mterm m)
      pcRole i := Follower
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
        persistedTerm i := (mterm m)
    else
      -- `logOk` rejects every negative predecessor; no cast is needed.
      let newLog := mergeEntries (logs i) (mentries m) (mprevLogIndex m)
      let newLastIdx := (TSeq.len newLog)
      let newLatest := lastConfigIndex newLog
      let priorConfig := previousConfigIndex newLog
      let newCommitIdx := if (mcommitIndex m) > oldCommit
                          then minI (mcommitIndex m) newLastIdx else oldCommit
      let newCCI := if newLatest ≤ newCommitIdx then newLatest
                    else maxI priorConfig (minI (committedConfigIndex i) newLatest)
      logs i := newLog
      commitIndex i := newCommitIdx
      latestConfig i := configAt allServers newLog newLatest
      latestConfigIndex i := newLatest
      committedConfigIndex i := newCCI
      committedConfig i := configAt allServers newLog newCCI
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 true ((mprevLogIndex m) + (TSeq.len (mentries m)))
        i ((msource m)))
      networkMessages := removeMessage m networkMessages
      networkMessages := insertMessage reply networkMessages
      currentTerm i := (mterm m)
      pcRole i := Follower
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
        persistedTerm i := (mterm m)
      -- RecordEvents; `currentTerm'[i]` is `(mterm m)`.
      if newCommitIdx > oldCommit then
        commits := FinSet.insert (makeCommit i ((mterm m)) (TSeq.subSeq newLog 1 newCommitIdx)) commits
}

action HandleReplicateResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Replicate)
  let i := (mdest m)
  require pcRole i = Leader
  if (mterm m) > currentTerm i then
    currentTerm i := (mterm m)
    pcRole i := Follower
    votedFor i := nilServer
    votedForDef i := false
    persistedTerm i := (mterm m)
    leaseContact i := FinSet.empty
  else
    if (mterm m) = currentTerm i then
      if (msuccess m) then
        nextIndex i (msource m) := maxI (nextIndex i (msource m)) ((mmatchIndex m) + (1 : Int))
        matchIndex i (msource m) := maxI (matchIndex i (msource m)) (mmatchIndex m)
        leaseContact i := FinSet.insert (msource m) (leaseContact i)
      else
        nextIndex i (msource m) := maxI 1 (nextIndex i (msource m) - (1 : Int))
  networkMessages := removeMessage m networkMessages
}

action HandleHeartbeatResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Heartbeat)
  let i := (mdest m)
  require pcRole i = Leader
  leaseContact i := FinSet.insert (msource m) (leaseContact i)
  networkMessages := removeMessage m networkMessages
}

action AdvanceCommitIndex (i : server) {
  require pcRole i = Leader
  let oldCommit := commitIndex i
  let lastIdx := (TSeq.len (logs i))
  let voters := latestConfig i
  -- CHOOSE the unique maximum of agreeIdxs. There is no candidate exactly
  -- when the source's agreeIdxs = {}; the source action is then disabled.
  let newCommitIdx : Int :|
    oldCommit < newCommitIdx ∧ newCommitIdx ≤ lastIdx ∧
    agreeQuorum i voters newCommitIdx ∧ logTermAt (logs i) newCommitIdx = currentTerm i ∧
    (∀ idx : Int, oldCommit < idx → idx ≤ lastIdx → agreeQuorum i voters idx →
      logTermAt (logs i) idx = currentTerm i → idx ≤ newCommitIdx)
  let newCCI := if latestConfigIndex i ≤ newCommitIdx then latestConfigIndex i
                else committedConfigIndex i
  let newCC := configAt allServers (logs i) newCCI
  commitIndex i := newCommitIdx
  committedConfigIndex i := newCCI
  committedConfig i := newCC
  if ¬ FinSet.mem i newCC then
    pcRole i := Follower
  -- RecordEvents: the chosen maximum is strictly above the old commit index;
  -- `currentTerm'[i]` is `currentTerm[i]`.
  if newCommitIdx > oldCommit then
    commits := FinSet.insert (makeCommit i (currentTerm i) ((TSeq.subSeq (logs i) 1 newCommitIdx))) commits
}

action CheckLeaderLease (i : server) {
  require pcRole i = Leader
  let voters := latestConfig i
  let contacted := FinSet.inter voters (FinSet.insert i (leaseContact i))
  if ¬ (FinSet.card contacted * 2 > FinSet.card voters) then
    pcRole i := Follower
  leaseContact i := FinSet.empty
}

action DiskBlock (i : server) {
  require ¬ diskBlocked i
  diskBlocked i := true
}

action DiskUnblock (i : server) {
  require diskBlocked i
  diskBlocked i := false
}

action Crash (i : server) {
  pcRole i := Follower
  commitIndex i := (0 : Int)
  nextIndex i J := (1 : Int)
  matchIndex i J := (0 : Int)
  votesGranted i := FinSet.empty
  leaseContact i := FinSet.empty
  diskBlocked i := false
  currentTerm i := persistedTerm i
  if persistedVoteTerm i = persistedTerm i then
    votedFor i := persistedVotedFor i
    votedForDef i := persistedVotedForDef i
  else
    votedFor i := nilServer
    votedForDef i := false
  pendingVoteDef i := false
  pendingVoteCand i := nilServer
  pendingVoteTerm i := (0 : Int)
  latestConfig i := configAt allServers (logs i)
    (latestConfigIdxIn (logs i) (TSeq.len (logs i)))
  latestConfigIndex i := lastConfigIndex (logs i)
  committedConfigIndex i := previousConfigIndex (logs i)
  committedConfig i := configAt allServers (logs i) (previousConfigIndex (logs i))
}

action LoseMessage {
  let m : message :| TLA.BagMembership.contains m networkMessages
  networkMessages := removeMessage m networkMessages
}

-- The source's four `mtype` disjuncts all carry the same term test, so their
-- disjunction is exactly `(mterm m) < currentTerm[(mdest m)]`.
action DropStaleMessage {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mterm m) < currentTerm (mdest m)
  networkMessages := removeMessage m networkMessages
}

safety [ElectionSafety]
  ∀ (a : electionRec), electionHistory a →
    ∀ (b : electionRec), electionHistory b →
    (eterm a) = (eterm b) → (eserver a) = (eserver b)

safety [LogMatching]
  ∀ (a b : server) (k : Int),
    1 ≤ k → k ≤ minI (TSeq.len (logs a)) (TSeq.len (logs b)) →
    logTermAt (logs a) k = logTermAt (logs b) k →
    TSeq.subSeq (logs a) 1 k = TSeq.subSeq (logs b) 1 k

-- `\A c \in commitHistory, e \in electionHistory : \A k \in 1..Len(c.entries) :
--    c.term < e.term => k <= Len(e.entries) /\ e.entries[k] = c.entries[k]`;
-- both reads are inside `DOMAIN` once `k <= Len(e.entries)` holds.
safety [LeaderCompleteness]
  ∀ (c : commitRec), commitHistory c →
    ∀ (e : electionRec), electionHistory e →
    (cterm c) < (eterm e) → isPrefixSeq (centries c) (eentries e)

safety [StateMachineSafety]
  ∀ (a : commitRec), commitHistory a →
    ∀ (b : commitRec), commitHistory b →
    isPrefixSeq (centries a) (centries b) ∨ isPrefixSeq (centries b) (centries a)

safety [CommittedEntriesPreserved]
  ∀ (c : commitRec),
    commitHistory c → isPrefixSeq (centries c) (logs (cserver c))

-- At most one configuration index above the bound, stated without
-- constructing a list or taking its length.
safety [ConfigurationSafety]
  ∀ (s : server) (a b : Int), pcRole s = Leader →
    configIndex (logs s) a → configIndex (logs s) b →
    maxI (commitIndex s) (committedConfigIndex s) < a →
    maxI (commitIndex s) (committedConfigIndex s) < b → a = b

-- Integer carriers do not enforce the source's numeric domains. These are
-- proof obligations, not assumptions or enabling guards.
invariant [NumericDomains]
  (∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧ 0 ≤ persistedTerm s ∧
    0 ≤ persistedVoteTerm s ∧ 0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s) ∧
  (∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t) ∧
  (∀ m, TLA.BagMembership.contains m networkMessages → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)) ∧
  (∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ (entryTerm (TSeq.nth (logs s) k))) ∧
  (∀ e, electionHistory e → 0 ≤ (eterm e)) ∧
  (∀ c, commitHistory c → 0 ≤ (cterm c))

#gen_spec

#register_module

end HashicorpRaft_v0
