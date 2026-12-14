import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Original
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
import VeilChain
import ShrinkVCPremises

veil module HashicorpRaft_v9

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

export HashicorpRaft_v0 (EntryKind)
namespace EntryKind
export HashicorpRaft_v0.EntryKind (ValueEntry ConfigEntry)
end EntryKind

export HashicorpRaft_v0 (MsgKind)
namespace MsgKind
export HashicorpRaft_v0.MsgKind (RequestVoteRequest RequestVoteResponse AppendEntriesRequest AppendEntriesResponse)
end MsgKind

export HashicorpRaft_v0 (SubKind)
namespace SubKind
export HashicorpRaft_v0.SubKind (Replicate Heartbeat NoSub)
end SubKind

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

function currentTerm : server → Int
function votedFor : server → server
relation votedForDef : server → Bool
function logs : server → logSeq
function pcRole : server → role
function commitIndex : server → Int
function nextIndex : server → server → Int
function matchIndex : server → server → Int
function votesGranted : server → serverSet
function committedConfigIndex : server → Int
function latestConfigIndex : server → Int
function latestConfig : server → serverSet
function persistedVoteTerm : server → Int
function persistedVotedFor : server → server
relation persistedVotedForDef : server → Bool
relation pendingVoteDef : server → Bool
function pendingVoteCand : server → server
function pendingVoteTerm : server → Int
relation electionHistory : electionRec → Bool
relation commitHistory : commitRec → Bool
-- Ghost history (add_ghost): completed votes (response sent or self-vote), the voter's log when it
-- voted, the log of the leader of each term, and the highest index each server acknowledged per term.
relation voted : server → Int → server → Bool
function votedLog : server → Int → logSeq
function tlog : Int → logSeq
function ackIdx : server → Int → Int
-- Ghost: every message ever sent (the network as a monotone set).
relation sent : message → Bool
-- Ghost: the term of the commit record that set the server's current commit index.
function commitTerm : server → Int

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
-- `latest_config_empty` (an iff with an existential) is dropped: both directions follow from
-- `latest_config_member` and `latest_config_greatest` (config indices are >= 1).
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
  latestConfig S := allServers
  committedConfigIndex S := (0 : Int)
  latestConfigIndex S := (0 : Int)
  persistedVoteTerm S := (0 : Int)
  persistedVotedFor S := nilServer
  persistedVotedForDef S := false
  pendingVoteDef S := false
  pendingVoteCand S := nilServer
  pendingVoteTerm S := (0 : Int)
  electionHistory E := false
  commitHistory C := false
  voted S T C := false
  votedLog S T := TSeq.empty
  tlog T := TSeq.empty
  ackIdx S T := (0 : Int)
  sent M := false
  commitTerm S := (0 : Int)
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
  persistedVoteTerm i := newTerm
  persistedVotedFor i := i
  persistedVotedForDef i := true
  voted i newTerm i := true
  votedLog i newTerm := logs i
  -- SetToBag adds exactly one request for each eligible destination.
  sent M := sent M ∨ ((mdest M) ≠ i ∧ FinSet.mem (mdest M) targets ∧
    M =
          (makeMessage (.RequestVoteRequest) (.NoSub) newTerm lastT
            lastI false 0 0
            TSeq.empty 0 false 0
            i ((mdest M))))
}

/-! `HandleRequestVoteRequest` is a four-way disjunction whose first branch
(reject while `Follower`) overlaps the other three, so the branches become four
separate actions rather than one `if`-chain. -/

action HandleRequestVoteRequest_FollowerReject {
  let m :| sent m
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  require pcRole i = Follower
  sent (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i ((msource m))) := true
}

action HandleRequestVoteRequest_Reject {
  let m :| sent m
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
  sent (makeMessage (.RequestVoteResponse) (.NoSub) (maxI oldTerm (mterm m)) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i ((msource m))) := true
  if (mterm m) > oldTerm then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
}

action HandleRequestVoteRequest_GrantSameTerm {
  let m :| sent m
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
  voted i (mterm m) (msource m) := true
  votedLog i (mterm m) := logs i
  sent (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
        0 true 0 0
        TSeq.empty 0 false 0
        i ((msource m))) := true
}

action HandleRequestVoteRequest_GrantHigherTerm {
  let m :| sent m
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
  pendingVoteDef i := true
  pendingVoteCand i := (msource m)
  pendingVoteTerm i := (mterm m)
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
  voted i trm cand := true
  votedLog i trm := logs i
  sent (makeMessage (.RequestVoteResponse) (.NoSub) trm 0
        0 true 0 0
        TSeq.empty 0 false 0
        i cand) := true
}

action HandleRequestVoteResponse {
  let m :| sent m
  require (mtype m) = (.RequestVoteResponse)
  let i := (mdest m)
  require pcRole i = Candidate
  if (mterm m) > currentTerm i then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
  else
    if (mterm m) = currentTerm i ∧ (mvoteGranted m) then
      votesGranted i := FinSet.insert (msource m) (votesGranted i)
}

action BecomeLeader (i : server) {
  require pcRole i = Candidate
  let voters := latestConfig i
  require FinSet.card (FinSet.inter (votesGranted i) voters) * 2 > FinSet.card voters
  pcRole i := Leader
  nextIndex i J := (TSeq.len (logs i)) + (1 : Int)
  matchIndex i J := (0 : Int)
  -- RecordEvents: this is the only action that makes a server a Leader.
  electionHistory (makeElection i (currentTerm i) (logs i)) := true
  tlog (currentTerm i) := logs i
}

action ClientRequest (i : server) (v : value) {
  require isValue v
  require pcRole i = Leader
  logs i := TSeq.append (logs i)
    (makeEntry (currentTerm i) (.ValueEntry) FinSet.empty v)
  tlog (currentTerm i) := logs i
}

action ProposeConfigChange (i : server) (s : server) {
  require pcRole i = Leader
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
  tlog (currentTerm i) := logs i
  latestConfig i := newConfig
  latestConfigIndex i := (TSeq.len newLog)
  matchIndex i J := if FinSet.mem J newConfig ∧ FinSet.mem J oldCfg
                    then matchIndex i J else (0 : Int)
}

action ReplicateEntries (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
  let prevIdx := nextIndex i j - (1 : Int)
  let prevTerm := logTermAt (logs i) prevIdx
  let lastIdx := TSeq.len (logs i)
  -- At nextIndex = 0, the slice has one extra, unspecified first entry;
  -- its predecessor remains -1, and logOk rejects that message.
  let entries := TSeq.subSeq (logs i) (nextIndex i j) lastIdx
  sent (makeMessage (.AppendEntriesRequest) (.Replicate) (currentTerm i) 0
        0 false prevIdx prevTerm
        entries (commitIndex i) false 0
        i j) := true
}

action SendHeartbeat (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
  sent (makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i j) := true
}

-- The three disjuncts are guarded by `mterm < currentTerm`, `≥ ∧ ¬logOk` and
-- `≥ ∧ logOk`, which are mutually exclusive, so one `if`-chain suffices.
action HandleAppendEntriesRequest {
  let m :| sent m
  require (mtype m) = (.AppendEntriesRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i ∨ (msubtype m) = (.Heartbeat)
  let oldTerm := currentTerm i
  let oldCommit := commitIndex i
  let logOk := (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ (TSeq.len (logs i)) ∧
     logTermAt (logs i) (mprevLogIndex m) = (mprevLogTerm m))
  if (mterm m) < oldTerm then
    sent (makeMessage (.AppendEntriesResponse) ((msubtype m)) oldTerm 0
          0 false 0 0
          TSeq.empty 0 false 0
          i ((msource m))) := true
  else
    if ¬ logOk then
      sent (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
            0 false 0 0
            TSeq.empty 0 false 0
            i ((msource m))) := true
      currentTerm i := (mterm m)
      pcRole i := Follower
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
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
      sent (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
            0 false 0 0
            TSeq.empty 0 true ((mprevLogIndex m) + (TSeq.len (mentries m)))
            i ((msource m))) := true
      currentTerm i := (mterm m)
      pcRole i := Follower
      ackIdx i (mterm m) := maxI (ackIdx i (mterm m)) ((mprevLogIndex m) + (TSeq.len (mentries m)))
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
      -- RecordEvents; `currentTerm'[i]` is `(mterm m)`.
      if newCommitIdx > oldCommit then
        commitHistory (makeCommit i ((mterm m)) (TSeq.subSeq newLog 1 newCommitIdx)) := true
        commitTerm i := (mterm m)
}

action HandleReplicateResponse {
  let m :| sent m
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Replicate)
  let i := (mdest m)
  require pcRole i = Leader
  if (mterm m) > currentTerm i then
    currentTerm i := (mterm m)
    pcRole i := Follower
    votedFor i := nilServer
    votedForDef i := false
  else
    if (mterm m) = currentTerm i then
      if (msuccess m) then
        nextIndex i (msource m) := maxI (nextIndex i (msource m)) ((mmatchIndex m) + (1 : Int))
        matchIndex i (msource m) := maxI (matchIndex i (msource m)) (mmatchIndex m)
      else
        nextIndex i (msource m) := maxI 1 (nextIndex i (msource m) - (1 : Int))
}

action AdvanceCommitIndex (i : server) {
  require pcRole i = Leader
  let oldCommit := commitIndex i
  let lastIdx := (TSeq.len (logs i))
  let voters := latestConfig i
  -- Any quorum-agreed index of the current term above the old commit index (the source takes the
  -- maximum; maximality is not needed for safety).
  let newCommitIdx : Int :|
    oldCommit < newCommitIdx ∧ newCommitIdx ≤ lastIdx ∧
    agreeQuorum i voters newCommitIdx ∧ logTermAt (logs i) newCommitIdx = currentTerm i
  let newCCI := if latestConfigIndex i ≤ newCommitIdx then latestConfigIndex i
                else committedConfigIndex i
  let newCC := configAt allServers (logs i) newCCI
  commitIndex i := newCommitIdx
  committedConfigIndex i := newCCI
  if ¬ FinSet.mem i newCC then
    pcRole i := Follower
  -- RecordEvents: the chosen maximum is strictly above the old commit index;
  -- `currentTerm'[i]` is `currentTerm[i]`.
  if newCommitIdx > oldCommit then
    commitHistory (makeCommit i (currentTerm i) ((TSeq.subSeq (logs i) 1 newCommitIdx))) := true
    commitTerm i := currentTerm i
}

-- The lease bookkeeping is gone: a leader may step down at any time (`stepDown`).
action CheckLeaderLease (i : server) (stepDown : Bool) {
  require pcRole i = Leader
  if stepDown then
    pcRole i := Follower
}

action Crash (i : server) {
  pcRole i := Follower
  commitIndex i := (0 : Int)
  nextIndex i J := (1 : Int)
  matchIndex i J := (0 : Int)
  votesGranted i := FinSet.empty
  if persistedVoteTerm i = currentTerm i then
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
}

safety [ElectionSafety]
  ∀ (a b : electionRec),
    electionHistory a → electionHistory b →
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
  ∀ (c : commitRec)
    (e : electionRec) (k : Int),
    commitHistory c → electionHistory e →
    1 ≤ k → k ≤ (TSeq.len (centries c)) →
    (cterm c) < (eterm e) →
    k ≤ (TSeq.len (eentries e)) ∧ TSeq.nth (eentries e) k = TSeq.nth (centries c) k

safety [StateMachineSafety]
  ∀ (a b : commitRec),
    commitHistory a → commitHistory b →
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
  (∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧
    0 ≤ persistedVoteTerm s ∧ 0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s) ∧
  (∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t) ∧
  (∀ m, sent m → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)) ∧
  (∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ (entryTerm (TSeq.nth (logs s) k))) ∧
  (∀ e, electionHistory e → 0 ≤ (eterm e)) ∧
  (∀ c, commitHistory c → 0 ≤ (cterm c))

-- lemma module SeqDeriveLemmas
section
theorem listSubSeq_congr_nth {α : Type} [Inhabited α] (a b : List α) (k : Int)
    (h : ∀ j : Int, 1 ≤ j → j ≤ k → listNth a j = listNth b j) :
    listSubSeq a 1 k = listSubSeq b 1 k := by
  unfold listSubSeq
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply h <;> omega

theorem listSubSeq_self {α : Type} [Inhabited α] (l : List α) :
    listSubSeq l 1 (l.length : Int) = l := by
  unfold listSubSeq
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp at h1
    rw [listNth_of_pos l (by omega)]
    have : ((1 : Int) + (n : Int) - 1).toNat = n := by omega
    rw [this]
    simp [List.getD_eq_getElem?_getD, h1]

theorem seq_prefix_cmp {α : Type} [Inhabited α] (a b t : List α)
    (ha : ∀ j : Int, 1 ≤ j → j ≤ (a.length : Int) → listNth a j = listNth t j)
    (hb : ∀ j : Int, 1 ≤ j → j ≤ (b.length : Int) → listNth b j = listNth t j) :
    ((a.length : Int) ≤ (b.length : Int) ∧ a = listSubSeq b 1 (a.length : Int)) ∨
    ((b.length : Int) ≤ (a.length : Int) ∧ b = listSubSeq a 1 (b.length : Int)) := by
  rcases le_total (a.length : Int) (b.length : Int) with h | h
  · left
    refine ⟨h, ?_⟩
    conv_lhs => rw [← listSubSeq_self a]
    apply listSubSeq_congr_nth
    intro j h1 h2
    rw [ha j h1 h2, hb j h1 (by omega)]
  · right
    refine ⟨h, ?_⟩
    conv_lhs => rw [← listSubSeq_self b]
    apply listSubSeq_congr_nth
    intro j h1 h2
    rw [hb j h1 h2, ha j h1 (by omega)]
end

-- lemma module MergeLemmas
section
theorem ml_ite_intro {c : Prop} {d : Decidable c} {A B : Prop} (h1 : c → A) (h2 : ¬c → B) :
    @ite Prop c d A B := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem ml_nth_subSeq {α : Type} [Inhabited α] (l : List α) (m n i : Int) (h1 : 1 ≤ i) (h2 : i ≤ n - m + 1) :
    TLA.listNth (TLA.listSubSeq l m n) i = TLA.listNth l (m + i - 1) :=
  TLA.listLawful.nth_subSeq l m n i h1 h2

theorem ml_len_subSeq {α : Type} [Inhabited α] (l : List α) (m n : Int) (h : 0 ≤ n - m + 1) :
    ((TLA.listSubSeq l m n).length : Int) = n - m + 1 := by
  simp only [TLA.listSubSeq, List.length_map, List.length_range]
  omega

theorem ml_nth_append_left {α : Type} [Inhabited α] (l r : List α) (i : Int) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : Int)) : TLA.listNth (l ++ r) i = TLA.listNth l i :=
  TLA.listLawful.nth_concat_left l r i h1 h2

theorem ml_nth_append_right {α : Type} [Inhabited α] (l r : List α) (i : Int) (h1 : (l.length : Int) < i)
    (h2 : i ≤ (l.length : Int) + (r.length : Int)) :
    TLA.listNth (l ++ r) i = TLA.listNth r (i - (l.length : Int)) :=
  TLA.listLawful.nth_concat_right l r i h1 h2

theorem old_agree_tlog {α : Type} [Inhabited α] (term : α → Int) (tl : Int → List α)
    (old ents : List α) (T prev fn : Int)
    (hlm : ∀ K J : Int, 1 ≤ J → J ≤ K → K ≤ (old.length : Int) →
      K ≤ ((tl (term (TLA.listNth old K))).length : Int) ∧
        TLA.listNth (tl (term (TLA.listNth old K))) J = TLA.listNth old J)
    (htm : ∀ T' K J : Int, 1 ≤ J → J ≤ K → K ≤ ((tl T').length : Int) →
      K ≤ ((tl (term (TLA.listNth (tl T') K))).length : Int) ∧
        TLA.listNth (tl (term (TLA.listNth (tl T') K))) J = TLA.listNth (tl T') J)
    (hprevc : prev = 0 ∨ (1 ≤ prev ∧ prev ≤ (old.length : Int) ∧ prev ≤ ((tl T).length : Int) ∧
      term (TLA.listNth old prev) = term (TLA.listNth (tl T) prev)))
    (hfn1 : 1 ≤ fn) (hfn2 : fn ≤ (ents.length : Int) + 1)
    (hbefore : ∀ j : Int, 1 ≤ j → j < fn → prev + j ≤ (old.length : Int) ∧
      term (TLA.listNth old (prev + j)) = term (TLA.listNth ents j))
    (hents : ∀ J : Int, 1 ≤ J → J ≤ (ents.length : Int) → prev + J ≤ ((tl T).length : Int) ∧
      TLA.listNth (tl T) (prev + J) = TLA.listNth ents J) :
    ∀ k : Int, 1 ≤ k → k ≤ prev + fn - 1 →
      k ≤ ((tl T).length : Int) ∧ TLA.listNth old k = TLA.listNth (tl T) k := by
  intro k hk1 hk2
  have hK : prev + fn - 1 ≤ (old.length : Int) ∧ prev + fn - 1 ≤ ((tl T).length : Int) ∧
      term (TLA.listNth old (prev + fn - 1)) = term (TLA.listNth (tl T) (prev + fn - 1)) := by
    by_cases h : fn = 1
    · subst h
      rcases hprevc with h0 | ⟨h1, h2, h3, h4⟩
      · omega
      · rw [show prev + 1 - 1 = prev by omega]; exact ⟨h2, h3, h4⟩
    · have hb := hbefore (fn - 1) (by omega) (by omega)
      have he := hents (fn - 1) (by omega) (by omega)
      rw [show prev + (fn - 1) = prev + fn - 1 by omega] at hb he
      exact ⟨hb.1, he.1, by rw [hb.2, he.2]⟩
  obtain ⟨hK1, hK2, hK3⟩ := hK
  have a := hlm (prev + fn - 1) k hk1 hk2 hK1
  have b := htm T (prev + fn - 1) k hk1 hk2 hK2
  rw [hK3] at a
  exact ⟨by omega, by rw [← a.2, b.2]⟩

theorem merge_facts {α : Type} [Inhabited α] (term : α → Int)
    (old ents R : List α) (prev fn : Int)
    {d1 : Decidable (ents = [])} {d2 : Decidable (fn = (ents.length : Int) + 1)}
    (hprev : 0 ≤ prev) (hfn1 : 1 ≤ fn) (hfn2 : fn ≤ (ents.length : Int) + 1)
    (hbefore : ∀ j : Int, 1 ≤ j → j < fn → prev + j ≤ (old.length : Int) ∧
      term (TLA.listNth old (prev + j)) = term (TLA.listNth ents j))
    (hmis : fn ≤ (ents.length : Int) → (old.length : Int) < prev + fn ∨
      term (TLA.listNth old (prev + fn)) ≠ term (TLA.listNth ents fn))
    (hprevlen : prev ≤ (old.length : Int))
    (hents : ∀ J : Int, 1 ≤ J → J ≤ (ents.length : Int) → prev + J ≤ (R.length : Int) ∧
      TLA.listNth R (prev + J) = TLA.listNth ents J)
    (hold : ∀ k : Int, 1 ≤ k → k ≤ prev + fn - 1 → k ≤ (R.length : Int) ∧ TLA.listNth old k = TLA.listNth R k)
    (nl : List α)
    (hnl : @ite _ (ents = []) d1 old (@ite _ (fn = (ents.length : Int) + 1) d2 old
        (TLA.listSubSeq old 1 (prev + fn - 1) ++ TLA.listSubSeq ents fn (ents.length : Int))) = nl) :
    prev + (ents.length : Int) ≤ (nl.length : Int) ∧
    (∀ k : Int, 1 ≤ k → k ≤ prev + (ents.length : Int) →
      k ≤ (R.length : Int) ∧ TLA.listNth nl k = TLA.listNth R k) ∧
    (nl = old ∨ (nl.length : Int) = prev + (ents.length : Int)) ∧
    (∀ C : List α, (C.length : Int) ≤ (old.length : Int) →
      (∀ k : Int, 1 ≤ k → k ≤ (C.length : Int) → TLA.listNth old k = TLA.listNth C k ∧
        k ≤ (R.length : Int) ∧ TLA.listNth R k = TLA.listNth C k) →
      (C.length : Int) ≤ (nl.length : Int) ∧
        ∀ k : Int, 1 ≤ k → k ≤ (C.length : Int) → TLA.listNth nl k = TLA.listNth C k) := by
  have hplen : prev + fn - 1 ≤ (old.length : Int) := by
    by_cases h : fn = 1
    · omega
    · have := (hbefore (fn - 1) (by omega) (by omega)).1; omega
  by_cases he : ents = []
  · rw [if_pos he] at hnl
    subst hnl
    have hl : (ents.length : Int) = 0 := by simp [he]
    refine ⟨by omega, ?_, Or.inl rfl, ?_⟩
    · intro k h1 h2; exact hold k h1 (by omega)
    · intro C hC hCk; exact ⟨hC, fun k h1 h2 => (hCk k h1 h2).1⟩
  rw [if_neg he] at hnl
  by_cases hf : fn = (ents.length : Int) + 1
  · rw [if_pos hf] at hnl
    subst hnl
    refine ⟨by omega, ?_, Or.inl rfl, ?_⟩
    · intro k h1 h2; exact hold k h1 (by omega)
    · intro C hC hCk; exact ⟨hC, fun k h1 h2 => (hCk k h1 h2).1⟩
  rw [if_neg hf] at hnl
  subst hnl
  have hfle : fn ≤ (ents.length : Int) := by omega
  have hA : ((TLA.listSubSeq old 1 (prev + fn - 1)).length : Int) = prev + fn - 1 :=
    by have := ml_len_subSeq old 1 (prev + fn - 1) (by omega); omega
  have hB : ((TLA.listSubSeq ents fn (ents.length : Int)).length : Int) = ents.length - fn + 1 :=
    ml_len_subSeq _ _ _ (by omega)
  have hlen : (((TLA.listSubSeq old 1 (prev + fn - 1)) ++
      TLA.listSubSeq ents fn (ents.length : Int)).length : Int) = prev + ents.length := by
    rw [List.length_append]; push_cast; omega
  have hleft : ∀ k : Int, 1 ≤ k → k ≤ prev + fn - 1 →
      TLA.listNth ((TLA.listSubSeq old 1 (prev + fn - 1)) ++
        TLA.listSubSeq ents fn (ents.length : Int)) k = TLA.listNth old k := by
    intro k h1 h2
    rw [ml_nth_append_left _ _ k h1 (by omega), ml_nth_subSeq _ _ _ k h1 (by omega)]
    congr 1; omega
  have hright : ∀ k : Int, prev + fn ≤ k → k ≤ prev + ents.length →
      TLA.listNth ((TLA.listSubSeq old 1 (prev + fn - 1)) ++
        TLA.listSubSeq ents fn (ents.length : Int)) k = TLA.listNth ents (k - prev) := by
    intro k h1 h2
    rw [ml_nth_append_right _ _ k (by omega) (by omega), hA,
      ml_nth_subSeq _ _ _ _ (by omega) (by omega)]
    congr 1; omega
  refine ⟨by omega, ?_, Or.inr hlen, ?_⟩
  · intro k h1 h2
    by_cases hk : k ≤ prev + fn - 1
    · rw [hleft k h1 hk]; exact hold k h1 hk
    · have := hents (k - prev) (by omega) (by omega)
      rw [show prev + (k - prev) = k by omega] at this
      rw [hright k (by omega) h2]; exact ⟨this.1, this.2.symm⟩
  · intro C hC hCk
    have hlt : (C.length : Int) ≤ prev + fn - 1 := by
      by_contra hcon
      have h1 := hCk (prev + fn) (by omega) (by omega)
      have h2 := hents fn hfn1 hfle
      rcases hmis hfle with h | h
      · omega
      · apply h; rw [h1.1, ← h1.2.2, h2.2]
    refine ⟨by omega, ?_⟩
    intro k h1 h2
    rw [hleft k h1 (by omega)]; exact (hCk k h1 h2).1
end

-- lemma module MergeHelpers
section
theorem ml_subSeq1 {α : Type} [Inhabited α] (l : List α) (n J : Int) (h1 : 1 ≤ J)
    (h2 : J ≤ ((TLA.listSubSeq l 1 n).length : Int)) :
    J ≤ n ∧ TLA.listNth (TLA.listSubSeq l 1 n) J = TLA.listNth l J := by
  have hl : ((TLA.listSubSeq l 1 n).length : Int) = (n - 1 + 1).toNat := by
    simp only [TLA.listSubSeq, List.length_map, List.length_range]
  have hJ : J ≤ n := by omega
  refine ⟨hJ, ?_⟩
  rw [ml_nth_subSeq l 1 n J h1 (by omega)]
  congr 1; omega

theorem ml_len_subSeq1 {α : Type} [Inhabited α] (l : List α) (n : Int) (h : 0 ≤ n) :
    ((TLA.listSubSeq l 1 n).length : Int) = n := by
  have := ml_len_subSeq l 1 n (by omega); omega

theorem ml_minI (a b : Int) : minI a b ≤ a ∧ minI a b ≤ b ∧ (minI a b = a ∨ minI a b = b) := by
  unfold minI; split <;> omega

theorem ml_maxI (a b : Int) : a ≤ maxI a b ∧ b ≤ maxI a b ∧ (maxI a b = a ∨ maxI a b = b) := by
  unfold maxI; split <;> omega
end

-- lemma module QuorumLemmas
section
theorem quorum_overlap_same {α : Type} [DecidableEq α] (P Q1 Q2 : Finset α)
    (h1 : ((Q1 ∩ P).card : ℤ) * 2 > (P.card : ℤ))
    (h2 : ((Q2 ∩ P).card : ℤ) * 2 > (P.card : ℤ)) :
    ∃ x, x ∈ Q1 ∧ x ∈ Q2 ∧ x ∈ P := by
  by_contra hne
  push_neg at hne
  have hdisj : Disjoint (Q1 ∩ P) (Q2 ∩ P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne x (Finset.mem_inter.1 hx1).1 (Finset.mem_inter.1 hx2).1 (Finset.mem_inter.1 hx1).2
  have hsub : (Q1 ∩ P) ∪ (Q2 ∩ P) ⊆ P := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_inter.1 h).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  omega

theorem quorum_overlap_insert {α : Type} [DecidableEq α] (P Q1 Q2 : Finset α) (x : α)
    (hx : x ∉ P)
    (h1 : ((Q1 ∩ P).card : ℤ) * 2 > (P.card : ℤ))
    (h2 : ((Q2 ∩ insert x P).card : ℤ) * 2 > ((insert x P).card : ℤ)) :
    ∃ y, y ∈ Q1 ∧ y ∈ Q2 := by
  by_contra hne
  push_neg at hne
  have hdisj : Disjoint (Q1 ∩ P) (Q2 ∩ insert x P) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne y (Finset.mem_inter.1 hy1).1 (Finset.mem_inter.1 hy2).1
  have hsub : (Q1 ∩ P) ∪ (Q2 ∩ insert x P) ⊆ insert x P := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.1 h).2
    · exact (Finset.mem_inter.1 h).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx] at hc
  rw [Finset.card_insert_of_notMem hx] at h2
  omega

theorem quorum_overlap_erase {α : Type} [DecidableEq α] (P Q1 Q2 : Finset α) (x : α)
    (hx : x ∈ P)
    (h1 : ((Q1 ∩ P).card : ℤ) * 2 > (P.card : ℤ))
    (h2 : ((Q2 ∩ P.erase x).card : ℤ) * 2 > ((P.erase x).card : ℤ)) :
    ∃ y, y ∈ Q1 ∧ y ∈ Q2 := by
  by_contra hne
  push_neg at hne
  have hdisj : Disjoint (Q1 ∩ P) (Q2 ∩ P.erase x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne y (Finset.mem_inter.1 hy1).1 (Finset.mem_inter.1 hy2).1
  have hsub : (Q1 ∩ P) ∪ (Q2 ∩ P.erase x) ⊆ P := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact (Finset.mem_inter.1 h).2
    · exact Finset.mem_of_mem_erase (Finset.mem_inter.1 h).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  rw [Finset.card_erase_of_mem hx] at h2
  have : 1 ≤ P.card := Finset.card_pos.2 ⟨x, hx⟩
  omega
end

-- lemma module ConfigIdxLemmas
section
theorem lci_nonneg {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (s : List α) (b : Int) : 0 ≤ lci s b := by
  by_cases h : lci s b = 0
  · omega
  · have := (hm s b h).1.1
    omega

theorem lci_le_bound {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (s : List α) (b : Int) (h : lci s b ≠ 0) : lci s b ≤ b :=
  (hm s b h).2

theorem lci_congr {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (hg : ∀ (s : List α) (b k : Int),
      (1 ≤ k ∧ k ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s k) = cfg) → k ≤ b → k ≤ lci s b)
    (s1 s2 : List α) (n b : Int)
    (hl1 : n ≤ TLA.TSeq.len s1) (hl2 : n ≤ TLA.TSeq.len s2)
    (hagree : ∀ k : Int, 1 ≤ k → k ≤ n → TLA.TSeq.nth s1 k = TLA.TSeq.nth s2 k)
    (hb : b ≤ n) : lci s1 b = lci s2 b := by
  have n1 := lci_nonneg kind cfg lci hm s1 b
  have n2 := lci_nonneg kind cfg lci hm s2 b
  have d1 : lci s1 b ≤ lci s2 b := by
    by_cases h : lci s1 b = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s1 b h
      apply hg s2 b _ ⟨a1, by omega, ?_⟩ a4
      rw [← hagree _ a1 (by omega)]; exact a3
  have d2 : lci s2 b ≤ lci s1 b := by
    by_cases h : lci s2 b = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s2 b h
      apply hg s1 b _ ⟨a1, by omega, ?_⟩ a4
      rw [hagree _ a1 (by omega)]; exact a3
  omega

theorem lci_append_value {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (hg : ∀ (s : List α) (b k : Int),
      (1 ≤ k ∧ k ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s k) = cfg) → k ≤ b → k ≤ lci s b)
    (s : List α) (e : α) (he : kind e ≠ cfg) :
    lci (s ++ [e]) (TLA.TSeq.len s + 1) = lci s (TLA.TSeq.len s) := by
  have nth_lt : ∀ k : Int, 1 ≤ k → k ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (s ++ [e]) k = TLA.TSeq.nth s k :=
    fun k h1 h2 => TLA.listLawful.nth_append_lt s e k h1 h2
  have nth_last : TLA.TSeq.nth (s ++ [e]) (TLA.TSeq.len s + 1) = e :=
    TLA.listLawful.nth_append_last s e
  have len_app : TLA.TSeq.len (s ++ [e]) = TLA.TSeq.len s + 1 :=
    TLA.listLawful.len_append s e
  have n1 := lci_nonneg kind cfg lci hm s (TLA.TSeq.len s)
  have n2 := lci_nonneg kind cfg lci hm (s ++ [e]) (TLA.TSeq.len s + 1)
  have d1 : lci s (TLA.TSeq.len s) ≤ lci (s ++ [e]) (TLA.TSeq.len s + 1) := by
    by_cases h : lci s (TLA.TSeq.len s) = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s _ h
      apply hg (s ++ [e]) _ _ ⟨a1, by omega, ?_⟩ (by omega)
      rw [nth_lt _ a1 a2]; exact a3
  have d2 : lci (s ++ [e]) (TLA.TSeq.len s + 1) ≤ lci s (TLA.TSeq.len s) := by
    by_cases h : lci (s ++ [e]) (TLA.TSeq.len s + 1) = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm (s ++ [e]) _ h
      have hne : lci (s ++ [e]) (TLA.TSeq.len s + 1) ≠ TLA.TSeq.len s + 1 := by
        intro heq
        rw [heq, nth_last] at a3
        exact he a3
      have hle : lci (s ++ [e]) (TLA.TSeq.len s + 1) ≤ TLA.TSeq.len s := by omega
      apply hg s _ _ ⟨a1, hle, ?_⟩ hle
      rw [← nth_lt _ a1 hle]; exact a3
  omega

theorem lci_append_config {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (hg : ∀ (s : List α) (b k : Int),
      (1 ≤ k ∧ k ≤ TLA.TSeq.len s ∧ kind (TLA.TSeq.nth s k) = cfg) → k ≤ b → k ≤ lci s b)
    (s : List α) (e : α) (he : kind e = cfg) :
    lci (s ++ [e]) (TLA.TSeq.len s + 1) = TLA.TSeq.len s + 1 := by
  have nth_last : TLA.TSeq.nth (s ++ [e]) (TLA.TSeq.len s + 1) = e :=
    TLA.listLawful.nth_append_last s e
  have len_app : TLA.TSeq.len (s ++ [e]) = TLA.TSeq.len s + 1 :=
    TLA.listLawful.len_append s e
  have hlen := TLA.listLawful.len_nonneg s
  have d1 : TLA.TSeq.len s + 1 ≤ lci (s ++ [e]) (TLA.TSeq.len s + 1) :=
    hg (s ++ [e]) _ _ ⟨by omega, by omega, by rw [nth_last]; exact he⟩ (le_refl _)
  have h0 : lci (s ++ [e]) (TLA.TSeq.len s + 1) ≠ 0 := by omega
  have d2 := (hm (s ++ [e]) _ h0).2
  omega
end

-- lemma module FrameLemmas
section
theorem frame_nth_append {α : Type} [Inhabited α] (s : List α) (e : α) (k : Int)
    (h1 : 1 ≤ k) (h2 : k ≤ (s.length : Int)) : listNth (s ++ [e]) k = listNth s k :=
  TLA.listLawful.nth_append_lt s e k h1 h2

theorem frame_nth_append_last {α : Type} [Inhabited α] (s : List α) (e : α) :
    listNth (s ++ [e]) ((s.length : Int) + 1) = e :=
  TLA.listLawful.nth_append_last s e

theorem frame_len_append {α : Type} (s : List α) (e : α) :
    ((s ++ [e]).length : Int) = (s.length : Int) + 1 := by
  simp
end

-- lemma module DeepLineage
section
theorem deep_lci_nonneg {E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (lci : List E → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (s : List E) (b : ℤ) : 0 ≤ lci s b := by
  by_cases h : lci s b = 0
  · omega
  · have := (hm s b h).1.1
    omega

theorem deep_lci_congr {E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (lci : List E → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (s1 s2 : List E) (n b : ℤ) (hl1 : n ≤ (s1.length : ℤ)) (hl2 : n ≤ (s2.length : ℤ))
    (hagree : ∀ k : ℤ, 1 ≤ k → k ≤ n → listNth s1 k = listNth s2 k) (hb : b ≤ n) :
    lci s1 b = lci s2 b := by
  have n1 := deep_lci_nonneg kind cfgK lci hm s1 b
  have n2 := deep_lci_nonneg kind cfgK lci hm s2 b
  have d1 : lci s1 b ≤ lci s2 b := by
    by_cases h : lci s1 b = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s1 b h
      refine hg s2 b _ a1 (by omega) ?_ a4
      rw [← hagree _ a1 (by omega)]
      exact a3
  have d2 : lci s2 b ≤ lci s1 b := by
    by_cases h : lci s2 b = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s2 b h
      refine hg s1 b _ a1 (by omega) ?_ a4
      rw [hagree _ a1 (by omega)]
      exact a3
  omega

theorem deep_cfg_congr {S E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (conf : E → Finset S)
    (allS : Finset S) (lci : List E → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (s1 s2 : List E) (n b : ℤ) (hl1 : n ≤ (s1.length : ℤ)) (hl2 : n ≤ (s2.length : ℤ))
    (hagree : ∀ k : ℤ, 1 ≤ k → k ≤ n → listNth s1 k = listNth s2 k) (hb : b ≤ n) :
    (if lci s1 b = 0 then allS else conf (listNth s1 (lci s1 b))) =
      (if lci s2 b = 0 then allS else conf (listNth s2 (lci s2 b))) := by
  have hc := deep_lci_congr kind cfgK lci hm hg s1 s2 n b hl1 hl2 hagree hb
  rw [← hc]
  by_cases h : lci s1 b = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm s1 b h
    rw [hagree _ a1 (by omega)]

theorem deep_lci_gap {E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (lci : List E → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (l : List E) (m b : ℤ) (hmb : m ≤ b)
    (gap : ∀ k : ℤ, m < k → k ≤ b → 1 ≤ k → k ≤ (l.length : ℤ) → kind (listNth l k) = cfgK → False) :
    lci l b = lci l m := by
  have n1 := deep_lci_nonneg kind cfgK lci hm l b
  have n2 := deep_lci_nonneg kind cfgK lci hm l m
  have d1 : lci l m ≤ lci l b := by
    by_cases h : lci l m = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm l m h
      exact hg l b _ a1 a2 a3 (by omega)
  have d2 : lci l b ≤ lci l m := by
    by_cases h : lci l b = 0
    · omega
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm l b h
      by_cases hk : m < lci l b
      · exact (gap _ hk a4 a1 a2 a3).elim
      · exact hg l m _ a1 a2 a3 (by omega)
  omega

theorem deep_lci_self {E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (lci : List E → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (l : List E) (y : ℤ) (h1 : 1 ≤ y) (h2 : y ≤ (l.length : ℤ)) (h3 : kind (listNth l y) = cfgK) :
    lci l y = y := by
  have d1 := hg l y y h1 h2 h3 le_rfl
  have hne : ¬ lci l y = 0 := by omega
  have := (hm l y hne).2
  omega

theorem deep_first_cfg {E Kd : Type} [Inhabited E] (kind : E → Kd) (cfgK : Kd) (l : List E) (m n : ℤ)
    (h : ∃ k : ℤ, m < k ∧ k ≤ n ∧ 1 ≤ k ∧ k ≤ (l.length : ℤ) ∧ kind (listNth l k) = cfgK) :
    ∃ y : ℤ, m < y ∧ y ≤ n ∧ 1 ≤ y ∧ y ≤ (l.length : ℤ) ∧ kind (listNth l y) = cfgK ∧
      ∀ k : ℤ, m < k → k ≤ y - 1 → 1 ≤ k → k ≤ (l.length : ℤ) → kind (listNth l k) = cfgK → False := by
  classical
  have hex : ∃ j : ℕ, (m + 1 + (j : ℤ)) ≤ n ∧ 1 ≤ m + 1 + (j : ℤ) ∧ m + 1 + (j : ℤ) ≤ (l.length : ℤ) ∧
      kind (listNth l (m + 1 + (j : ℤ))) = cfgK := by
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := h
    refine ⟨(k - m - 1).toNat, ?_⟩
    have e : m + 1 + ((k - m - 1).toNat : ℤ) = k := by omega
    rw [e]
    exact ⟨hk2, hk3, hk4, hk5⟩
  have hs := Nat.find_spec hex
  refine ⟨m + 1 + (Nat.find hex : ℤ), by omega, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
  intro k hk1 hk2 hk3 hk4 hk5
  have hlt : (k - m - 1).toNat < Nat.find hex := by omega
  apply Nat.find_min hex hlt
  have e : m + 1 + ((k - m - 1).toNat : ℤ) = k := by omega
  rw [e]
  exact ⟨by omega, hk3, hk4, hk5⟩

theorem deep_mono {E : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (l : List E) (nl : ℤ)
    (hT : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ nl →
      K ≤ ((tlog (term (listNth l K))).length : ℤ) ∧ listNth (tlog (term (listNth l K))) J = listNth l J)
    (X K : ℤ) (h1 : 1 ≤ X) (h2 : X ≤ K) (h3 : K ≤ nl) :
    term (listNth l X) ≤ term (listNth l K) := by
  obtain ⟨hl, he⟩ := hT K X h1 h2 h3
  have := htle (term (listNth l K)) X h1 (by omega)
  rw [he] at this
  exact this

theorem deep_same_term {E : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (a : List E) (na : ℤ)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ na →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (b : List E) (nb : ℤ)
    (hTb : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ nb →
      K ≤ ((tlog (term (listNth b K))).length : ℤ) ∧ listNth (tlog (term (listNth b K))) J = listNth b J)
    (ya yb : ℤ) (h1a : 1 ≤ ya) (h2a : ya ≤ na) (h1b : 1 ≤ yb) (h2b : yb ≤ nb)
    (heq : term (listNth a ya) = term (listNth b yb)) :
    ∀ X : ℤ, 1 ≤ X → X ≤ ya → X ≤ yb → listNth a X = listNth b X := by
  intro X h1 h2 h3
  have ea := (hTa ya X h1 h2 h2a).2
  have eb := (hTb yb X h1 h3 h2b).2
  rw [heq] at ea
  rw [← ea, ← eb]

theorem deep_seal_in {E Kd : Type} [Inhabited E] (term : E → ℤ) (kind : E → Kd) (cfgK : Kd)
    (lci : List E → ℤ → ℤ) (tlog : ℤ → List E) (P : ℤ → ℤ → ℤ → Prop)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (hseal : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      term (listNth (tlog T) K) = T →
      ∃ n : ℤ, lci (tlog T) (K - 1) ≤ n ∧ n < K ∧ 1 ≤ n ∧ term (listNth (tlog T) n) = T ∧ P T K n)
    (l : List E) (nl : ℤ) (hnl : nl ≤ (l.length : ℤ))
    (hT : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ nl →
      K ≤ ((tlog (term (listNth l K))).length : ℤ) ∧ listNth (tlog (term (listNth l K))) J = listNth l J)
    (y : ℤ) (hy1 : 1 ≤ y) (hy2 : y ≤ nl) (hy3 : kind (listNth l y) = cfgK) :
    ∃ n : ℤ, lci l (y - 1) ≤ n ∧ n < y ∧ 1 ≤ n ∧ term (listNth l n) = term (listNth l y) ∧
      P (term (listNth l y)) y n ∧
      (∀ X : ℤ, 1 ≤ X → X ≤ y → listNth l X = listNth (tlog (term (listNth l y))) X) ∧
      y ≤ ((tlog (term (listNth l y))).length : ℤ) := by
  have hy := hT y y hy1 le_rfl hy2
  have hag : ∀ X : ℤ, 1 ≤ X → X ≤ y → listNth l X = listNth (tlog (term (listNth l y))) X :=
    fun X hX1 hX2 => ((hT y X hX1 hX2 hy2).2).symm
  obtain ⟨n, hn1, hn2, hn3, hn4, hP⟩ :=
    hseal (term (listNth l y)) y hy1 hy.1 (by rw [hy.2]; exact hy3) (by rw [hy.2])
  have hc : lci (tlog (term (listNth l y))) (y - 1) = lci l (y - 1) :=
    deep_lci_congr kind cfgK lci hm hg _ _ y (y - 1) hy.1 (by omega)
      (fun k hk1 hk2 => (hag k hk1 hk2).symm) (by omega)
  refine ⟨n, by omega, hn2, hn3, ?_, hP, hag, hy.1⟩
  rw [hag n hn3 (by omega)]
  exact hn4

theorem deep_adj_in {S E Kd : Type} [DecidableEq S] [Inhabited E] (term : E → ℤ) (kind : E → Kd) (cfgK : Kd)
    (conf : E → Finset S) (allS : Finset S) (lci : List E → ℤ → ℤ) (tlog : ℤ → List E)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (hadj : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      ∃ X, (X ∉ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            insert X (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))) ∨
        (X ∈ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).erase X))
    (l : List E) (nl : ℤ) (hnl : nl ≤ (l.length : ℤ))
    (hT : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ nl →
      K ≤ ((tlog (term (listNth l K))).length : ℤ) ∧ listNth (tlog (term (listNth l K))) J = listNth l J)
    (m y : ℤ) (hm0 : 0 ≤ m) (hmy : m < y) (hy2 : y ≤ nl) (hy3 : kind (listNth l y) = cfgK)
    (gap : ∀ k : ℤ, m < k → k ≤ y - 1 → 1 ≤ k → k ≤ (l.length : ℤ) → kind (listNth l k) = cfgK → False) :
    ∃ X, (X ∉ (if lci l m = 0 then allS else conf (listNth l (lci l m))) ∧
          conf (listNth l y) = insert X (if lci l m = 0 then allS else conf (listNth l (lci l m)))) ∨
        (X ∈ (if lci l m = 0 then allS else conf (listNth l (lci l m))) ∧
          conf (listNth l y) = (if lci l m = 0 then allS else conf (listNth l (lci l m))).erase X) := by
  have hy1 : 1 ≤ y := by omega
  have hy := hT y y hy1 le_rfl hy2
  have hag : ∀ X : ℤ, 1 ≤ X → X ≤ y → listNth (tlog (term (listNth l y))) X = listNth l X :=
    fun X hX1 hX2 => (hT y X hX1 hX2 hy2).2
  obtain ⟨X, hX⟩ := hadj (term (listNth l y)) y hy1 hy.1 (by rw [hy.2]; exact hy3)
  have hc := deep_cfg_congr kind cfgK conf allS lci hm hg (tlog (term (listNth l y))) l y (y - 1)
    hy.1 (by omega) hag (by omega)
  have hgap := deep_lci_gap kind cfgK lci hm hg l m (y - 1) (by omega) gap
  rw [hc, hgap, hy.2] at hX
  exact ⟨X, hX⟩

theorem deep_adj_overlap {S : Type} [DecidableEq S] (P C : Finset S)
    (h : ∃ X, (X ∉ P ∧ C = insert X P) ∨ (X ∈ P ∧ C = P.erase X)) :
    (∀ Q1 Q2 : Finset S, ((Q1 ∩ P).card : ℤ) * 2 > (P.card : ℤ) → ((Q2 ∩ C).card : ℤ) * 2 > (C.card : ℤ) →
      ∃ x, x ∈ Q1 ∧ x ∈ Q2) ∧
    (∀ Q1 Q2 : Finset S, ((Q1 ∩ C).card : ℤ) * 2 > (C.card : ℤ) → ((Q2 ∩ P).card : ℤ) * 2 > (P.card : ℤ) →
      ∃ x, x ∈ Q1 ∧ x ∈ Q2) := by
  obtain ⟨X, ⟨hX, hC⟩ | ⟨hX, hC⟩⟩ := h
  · subst hC
    refine ⟨fun Q1 Q2 h1 h2 => quorum_overlap_insert P Q1 Q2 X hX h1 h2, fun Q1 Q2 h1 h2 => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := quorum_overlap_insert P Q2 Q1 X hX h2 h1
    exact ⟨y, hy2, hy1⟩
  · subst hC
    refine ⟨fun Q1 Q2 h1 h2 => quorum_overlap_erase P Q1 Q2 X hX h1 h2, fun Q1 Q2 h1 h2 => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := quorum_overlap_erase P Q2 Q1 X hX h2 h1
    exact ⟨y, hy2, hy1⟩

theorem deep_max_prefix {E : Type} [Inhabited E] (a b : List E) (B : ℤ) (hB : 0 ≤ B) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ B ∧ (∀ X : ℤ, 1 ≤ X → X ≤ m → listNth a X = listNth b X) ∧
      ∀ n : ℤ, m < n → n ≤ B → (∀ X : ℤ, 1 ≤ X → X ≤ n → listNth a X = listNth b X) → False := by
  classical
  have h0 : (fun k : ℕ => ∀ X : ℤ, 1 ≤ X → X ≤ (k : ℤ) → listNth a X = listNth b X) 0 := by
    intro X h1 h2
    omega
  refine ⟨(Nat.findGreatest (fun k : ℕ => ∀ X : ℤ, 1 ≤ X → X ≤ (k : ℤ) → listNth a X = listNth b X) B.toNat : ℤ),
    by omega, ?_, ?_, ?_⟩
  · have := Nat.findGreatest_le (P := fun k : ℕ => ∀ X : ℤ, 1 ≤ X → X ≤ (k : ℤ) → listNth a X = listNth b X)
      B.toNat
    omega
  · exact Nat.findGreatest_spec
      (P := fun k : ℕ => ∀ X : ℤ, 1 ≤ X → X ≤ (k : ℤ) → listNth a X = listNth b X) (Nat.zero_le _) h0
  · intro n h1 h2 h3
    have := Nat.findGreatest_is_greatest
      (P := fun k : ℕ => ∀ X : ℤ, 1 ≤ X → X ≤ (k : ℤ) → listNth a X = listNth b X) (n := B.toNat) (k := n.toNat)
      (by omega) (by omega)
    apply this
    intro X hX1 hX2
    exact h3 X hX1 (by omega)
end

-- lemma module DeepLineageMain
section
theorem deep_lineage {S E Kd : Type} [DecidableEq S] [Inhabited E]
    (term : E → ℤ) (kind : E → Kd) (cfgK : Kd) (conf : E → Finset S) (allS : Finset S)
    (lci : List E → ℤ → ℤ) (tlog : ℤ → List E) (P : ℤ → ℤ → ℤ → Prop)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (hadj : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      ∃ X, (X ∉ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            insert X (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))) ∨
        (X ∈ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).erase X))
    (hseal : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      term (listNth (tlog T) K) = T →
      ∃ n : ℤ, lci (tlog T) (K - 1) ≤ n ∧ n < K ∧ 1 ≤ n ∧ term (listNth (tlog T) n) = T ∧ P T K n)
    (a b : List E) (na nb : ℤ) (hna : na ≤ (a.length : ℤ)) (hnb : nb ≤ (b.length : ℤ))
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ na →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (hTb : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ nb →
      K ≤ ((tlog (term (listNth b K))).length : ℤ) ∧ listNth (tlog (term (listNth b K))) J = listNth b J)
    (m : ℤ) (hm0 : 0 ≤ m) (hma : m ≤ na) (hmb : m ≤ nb)
    (hagree : ∀ X : ℤ, 1 ≤ X → X ≤ m → listNth a X = listNth b X)
    (hmax : ∀ n : ℤ, m < n → n ≤ na → n ≤ nb → (∀ X : ℤ, 1 ≤ X → X ≤ n → listNth a X = listNth b X) → False)
    (hCA : ∀ y n : ℤ, m < y → y ≤ nb → kind (listNth b y) = cfgK → n < y → 1 ≤ n →
      P (term (listNth b y)) y n →
      (∀ Q1 Q2 : Finset S,
        ((Q1 ∩ (if lci a na = 0 then allS else conf (listNth a (lci a na)))).card : ℤ) * 2 >
          ((if lci a na = 0 then allS else conf (listNth a (lci a na))).card : ℤ) →
        ((Q2 ∩ (if lci (tlog (term (listNth b y))) (y - 1) = 0 then allS
            else conf (listNth (tlog (term (listNth b y))) (lci (tlog (term (listNth b y))) (y - 1))))).card : ℤ) * 2 >
          ((if lci (tlog (term (listNth b y))) (y - 1) = 0 then allS
            else conf (listNth (tlog (term (listNth b y))) (lci (tlog (term (listNth b y))) (y - 1)))).card : ℤ) →
        ∃ x, x ∈ Q1 ∧ x ∈ Q2) →
      n ≤ na ∧ ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth a X = listNth (tlog (term (listNth b y))) X)
    (hCB : ∀ y n : ℤ, m < y → y ≤ na → kind (listNth a y) = cfgK → n < y → 1 ≤ n →
      P (term (listNth a y)) y n →
      n ≤ nb ∧ ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth b X = listNth (tlog (term (listNth a y))) X)
    (Q1 Q2 : Finset S)
    (hq1 : ((Q1 ∩ (if lci a na = 0 then allS else conf (listNth a (lci a na)))).card : ℤ) * 2 >
      ((if lci a na = 0 then allS else conf (listNth a (lci a na))).card : ℤ))
    (hq2 : ((Q2 ∩ (if lci b nb = 0 then allS else conf (listNth b (lci b nb)))).card : ℤ) * 2 >
      ((if lci b nb = 0 then allS else conf (listNth b (lci b nb))).card : ℤ)) :
    ∃ x, x ∈ Q1 ∧ x ∈ Q2 := by
  have hAm := deep_cfg_congr kind cfgK conf allS lci hm hg a b m m (by omega) (by omega) hagree le_rfl
  by_cases hya : ∃ k : ℤ, m < k ∧ k ≤ na ∧ 1 ≤ k ∧ k ≤ (a.length : ℤ) ∧ kind (listNth a k) = cfgK
  · obtain ⟨ya, hya1, hya2, hya3, hya4, hya5, gapA⟩ := deep_first_cfg kind cfgK a m na hya
    by_cases hza : ∃ k : ℤ, ya < k ∧ k ≤ na ∧ 1 ≤ k ∧ k ≤ (a.length : ℤ) ∧ kind (listNth a k) = cfgK
    · obtain ⟨za, hza1, hza2, hza3, hza4, hza5, -⟩ := deep_first_cfg kind cfgK a ya na hza
      obtain ⟨n, hn1, hn2, hn3, -, hP, hag, -⟩ :=
        deep_seal_in term kind cfgK lci tlog P hm hg hseal a na hna hTa za hza3 hza2 hza5
      have hge : ya ≤ lci a (za - 1) := hg a (za - 1) ya hya3 hya4 hya5 (by omega)
      obtain ⟨hnb', hbag⟩ := hCB za n (by omega) hza2 hza5 hn2 hn3 hP
      exact (hmax n (by omega) (by omega) hnb'
        (fun X h1 h2 => by rw [hag X h1 (by omega), hbag X h1 h2])).elim
    · have gapA2 : ∀ k : ℤ, ya < k → k ≤ na → 1 ≤ k → k ≤ (a.length : ℤ) → kind (listNth a k) = cfgK → False :=
        fun k h1 h2 h3 h4 h5 => hza ⟨k, h1, h2, h3, h4, h5⟩
      have hlA : lci a na = ya := by
        rw [deep_lci_gap kind cfgK lci hm hg a ya na hya2 gapA2]
        exact deep_lci_self kind cfgK lci hm hg a ya hya3 hya4 hya5
      have hovA := deep_adj_overlap _ _
        (deep_adj_in term kind cfgK conf allS lci tlog hm hg hadj a na hna hTa m ya hm0 hya1 hya2 hya5 gapA)
      have hcfgA : (if lci a na = 0 then allS else conf (listNth a (lci a na))) = conf (listNth a ya) := by
        rw [hlA, if_neg (by omega)]
      rw [hcfgA] at hq1
      by_cases hyb : ∃ k : ℤ, m < k ∧ k ≤ nb ∧ 1 ≤ k ∧ k ≤ (b.length : ℤ) ∧ kind (listNth b k) = cfgK
      · obtain ⟨yb, hyb1, hyb2, hyb3, hyb4, hyb5, gapB⟩ := deep_first_cfg kind cfgK b m nb hyb
        rcases lt_trichotomy (term (listNth a ya)) (term (listNth b yb)) with hlt | heq | hgt
        · obtain ⟨n, hn1, hn2, hn3, hn4, hP, hag, hyl⟩ :=
            deep_seal_in term kind cfgK lci tlog P hm hg hseal b nb hnb hTb yb hyb3 hyb2 hyb5
          have hc1 := deep_cfg_congr kind cfgK conf allS lci hm hg (tlog (term (listNth b yb))) b yb (yb - 1)
            hyl (by omega) (fun k h1 h2 => (hag k h1 h2).symm) (by omega)
          have hgapb := deep_lci_gap kind cfgK lci hm hg b m (yb - 1) (by omega) gapB
          obtain ⟨hnA, haag⟩ := hCA yb n hyb1 hyb2 hyb5 hn2 hn3 hP (by
            intro R1 R2 hr1 hr2
            rw [hcfgA] at hr1
            rw [hc1, hgapb, ← hAm] at hr2
            exact hovA.2 R1 R2 hr1 hr2)
          have hnm : m < n := by
            by_contra hcon
            have e1 := haag n hn3 le_rfl
            have e2 := hag n hn3 (by omega)
            have hmo := deep_mono term tlog htle a na hTa n ya hn3 (by omega) hya2
            rw [e1, ← e2, hn4] at hmo
            omega
          exact (hmax n hnm hnA (by omega)
            (fun X h1 h2 => by rw [haag X h1 h2, hag X h1 (by omega)])).elim
        · have hst := deep_same_term term tlog a na hTa b nb hTb ya yb hya3 hya2 hyb3 hyb2 heq
          exact (hmax (min ya yb) (by omega) (by omega) (by omega)
            (fun X h1 h2 => hst X h1 (by omega) (by omega))).elim
        · obtain ⟨n, hn1, hn2, hn3, hn4, hP, hag, -⟩ :=
            deep_seal_in term kind cfgK lci tlog P hm hg hseal a na hna hTa ya hya3 hya2 hya5
          obtain ⟨hnB, hbag⟩ := hCB ya n hya1 hya2 hya5 hn2 hn3 hP
          have hnm : m < n := by
            by_contra hcon
            have e1 := hbag n hn3 le_rfl
            have e2 := hag n hn3 (by omega)
            have hmo := deep_mono term tlog htle b nb hTb n yb hn3 (by omega) hyb2
            rw [e1, ← e2, hn4] at hmo
            omega
          exact (hmax n hnm (by omega) hnB
            (fun X h1 h2 => by rw [hag X h1 (by omega), hbag X h1 h2])).elim
      · have gapB : ∀ k : ℤ, m < k → k ≤ nb → 1 ≤ k → k ≤ (b.length : ℤ) → kind (listNth b k) = cfgK → False :=
          fun k h1 h2 h3 h4 h5 => hyb ⟨k, h1, h2, h3, h4, h5⟩
        have hlB := deep_lci_gap kind cfgK lci hm hg b m nb hmb gapB
        rw [hlB, ← hAm] at hq2
        exact hovA.2 Q1 Q2 hq1 hq2
  · have gapA : ∀ k : ℤ, m < k → k ≤ na → 1 ≤ k → k ≤ (a.length : ℤ) → kind (listNth a k) = cfgK → False :=
      fun k h1 h2 h3 h4 h5 => hya ⟨k, h1, h2, h3, h4, h5⟩
    have hlA := deep_lci_gap kind cfgK lci hm hg a m na hma gapA
    rw [hlA, hAm] at hq1
    by_cases hyb : ∃ k : ℤ, m < k ∧ k ≤ nb ∧ 1 ≤ k ∧ k ≤ (b.length : ℤ) ∧ kind (listNth b k) = cfgK
    · obtain ⟨yb, hyb1, hyb2, hyb3, hyb4, hyb5, gapB⟩ := deep_first_cfg kind cfgK b m nb hyb
      have hovB := deep_adj_overlap _ _
        (deep_adj_in term kind cfgK conf allS lci tlog hm hg hadj b nb hnb hTb m yb hm0 hyb1 hyb2 hyb5 gapB)
      by_cases hzb : ∃ k : ℤ, yb < k ∧ k ≤ nb ∧ 1 ≤ k ∧ k ≤ (b.length : ℤ) ∧ kind (listNth b k) = cfgK
      · obtain ⟨zb, hzb1, hzb2, hzb3, hzb4, hzb5, gapZ⟩ := deep_first_cfg kind cfgK b yb nb hzb
        obtain ⟨n, hn1, hn2, hn3, -, hP, hag, hyl⟩ :=
          deep_seal_in term kind cfgK lci tlog P hm hg hseal b nb hnb hTb zb hzb3 hzb2 hzb5
        have hge : yb ≤ lci b (zb - 1) := hg b (zb - 1) yb hyb3 hyb4 hyb5 (by omega)
        have hc1 := deep_cfg_congr kind cfgK conf allS lci hm hg (tlog (term (listNth b zb))) b zb (zb - 1)
          hyl (by omega) (fun k h1 h2 => (hag k h1 h2).symm) (by omega)
        have hgapz := deep_lci_gap kind cfgK lci hm hg b yb (zb - 1) (by omega) gapZ
        have hself := deep_lci_self kind cfgK lci hm hg b yb hyb3 hyb4 hyb5
        obtain ⟨hnA, haag⟩ := hCA zb n (by omega) hzb2 hzb5 hn2 hn3 hP (by
          intro R1 R2 hr1 hr2
          rw [hlA, hAm] at hr1
          rw [hc1, hgapz, hself, if_neg (by omega)] at hr2
          exact hovB.1 R1 R2 hr1 hr2)
        exact (hmax n (by omega) hnA (by omega)
          (fun X h1 h2 => by rw [haag X h1 h2, hag X h1 (by omega)])).elim
      · have gapZ : ∀ k : ℤ, yb < k → k ≤ nb → 1 ≤ k → k ≤ (b.length : ℤ) → kind (listNth b k) = cfgK → False :=
          fun k h1 h2 h3 h4 h5 => hzb ⟨k, h1, h2, h3, h4, h5⟩
        have hlB : lci b nb = yb := by
          rw [deep_lci_gap kind cfgK lci hm hg b yb nb hyb2 gapZ]
          exact deep_lci_self kind cfgK lci hm hg b yb hyb3 hyb4 hyb5
        rw [hlB, if_neg (by omega)] at hq2
        exact hovB.1 Q1 Q2 hq1 hq2
    · have gapB : ∀ k : ℤ, m < k → k ≤ nb → 1 ≤ k → k ≤ (b.length : ℤ) → kind (listNth b k) = cfgK → False :=
        fun k h1 h2 h3 h4 h5 => hyb ⟨k, h1, h2, h3, h4, h5⟩
      have hlB := deep_lci_gap kind cfgK lci hm hg b m nb hmb gapB
      rw [hlB] at hq2
      obtain ⟨x, hx1, hx2, -⟩ := quorum_overlap_same _ Q1 Q2 hq1 hq2
      exact ⟨x, hx1, hx2⟩

theorem deep_lineage_sym {S E Kd : Type} [DecidableEq S] [Inhabited E]
    (term : E → ℤ) (kind : E → Kd) (cfgK : Kd) (conf : E → Finset S) (allS : Finset S)
    (lci : List E → ℤ → ℤ) (tlog : ℤ → List E) (Pc : ℤ → ℤ → Prop)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (hadj : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      ∃ X, (X ∉ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            insert X (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))) ∨
        (X ∈ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).erase X))
    (hseal : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      term (listNth (tlog T) K) = T →
      ∃ n : ℤ, lci (tlog T) (K - 1) ≤ n ∧ n < K ∧ 1 ≤ n ∧ term (listNth (tlog T) n) = T ∧ Pc T n)
    (t : ℤ) (a b : List E)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (a.length : ℤ) →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (hTb : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (b.length : ℤ) →
      K ≤ ((tlog (term (listNth b K))).length : ℤ) ∧ listNth (tlog (term (listNth b K))) J = listNth b J)
    (hlta : ∀ K : ℤ, 1 ≤ K → K ≤ (a.length : ℤ) → term (listNth a K) < t)
    (hltb : ∀ K : ℤ, 1 ≤ K → K ≤ (b.length : ℤ) → term (listNth b K) < t)
    (hcA : ∀ s n : ℤ, s < t → Pc s n →
      n ≤ (a.length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth a X = listNth (tlog s) X)
    (hcB : ∀ s n : ℤ, s < t → Pc s n →
      n ≤ (b.length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth b X = listNth (tlog s) X)
    (Q1 Q2 : Finset S)
    (hq1 : ((Q1 ∩ (if lci a (a.length : ℤ) = 0 then allS else conf (listNth a (lci a (a.length : ℤ))))).card : ℤ) * 2 >
      ((if lci a (a.length : ℤ) = 0 then allS else conf (listNth a (lci a (a.length : ℤ)))).card : ℤ))
    (hq2 : ((Q2 ∩ (if lci b (b.length : ℤ) = 0 then allS else conf (listNth b (lci b (b.length : ℤ))))).card : ℤ) * 2 >
      ((if lci b (b.length : ℤ) = 0 then allS else conf (listNth b (lci b (b.length : ℤ)))).card : ℤ)) :
    ∃ x, x ∈ Q1 ∧ x ∈ Q2 := by
  obtain ⟨m, hm0, hmB, hag, hmax⟩ := deep_max_prefix a b (min (a.length : ℤ) (b.length : ℤ)) (by omega)
  exact deep_lineage term kind cfgK conf allS lci tlog (fun T _ n => Pc T n) hm hg htle hadj hseal a b
    (a.length : ℤ) (b.length : ℤ) le_rfl le_rfl hTa hTb m hm0 (by omega) (by omega) hag
    (fun n h1 h2 h3 h4 => hmax n h1 (by omega) h4)
    (fun y n h1 h2 h3 _ _ hP _ => hcA _ n (hltb y (by omega) h2) hP)
    (fun y n h1 h2 h3 _ _ hP => hcB _ n (hlta y (by omega) h2) hP)
    Q1 Q2 hq1 hq2
end

-- lemma module DeepVote
section
theorem deep_f2 {E Cr Er : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (cH : Cr → Bool) (cterm : Cr → ℤ) (centries : Cr → List E)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E)
    (hLC : ∀ (c : Cr) (e : Er) (k : ℤ), cH c = true → eH e = true → 1 ≤ k → k ≤ ((centries c).length : ℤ) →
      cterm c < eterm e → k ≤ ((eentries e).length : ℤ) ∧ listNth (eentries e) k = listNth (centries c) k)
    (htel : ∀ T : ℤ, 0 < ((tlog T).length : ℤ) → ∃ e, eH e = true ∧ eterm e = T)
    (hein : ∀ (e : Er) (J : ℤ), eH e = true → 1 ≤ J → J ≤ ((eentries e).length : ℤ) →
      J ≤ ((tlog (eterm e)).length : ℤ) ∧ listNth (tlog (eterm e)) J = listNth (eentries e) J)
    (helt : ∀ (e : Er) (K : ℤ), eH e = true → 1 ≤ K → K ≤ ((eentries e).length : ℤ) →
      term (listNth (eentries e) K) < eterm e)
    (T : ℤ) (c : Cr) (hc : cH c = true) (hct : cterm c < T) (n0 : ℤ) (hn1 : 1 ≤ n0)
    (hn2 : n0 ≤ ((tlog T).length : ℤ)) (hn3 : term (listNth (tlog T) n0) = T) :
    ((centries c).length : ℤ) < n0 ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth (tlog T) X = listNth (centries c) X := by
  obtain ⟨e, he, het⟩ := htel T (by omega)
  have hlen : ((eentries e).length : ℤ) < n0 := by
    by_contra hcon
    have h1 := hein e n0 he hn1 (by omega)
    have h2 := helt e n0 he hn1 (by omega)
    rw [het] at h1
    rw [← h1.2, hn3, het] at h2
    exact lt_irrefl _ h2
  refine ⟨?_, fun X h1 h2 => ?_⟩
  · by_cases h0 : 1 ≤ ((centries c).length : ℤ)
    · have := (hLC c e _ hc he h0 le_rfl (by rw [het]; exact hct)).1
      omega
    · omega
  · have l1 := hLC c e X hc he h1 h2 (by rw [het]; exact hct)
    have l2 := hein e X he h1 l1.1
    rw [het] at l2
    rw [l2.2, l1.2]

theorem deep_f3 {E : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (htpos : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → 1 ≤ term (listNth (tlog T) K))
    (a v : List E)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (a.length : ℤ) →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (hTv : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (v.length : ℤ) →
      K ≤ ((tlog (term (listNth v K))).length : ℤ) ∧ listNth (tlog (term (listNth v K))) J = listNth v J)
    (T0 k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ (v.length : ℤ)) (hk3 : k ≤ ((tlog T0).length : ℤ))
    (hvag : ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth v X = listNth (tlog T0) X)
    (hkt : term (listNth (tlog T0) k) = T0)
    (hutd : ((if 1 ≤ (v.length : ℤ) then term (listNth v (v.length : ℤ)) else 0) <
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0)) ∨
            ((if 1 ≤ (v.length : ℤ) then term (listNth v (v.length : ℤ)) else 0) =
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0) ∧ v.length ≤ a.length))
    (hF2 : ∀ T n0 : ℤ, T0 < T → 1 ≤ n0 → n0 ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) n0) = T →
      k < n0 ∧ ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth (tlog T) X = listNth (tlog T0) X) :
    k ≤ (a.length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth a X = listNth (tlog T0) X := by
  have hT0pos : 1 ≤ T0 := by rw [← hkt]; exact htpos T0 k hk1 hk3
  have hvk : term (listNth v k) = T0 := by rw [hvag k hk1 le_rfl]; exact hkt
  have hmv := deep_mono term tlog htle v (v.length : ℤ) hTv k (v.length : ℤ) hk1 hk2 le_rfl
  rw [hvk] at hmv
  rw [if_pos (by omega : (1:ℤ) ≤ (v.length : ℤ))] at hutd
  by_cases hla : 1 ≤ (a.length : ℤ)
  · rw [if_pos hla] at hutd
    have hTa' := hTa (a.length : ℤ) (a.length : ℤ) hla le_rfl le_rfl
    by_cases hgt : T0 < term (listNth a (a.length : ℤ))
    · obtain ⟨hk, hag⟩ := hF2 _ (a.length : ℤ) hgt hla hTa'.1 (by rw [hTa'.2])
      refine ⟨by omega, fun X h1 h2 => ?_⟩
      rw [← (hTa (a.length : ℤ) X h1 (by omega) le_rfl).2, hag X h1 h2]
    · have heq : term (listNth a (a.length : ℤ)) = T0 := by
        rcases hutd with h | ⟨h, _⟩ <;> omega
      have hlen : (v.length : ℤ) ≤ (a.length : ℤ) := by
        rcases hutd with h | ⟨h, h'⟩
        · omega
        · exact_mod_cast h'
      refine ⟨by omega, fun X h1 h2 => ?_⟩
      have := (hTa (a.length : ℤ) X h1 (by omega) le_rfl).2
      rw [heq] at this
      rw [← this]
  · rw [if_neg hla] at hutd
    exfalso
    rcases hutd with h | ⟨h, h'⟩ <;> omega
end

-- lemma module FrameLciLemmas
section
theorem frame_lci_append {α K : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ (s.length : Int) ∧ kind (listNth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (hg : ∀ (s : List α) (b k : Int),
      1 ≤ k → k ≤ (s.length : Int) → kind (listNth s k) = cfg → k ≤ b → k ≤ lci s b)
    (s : List α) (e : α) (N : Int) (hN : N ≤ (s.length : Int)) :
    lci (s ++ [e]) N = lci s N := by
  symm
  apply lci_congr kind cfg lci hm (fun s b k h hb => hg s b k h.1 h.2.1 h.2.2 hb) s (s ++ [e]) N N
  · exact hN
  · show N ≤ ((s ++ [e]).length : Int)
    have := frame_len_append s e
    omega
  · intro k hk1 hk2
    exact (frame_nth_append s e k hk1 (by omega)).symm
  · exact le_refl _

theorem frame_cfg_append {α K β : Type} [Inhabited α] (kind : α → K) (cfg : K)
    (lci : List α → Int → Int)
    (hm : ∀ (s : List α) (b : Int), lci s b ≠ 0 →
      (1 ≤ lci s b ∧ lci s b ≤ (s.length : Int) ∧ kind (listNth s (lci s b)) = cfg) ∧ lci s b ≤ b)
    (hg : ∀ (s : List α) (b k : Int),
      1 ≤ k → k ≤ (s.length : Int) → kind (listNth s k) = cfg → k ≤ b → k ≤ lci s b)
    (cfgOf : α → β) (allS : β)
    (s : List α) (e : α) (N : Int) (hN : N ≤ (s.length : Int)) :
    (if lci (s ++ [e]) N = 0 then allS else cfgOf (listNth (s ++ [e]) (lci (s ++ [e]) N))) =
    (if lci s N = 0 then allS else cfgOf (listNth s (lci s N))) := by
  rw [frame_lci_append kind cfg lci hm hg s e N hN]
  by_cases h : lci s N = 0
  · simp [h]
  · simp only [h, ite_false]
    have := (hm s N h).1
    rw [frame_nth_append s e _ this.1 this.2.1]
end

-- lemma module DeepCore
section
theorem deep_ack_has {E Cr Er : Type} [Inhabited E] (tlog : ℤ → List E)
    (cH : Cr → Bool) (cterm : Cr → ℤ) (centries : Cr → List E)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E)
    (hLC : ∀ (c : Cr) (e : Er) (k : ℤ), cH c = true → eH e = true → 1 ≤ k → k ≤ ((centries c).length : ℤ) →
      cterm c < eterm e → k ≤ ((eentries e).length : ℤ) ∧ listNth (eentries e) k = listNth (centries c) k)
    (hcit : ∀ (c : Cr) (J : ℤ), cH c = true → 1 ≤ J → J ≤ ((centries c).length : ℤ) →
      J ≤ ((tlog (cterm c)).length : ℤ) ∧ listNth (tlog (cterm c)) J = listNth (centries c) J)
    (c : Cr) (hc : cH c = true) (l : List E) (T : ℤ)
    (h : (((centries c).length : ℤ) ≤ (l.length : ℤ) ∧
        ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth l X = listNth (tlog (cterm c)) X) ∨
      ∃ e, eH e = true ∧ cterm c < eterm e ∧ eterm e ≤ T ∧
        (((centries c).length : ℤ) ≤ ((eentries e).length : ℤ) →
          ∃ x, 1 ≤ x ∧ x ≤ ((centries c).length : ℤ) ∧ ¬ listNth (eentries e) x = listNth (tlog (cterm c)) x)) :
    ((centries c).length : ℤ) ≤ (l.length : ℤ) ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth l X = listNth (centries c) X := by
  rcases h with ⟨h1, h2⟩ | ⟨e, he, het, _, hx⟩
  · exact ⟨h1, fun X hX1 hX2 => by rw [h2 X hX1 hX2, (hcit c X hc hX1 hX2).2]⟩
  · exfalso
    by_cases h0 : 1 ≤ ((centries c).length : ℤ)
    · obtain ⟨x, hx1, hx2, hx3⟩ := hx (hLC c e _ hc he h0 le_rfl het).1
      apply hx3
      rw [(hLC c e x hc he hx1 hx2 het).2, (hcit c x hc hx1 hx2).2]
    · obtain ⟨x, hx1, hx2, -⟩ := hx (by omega)
      omega

theorem deep_va {E Cr Er : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (htpos : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → 1 ≤ term (listNth (tlog T) K))
    (cH : Cr → Bool) (cterm : Cr → ℤ) (centries : Cr → List E)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E)
    (hLC : ∀ (c : Cr) (e : Er) (k : ℤ), cH c = true → eH e = true → 1 ≤ k → k ≤ ((centries c).length : ℤ) →
      cterm c < eterm e → k ≤ ((eentries e).length : ℤ) ∧ listNth (eentries e) k = listNth (centries c) k)
    (htel : ∀ T : ℤ, 0 < ((tlog T).length : ℤ) → ∃ e, eH e = true ∧ eterm e = T)
    (hein : ∀ (e : Er) (J : ℤ), eH e = true → 1 ≤ J → J ≤ ((eentries e).length : ℤ) →
      J ≤ ((tlog (eterm e)).length : ℤ) ∧ listNth (tlog (eterm e)) J = listNth (eentries e) J)
    (helt : ∀ (e : Er) (K : ℤ), eH e = true → 1 ≤ K → K ≤ ((eentries e).length : ℤ) →
      term (listNth (eentries e) K) < eterm e)
    (hcit : ∀ (c : Cr) (J : ℤ), cH c = true → 1 ≤ J → J ≤ ((centries c).length : ℤ) →
      J ≤ ((tlog (cterm c)).length : ℤ) ∧ listNth (tlog (cterm c)) J = listNth (centries c) J)
    (a vl : List E)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (a.length : ℤ) →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (hTv : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (vl.length : ℤ) →
      K ≤ ((tlog (term (listNth vl K))).length : ℤ) ∧ listNth (tlog (term (listNth vl K))) J = listNth vl J)
    (hutd : ((if 1 ≤ (vl.length : ℤ) then term (listNth vl (vl.length : ℤ)) else 0) <
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0)) ∨
            ((if 1 ≤ (vl.length : ℤ) then term (listNth vl (vl.length : ℤ)) else 0) =
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0) ∧ vl.length ≤ a.length))
    (c : Cr) (hc : cH c = true) (hk : 1 ≤ ((centries c).length : ℤ))
    (hkt : term (listNth (tlog (cterm c)) ((centries c).length : ℤ)) = cterm c)
    (hvl : ((centries c).length : ℤ) ≤ (vl.length : ℤ) ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth vl X = listNth (centries c) X) :
    ((centries c).length : ℤ) ≤ (a.length : ℤ) ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth a X = listNth (centries c) X := by
  have hk3 := (hcit c _ hc hk le_rfl).1
  obtain ⟨h1, h2⟩ := deep_f3 term tlog htle htpos a vl hTa hTv (cterm c) _ hk hvl.1 hk3
    (fun X hX1 hX2 => by rw [hvl.2 X hX1 hX2, (hcit c X hc hX1 hX2).2]) hkt hutd
    (fun T n0 hT hn1 hn2 hn3 => by
      obtain ⟨f1, f2⟩ := deep_f2 term tlog cH cterm centries eH eterm eentries hLC htel hein helt T c hc hT n0
        hn1 hn2 hn3
      exact ⟨f1, fun X hX1 hX2 => by rw [f2 X hX1 hX2, (hcit c X hc hX1 hX2).2]⟩)
  exact ⟨h1, fun X hX1 hX2 => by rw [h2 X hX1 hX2, (hcit c X hc hX1 hX2).2]⟩

theorem deep_qcc_core {S E Kd Cr Er : Type} [DecidableEq S] [Inhabited E]
    (term : E → ℤ) (kind : E → Kd) (cfgK : Kd) (conf : E → Finset S) (allS : Finset S)
    (lci : List E → ℤ → ℤ) (tlog : ℤ → List E)
    (cH : Cr → Bool) (cterm : Cr → ℤ) (centries : Cr → List E) (cserver : Cr → S) (ackIdx : S → ℤ → ℤ)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (hadj : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      ∃ X, (X ∉ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            insert X (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))) ∨
        (X ∈ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).erase X))
    (htm : ∀ T K J : ℤ, 1 ≤ J → J ≤ K → K ≤ ((tlog T).length : ℤ) →
      K ≤ ((tlog (term (listNth (tlog T) K))).length : ℤ) ∧
        listNth (tlog (term (listNth (tlog T) K))) J = listNth (tlog T) J)
    (hcs : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      term (listNth (tlog T) K) = T →
      ∃ c' : Cr, cH c' = true ∧ cterm c' = T ∧ lci (tlog T) (K - 1) ≤ ((centries c').length : ℤ) ∧
        ((centries c').length : ℤ) < K ∧ 1 ≤ ((centries c').length : ℤ) ∧
        (∀ X : ℤ, 1 ≤ X → X ≤ ((centries c').length : ℤ) → listNth (centries c') X = listNth (tlog T) X) ∧
        term (listNth (tlog T) ((centries c').length : ℤ)) = T ∧
        ∃ A : Finset S,
          ((A ∩ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))).card : ℤ) * 2 >
            ((if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).card : ℤ) ∧
          ∀ s, s ∈ A → s = cserver c' ∨ ((centries c').length : ℤ) ≤ ackIdx s T)
    (hackq : ∀ c : Cr, cH c = true → 0 < (centries c).length →
      ∃ c' : Cr, cH c' = true ∧ cterm c' ≤ cterm c ∧ (centries c).length ≤ (centries c').length ∧
        (∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth (centries c') X = listNth (centries c) X) ∧
        term (listNth (tlog (cterm c')) ((centries c').length : ℤ)) = cterm c' ∧
        ∃ (A : Finset S) (N : ℤ), ((centries c').length : ℤ) ≤ N ∧ N ≤ ((tlog (cterm c')).length : ℤ) ∧
          ((A ∩ (if lci (tlog (cterm c')) N = 0 then allS
              else conf (listNth (tlog (cterm c')) (lci (tlog (cterm c')) N)))).card : ℤ) * 2 >
            ((if lci (tlog (cterm c')) N = 0 then allS
              else conf (listNth (tlog (cterm c')) (lci (tlog (cterm c')) N))).card : ℤ) ∧
          ∀ s, s ∈ A → s = cserver c' ∨ ((centries c').length : ℤ) ≤ ackIdx s (cterm c'))
    (hLC : ∀ (c : Cr) (e : Er) (k : ℤ), cH c = true → eH e = true → 1 ≤ k → k ≤ ((centries c).length : ℤ) →
      cterm c < eterm e → k ≤ ((eentries e).length : ℤ) ∧ listNth (eentries e) k = listNth (centries c) k)
    (htel : ∀ T : ℤ, 0 < ((tlog T).length : ℤ) → ∃ e, eH e = true ∧ eterm e = T)
    (hein : ∀ (e : Er) (J : ℤ), eH e = true → 1 ≤ J → J ≤ ((eentries e).length : ℤ) →
      J ≤ ((tlog (eterm e)).length : ℤ) ∧ listNth (tlog (eterm e)) J = listNth (eentries e) J)
    (helt : ∀ (e : Er) (K : ℤ), eH e = true → 1 ≤ K → K ≤ ((eentries e).length : ℤ) →
      term (listNth (eentries e) K) < eterm e)
    (hcit : ∀ (c : Cr) (J : ℤ), cH c = true → 1 ≤ J → J ≤ ((centries c).length : ℤ) →
      J ≤ ((tlog (cterm c)).length : ℤ) ∧ listNth (tlog (cterm c)) J = listNth (centries c) J)
    (t : ℤ) (a : List E)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (a.length : ℤ) →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (V : Finset S)
    (hV : ((V ∩ (if lci a (a.length : ℤ) = 0 then allS else conf (listNth a (lci a (a.length : ℤ))))).card : ℤ) * 2 >
      ((if lci a (a.length : ℤ) = 0 then allS else conf (listNth a (lci a (a.length : ℤ)))).card : ℤ))
    (hVA : ∀ c : Cr, cH c = true → cterm c < t → 1 ≤ ((centries c).length : ℤ) →
      term (listNth (tlog (cterm c)) ((centries c).length : ℤ)) = cterm c →
      (∃ j, j ∈ V ∧ (j = cserver c ∨ ((centries c).length : ℤ) ≤ ackIdx j (cterm c))) →
      ((centries c).length : ℤ) ≤ (a.length : ℤ) ∧
        ∀ X : ℤ, 1 ≤ X → X ≤ ((centries c).length : ℤ) → listNth a X = listNth (centries c) X)
    (R : Cr) (hR : cH R = true) (hRt : cterm R < t) (J : ℤ) (hJ1 : 1 ≤ J)
    (hJ2 : J ≤ ((centries R).length : ℤ)) :
    J ≤ (a.length : ℤ) ∧ listNth a J = listNth (centries R) J := by
  have hpos : 0 < (centries R).length := by omega
  obtain ⟨C', hC', hct, hlen, hpre, hlast, A, N, hN1, hN2, hqA, hA⟩ := hackq R hR hpos
  have hlenZ : ((centries R).length : ℤ) ≤ ((centries C').length : ℤ) := by exact_mod_cast hlen
  have hk1 : 1 ≤ ((centries C').length : ℤ) := by omega
  have hC't : cterm C' < t := by omega
  suffices hsuf : ((centries C').length : ℤ) ≤ (a.length : ℤ) ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ ((centries C').length : ℤ) → listNth a X = listNth (centries C') X by
    exact ⟨by omega, by rw [hsuf.2 J hJ1 (by omega), hpre J hJ1 hJ2]⟩
  by_cases hlt : 1 ≤ (a.length : ℤ) ∧ cterm C' < term (listNth a (a.length : ℤ))
  · have hTa' := hTa (a.length : ℤ) (a.length : ℤ) hlt.1 le_rfl le_rfl
    obtain ⟨f1, f2⟩ := deep_f2 term tlog cH cterm centries eH eterm eentries hLC htel hein helt _ C' hC' hlt.2
      (a.length : ℤ) hlt.1 hTa'.1 (by rw [hTa'.2])
    exact ⟨by omega, fun X h1 h2 => by
      rw [← (hTa (a.length : ℤ) X h1 (by omega) le_rfl).2, f2 X h1 h2]⟩
  · obtain ⟨m, hm0, hmB, hag, hmax⟩ :=
      deep_max_prefix a (tlog (cterm C')) (min (a.length : ℤ) N) (by omega)
    by_cases hmk : ((centries C').length : ℤ) ≤ m
    · exact ⟨by omega, fun X h1 h2 => by rw [hag X h1 (by omega), (hcit C' X hC' h1 h2).2]⟩
    · have hmk' : m < ((centries C').length : ℤ) := by omega
      apply hVA C' hC' hC't hk1 hlast
      obtain ⟨x, hx1, hx2⟩ := deep_lineage term kind cfgK conf allS lci tlog
        (fun T K n => ∃ c'' : Cr, cH c'' = true ∧ cterm c'' = T ∧ ((centries c'').length : ℤ) = n ∧
          (∀ X : ℤ, 1 ≤ X → X ≤ n → listNth (centries c'') X = listNth (tlog T) X) ∧
          term (listNth (tlog T) n) = T ∧
          ∃ A'' : Finset S,
            ((A'' ∩ (if lci (tlog T) (K - 1) = 0 then allS
                else conf (listNth (tlog T) (lci (tlog T) (K - 1))))).card : ℤ) * 2 >
              ((if lci (tlog T) (K - 1) = 0 then allS
                else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).card : ℤ) ∧
            ∀ s, s ∈ A'' → s = cserver c'' ∨ n ≤ ackIdx s T)
        hm hg htle hadj
        (fun T K h1 h2 h3 h4 => by
          obtain ⟨c'', hc, hct', hl1, hl2, hl3, hag', hterm', A'', hq'', hA''⟩ := hcs T K h1 h2 h3 h4
          exact ⟨_, hl1, hl2, hl3, hterm', c'', hc, hct', rfl, hag', hterm', A'', hq'', hA''⟩)
        a (tlog (cterm C')) (a.length : ℤ) N le_rfl hN2 hTa
        (fun K J h1 h2 h3 => htm (cterm C') K J h1 h2 (by omega))
        m hm0 (by omega) (by omega) hag
        (fun n h1 h2 h3 h4 => hmax n h1 (by omega) h4)
        (fun y n h1 h2 h3 h4 h5 hP hov => by
          obtain ⟨c'', hc, hct', hl, hag', hterm', A'', hq'', hA''⟩ := hP
          have hsle : term (listNth (tlog (cterm C')) y) ≤ cterm C' := htle _ y (by omega) (by omega)
          obtain ⟨x, hx1, hx2⟩ := hov V A'' hV hq''
          have hres := hVA c'' hc (by omega) (by omega) (by rw [hct', hl]; exact hterm')
            ⟨x, hx1, by rw [hl, hct']; exact hA'' x hx2⟩
          refine ⟨by omega, fun X hX1 hX2 => ?_⟩
          rw [hres.2 X hX1 (by omega), hag' X hX1 hX2])
        (fun y n h1 h2 h3 h4 h5 hP => by
          obtain ⟨c'', hc, hct', hl, hag', hterm', -⟩ := hP
          have hy1 : 1 ≤ y := by omega
          have hsa : term (listNth a y) ≤ term (listNth a (a.length : ℤ)) :=
            deep_mono term tlog htle a _ hTa y _ hy1 h2 le_rfl
          have hTaT : term (listNth a (a.length : ℤ)) ≤ cterm C' := by
            by_contra hc2
            exact hlt ⟨by omega, by omega⟩
          rcases lt_or_eq_of_le (le_trans hsa hTaT) with hs | hs
          · obtain ⟨f1, f2⟩ := deep_f2 term tlog cH cterm centries eH eterm eentries hLC htel hein helt
              (cterm C') c'' hc (by omega) _ hk1 (by omega) hlast
            refine ⟨by omega, fun X hX1 hX2 => ?_⟩
            rw [f2 X hX1 (by omega), hag' X hX1 hX2]
          · exfalso
            apply hmax (min y ((centries C').length : ℤ)) (by omega) (by omega)
            intro X hX1 hX2
            have e1 := (hTa y X hX1 (by omega) h2).2
            rw [hs] at e1
            exact e1.symm)
        V A hV hqA
      exact ⟨x, hx1, hA x hx2⟩
end

-- lemma module DeepMisc
section
theorem deep_tc_of_prefix {E : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (htm : ∀ T K J : ℤ, 1 ≤ J → J ≤ K → K ≤ ((tlog T).length : ℤ) →
      K ≤ ((tlog (term (listNth (tlog T) K))).length : ℤ) ∧
        listNth (tlog (term (listNth (tlog T) K))) J = listNth (tlog T) J)
    (l : List E) (T : ℤ)
    (hin : ∀ J : ℤ, 1 ≤ J → J ≤ (l.length : ℤ) → J ≤ ((tlog T).length : ℤ) ∧ listNth (tlog T) J = listNth l J) :
    ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (l.length : ℤ) →
      K ≤ ((tlog (term (listNth l K))).length : ℤ) ∧ listNth (tlog (term (listNth l K))) J = listNth l J := by
  intro K J h1 h2 h3
  have hK := hin K (by omega) h3
  have hJ := hin J h1 (by omega)
  have := htm T K J h1 h2 hK.1
  rw [hK.2, hJ.2] at this
  exact this
end

-- lemma module DeepACI
section
theorem deep_aci_min {Er : Type} (P : Er → Prop) (f : Er → ℤ) (T0 : ℤ)
    (h : ∃ e, P e ∧ T0 < f e) :
    ∃ e, P e ∧ T0 < f e ∧ ∀ e', P e' → T0 < f e' → f e ≤ f e' := by
  classical
  have hex : ∃ j : ℕ, ∃ e, P e ∧ f e = T0 + 1 + (j : ℤ) := by
    obtain ⟨e, he, hf⟩ := h
    exact ⟨(f e - T0 - 1).toNat, e, he, by omega⟩
  obtain ⟨e, he, hfe⟩ := Nat.find_spec hex
  refine ⟨e, he, by omega, fun e' he' hf' => ?_⟩
  by_contra hcon
  have hlt : (f e' - T0 - 1).toNat < Nat.find hex := by omega
  exact Nat.find_min hex hlt ⟨e', he', by omega⟩

theorem deep_aci_has {S E Kd Cr Er : Type} [DecidableEq S] [Inhabited E]
    (term : E → ℤ) (kind : E → Kd) (cfgK : Kd) (conf : E → Finset S) (allS : Finset S)
    (lci : List E → ℤ → ℤ) (tlog : ℤ → List E)
    (cH : Cr → Bool) (cterm : Cr → ℤ) (centries : Cr → List E)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E) (eserver : Er → S)
    (voted : S → ℤ → S → Bool) (curT : S → ℤ) (ackIdx : S → ℤ → ℤ)
    (hm : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ (s.length : ℤ) ∧ kind (listNth s (lci s bound)) = cfgK) ∧ lci s bound ≤ bound)
    (hg : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ (s.length : ℤ) → kind (listNth s k) = cfgK →
      k ≤ bound → k ≤ lci s bound)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (hadj : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      ∃ X, (X ∉ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            insert X (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1))))) ∨
        (X ∈ (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))) ∧
          conf (listNth (tlog T) K) =
            (if lci (tlog T) (K - 1) = 0 then allS else conf (listNth (tlog T) (lci (tlog T) (K - 1)))).erase X))
    (htm : ∀ T K J : ℤ, 1 ≤ J → J ≤ K → K ≤ ((tlog T).length : ℤ) →
      K ≤ ((tlog (term (listNth (tlog T) K))).length : ℤ) ∧
        listNth (tlog (term (listNth (tlog T) K))) J = listNth (tlog T) J)
    (hcs : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → kind (listNth (tlog T) K) = cfgK →
      term (listNth (tlog T) K) = T →
      ∃ c' : Cr, cH c' = true ∧ cterm c' = T ∧ lci (tlog T) (K - 1) ≤ ((centries c').length : ℤ) ∧
        ((centries c').length : ℤ) < K ∧ 1 ≤ ((centries c').length : ℤ) ∧
        (∀ X : ℤ, 1 ≤ X → X ≤ ((centries c').length : ℤ) → listNth (centries c') X = listNth (tlog T) X) ∧
        term (listNth (tlog T) ((centries c').length : ℤ)) = T)
    (hLC : ∀ (c : Cr) (e : Er) (k : ℤ), cH c = true → eH e = true → 1 ≤ k → k ≤ ((centries c).length : ℤ) →
      cterm c < eterm e → k ≤ ((eentries e).length : ℤ) ∧ listNth (eentries e) k = listNth (centries c) k)
    (htel : ∀ T : ℤ, 0 < ((tlog T).length : ℤ) → ∃ e, eH e = true ∧ eterm e = T)
    (hein : ∀ (e : Er) (J : ℤ), eH e = true → 1 ≤ J → J ≤ ((eentries e).length : ℤ) →
      J ≤ ((tlog (eterm e)).length : ℤ) ∧ listNth (tlog (eterm e)) J = listNth (eentries e) J)
    (helt : ∀ (e : Er) (K : ℤ), eH e = true → 1 ≤ K → K ≤ ((eentries e).length : ℤ) →
      term (listNth (eentries e) K) < eterm e)
    (hvle : ∀ (j : S) (t : ℤ) (c : S), voted j t c = true → t ≤ curT j)
    (hev : ∀ e : Er, eH e = true → ∃ Q : Finset S,
      ((if lci (eentries e) ((eentries e).length : ℤ) = 0 then allS
          else conf (listNth (eentries e) (lci (eentries e) ((eentries e).length : ℤ)))).card : ℤ) <
        ((Q ∩ (if lci (eentries e) ((eentries e).length : ℤ) = 0 then allS
          else conf (listNth (eentries e) (lci (eentries e) ((eentries e).length : ℤ))))).card : ℤ) * 2 ∧
      ∀ j ∈ Q, voted j (eterm e) (eserver e) = true ∧
        ∀ T0 K : ℤ, 1 ≤ K → K ≤ ackIdx j T0 → T0 < eterm e → term (listNth (tlog T0) K) = T0 →
          (K ≤ ((eentries e).length : ℤ) ∧
            ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (eentries e) X = listNth (tlog T0) X) ∨
          ∃ e', eH e' = true ∧ T0 < eterm e' ∧ eterm e' < eterm e ∧
            (K ≤ ((eentries e').length : ℤ) →
              ∃ x, 1 ≤ x ∧ x ≤ K ∧ ¬ listNth (eentries e') x = listNth (tlog T0) x))
    (L : S) (T0 K : ℤ) (hLT : curT L = T0) (hK1 : 1 ≤ K) (hK2 : K ≤ ((tlog T0).length : ℤ))
    (hKt : term (listNth (tlog T0) K) = T0) (A : Finset S)
    (hA : ((if lci (tlog T0) ((tlog T0).length : ℤ) = 0 then allS
          else conf (listNth (tlog T0) (lci (tlog T0) ((tlog T0).length : ℤ)))).card : ℤ) <
        ((A ∩ (if lci (tlog T0) ((tlog T0).length : ℤ) = 0 then allS
          else conf (listNth (tlog T0) (lci (tlog T0) ((tlog T0).length : ℤ))))).card : ℤ) * 2)
    (hAm : ∀ s, s ∈ A → s = L ∨ K ≤ ackIdx s T0) :
    ∀ e, eH e = true → T0 < eterm e →
      K ≤ ((eentries e).length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (eentries e) X = listNth (tlog T0) X := by
  intro e0 he0 hlt0
  by_contra hcon
  obtain ⟨E, ⟨hE, hEn⟩, hET, hEmin⟩ := deep_aci_min
    (fun e => eH e = true ∧ ¬ (K ≤ ((eentries e).length : ℤ) ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (eentries e) X = listNth (tlog T0) X))
    eterm T0 ⟨e0, ⟨he0, hcon⟩, hlt0⟩
  have hmin : ∀ e', eH e' = true → T0 < eterm e' → eterm e' < eterm E →
      K ≤ ((eentries e').length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (eentries e') X = listNth (tlog T0) X := by
    intro e' he' h1 h2
    by_contra hc
    have := hEmin e' ⟨he', hc⟩ h1
    omega
  obtain ⟨Q, hQ, hQm⟩ := hev E hE
  have hQA : ∀ j, j ∈ Q → j ∈ A → False := by
    intro j hjQ hjA
    obtain ⟨hv, hack⟩ := hQm j hjQ
    rcases hAm j hjA with hjL | hjK
    · subst hjL
      have := hvle _ _ _ hv
      omega
    · rcases hack T0 K hK1 hjK hET hKt with h | ⟨e', he', h1, h2, h3⟩
      · exact hEn h
      · obtain ⟨hl, hag⟩ := hmin e' he' h1 h2
        obtain ⟨x, hx1, hx2, hx3⟩ := h3 hl
        exact hx3 (hag x hx1 hx2)
  have hTa : ∀ K' J : ℤ, 1 ≤ J → J ≤ K' → K' ≤ ((eentries E).length : ℤ) →
      K' ≤ ((tlog (term (listNth (eentries E) K'))).length : ℤ) ∧
        listNth (tlog (term (listNth (eentries E) K'))) J = listNth (eentries E) J := by
    intro K' J h1 h2 h3
    have e1 := hein E K' hE (by omega) h3
    have e2 := hein E J hE h1 (by omega)
    have t1 := htm (eterm E) K' J h1 h2 e1.1
    rw [e1.2] at t1
    rw [← e2.2]
    exact t1
  have hTb : ∀ K' J : ℤ, 1 ≤ J → J ≤ K' → K' ≤ ((tlog T0).length : ℤ) →
      K' ≤ ((tlog (term (listNth (tlog T0) K'))).length : ℤ) ∧
        listNth (tlog (term (listNth (tlog T0) K'))) J = listNth (tlog T0) J :=
    fun K' J h1 h2 h3 => htm T0 K' J h1 h2 h3
  obtain ⟨m, hm0, hmB, hag, hmax⟩ := deep_max_prefix (eentries E) (tlog T0)
    (min ((eentries E).length : ℤ) ((tlog T0).length : ℤ)) (by omega)
  obtain ⟨x, hx1, hx2⟩ := deep_lineage term kind cfgK conf allS lci tlog
    (fun T _ n => ∃ c : Cr, cH c = true ∧ cterm c = T ∧ ((centries c).length : ℤ) = n ∧
      ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth (centries c) X = listNth (tlog T) X)
    hm hg htle hadj
    (fun T K' h1 h2 h3 h4 => by
      obtain ⟨c', hc, hct, hl1, hl2, hl3, hag', hterm'⟩ := hcs T K' h1 h2 h3 h4
      exact ⟨_, hl1, hl2, hl3, hterm', c', hc, hct, rfl, hag'⟩)
    (eentries E) (tlog T0) ((eentries E).length : ℤ) ((tlog T0).length : ℤ) le_rfl le_rfl hTa hTb
    m hm0 (by omega) (by omega) hag
    (fun n h1 h2 h3 h4 => hmax n h1 (by omega) h4)
    (fun y n h1 h2 h3 h4 h5 hP _ => by
      obtain ⟨c, hc, hct, hl, hag'⟩ := hP
      have hs : term (listNth (tlog T0) y) ≤ T0 := htle T0 y (by omega) h2
      refine ⟨?_, fun X hX1 hX2 => ?_⟩
      · have := (hLC c E n hc hE h5 (by omega) (by omega)).1
        omega
      · rw [(hLC c E X hc hE hX1 (by omega) (by omega)).2, hag' X hX1 hX2])
    (fun y n h1 h2 h3 h4 h5 hP => by
      obtain ⟨c, hc, hct, hl, hag'⟩ := hP
      have hy1 : 1 ≤ y := by omega
      have hsE : term (listNth (eentries E) y) < eterm E := helt E y hE hy1 h2
      have hTy := hTa y y hy1 le_rfl h2
      rcases lt_trichotomy (term (listNth (eentries E) y)) T0 with hs | hs | hs
      · obtain ⟨f1, f2⟩ := deep_f2 term tlog cH cterm centries eH eterm eentries hLC htel hein helt
          T0 c hc (by omega) K hK1 hK2 hKt
        refine ⟨by omega, fun X hX1 hX2 => ?_⟩
        rw [f2 X hX1 (by omega), hag' X hX1 (by omega)]
      · refine ⟨?_, fun X hX1 hX2 => ?_⟩
        · rw [← hs]; omega
        · rw [hs]
      · exfalso
        obtain ⟨es, hes, hest⟩ := htel (term (listNth (eentries E) y)) (by have := hTy.1; omega)
        obtain ⟨hl2, hag2⟩ := hmin es hes (by omega) (by omega)
        have hlen : ((eentries es).length : ℤ) < y := by
          by_contra hc2
          have h1' := hein es y hes hy1 (by omega)
          have h2' := helt es y hes hy1 (by omega)
          rw [hest] at h1' h2'
          rw [← h1'.2, hTy.2] at h2'
          exact lt_irrefl _ h2'
        apply hEn
        refine ⟨by omega, fun X hX1 hX2 => ?_⟩
        have a1 := (hTa y X hX1 (by omega) h2).2
        have a2 := hein es X hes hX1 (by omega)
        rw [hest] at a2
        rw [← a1, a2.2, hag2 X hX1 hX2])
    Q A hQ hA
  exact hQA x hx1 hx2
end

-- lemma module DeepElect
section
theorem deep_f3b {E : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (htle : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) K) ≤ T)
    (htpos : ∀ T K : ℤ, 1 ≤ K → K ≤ ((tlog T).length : ℤ) → 1 ≤ term (listNth (tlog T) K))
    (a v : List E)
    (hTa : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (a.length : ℤ) →
      K ≤ ((tlog (term (listNth a K))).length : ℤ) ∧ listNth (tlog (term (listNth a K))) J = listNth a J)
    (hTv : ∀ K J : ℤ, 1 ≤ J → J ≤ K → K ≤ (v.length : ℤ) →
      K ≤ ((tlog (term (listNth v K))).length : ℤ) ∧ listNth (tlog (term (listNth v K))) J = listNth v J)
    (Tmax : ℤ) (hamax : ∀ K : ℤ, 1 ≤ K → K ≤ (a.length : ℤ) → term (listNth a K) ≤ Tmax)
    (T0 k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ (v.length : ℤ)) (hk3 : k ≤ ((tlog T0).length : ℤ))
    (hvag : ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth v X = listNth (tlog T0) X)
    (hkt : term (listNth (tlog T0) k) = T0)
    (hutd : ((if 1 ≤ (v.length : ℤ) then term (listNth v (v.length : ℤ)) else 0) <
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0)) ∨
            ((if 1 ≤ (v.length : ℤ) then term (listNth v (v.length : ℤ)) else 0) =
              (if 1 ≤ (a.length : ℤ) then term (listNth a (a.length : ℤ)) else 0) ∧ v.length ≤ a.length))
    (hF2 : ∀ T n0 : ℤ, T0 < T → T ≤ Tmax → 1 ≤ n0 → n0 ≤ ((tlog T).length : ℤ) → term (listNth (tlog T) n0) = T →
      k < n0 ∧ ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth (tlog T) X = listNth (tlog T0) X) :
    k ≤ (a.length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ k → listNth a X = listNth (tlog T0) X := by
  have hT0pos : 1 ≤ T0 := by rw [← hkt]; exact htpos T0 k hk1 hk3
  have hvk : term (listNth v k) = T0 := by rw [hvag k hk1 le_rfl]; exact hkt
  have hmv := deep_mono term tlog htle v (v.length : ℤ) hTv k (v.length : ℤ) hk1 hk2 le_rfl
  rw [hvk] at hmv
  rw [if_pos (by omega : (1:ℤ) ≤ (v.length : ℤ))] at hutd
  by_cases hla : 1 ≤ (a.length : ℤ)
  · rw [if_pos hla] at hutd
    have hTa' := hTa (a.length : ℤ) (a.length : ℤ) hla le_rfl le_rfl
    by_cases hgt : T0 < term (listNth a (a.length : ℤ))
    · obtain ⟨hk, hag⟩ := hF2 _ (a.length : ℤ) hgt (hamax _ hla le_rfl) hla hTa'.1 (by rw [hTa'.2])
      refine ⟨by omega, fun X h1 h2 => ?_⟩
      rw [← (hTa (a.length : ℤ) X h1 (by omega) le_rfl).2, hag X h1 h2]
    · have heq : term (listNth a (a.length : ℤ)) = T0 := by
        rcases hutd with h | ⟨h, _⟩ <;> omega
      have hlen : (v.length : ℤ) ≤ (a.length : ℤ) := by
        rcases hutd with h | ⟨h, h'⟩
        · omega
        · exact_mod_cast h'
      refine ⟨by omega, fun X h1 h2 => ?_⟩
      have := (hTa (a.length : ℤ) X h1 (by omega) le_rfl).2
      rw [heq] at this
      rw [← this]
  · rw [if_neg hla] at hutd
    exfalso
    rcases hutd with h | ⟨h, h'⟩ <;> omega

theorem deep_has_f2 {E Er : Type} [Inhabited E] (term : E → ℤ) (tlog : ℤ → List E)
    (eH : Er → Bool) (eterm : Er → ℤ) (eentries : Er → List E)
    (htel : ∀ T : ℤ, 0 < (tlog T).length → ∃ e, eH e = true ∧ eterm e = T)
    (hein : ∀ (e : Er) (J : ℤ), eH e = true → 1 ≤ J → J ≤ ((eentries e).length : ℤ) →
      J ≤ ((tlog (eterm e)).length : ℤ) ∧ listNth (tlog (eterm e)) J = listNth (eentries e) J)
    (helt : ∀ (e : Er) (K : ℤ), eH e = true → 1 ≤ K → K ≤ ((eentries e).length : ℤ) →
      term (listNth (eentries e) K) < eterm e)
    (T0 K t : ℤ)
    (hgood : ∀ e : Er, eH e = true → T0 < eterm e → eterm e < t →
      K ≤ ((eentries e).length : ℤ) ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (eentries e) X = listNth (tlog T0) X)
    (T n0 : ℤ) (hT : T0 < T) (hTt : T < t) (hn1 : 1 ≤ n0) (hn2 : n0 ≤ ((tlog T).length : ℤ))
    (hn3 : term (listNth (tlog T) n0) = T) :
    K < n0 ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (tlog T) X = listNth (tlog T0) X := by
  obtain ⟨e, he, het⟩ := htel T (by omega)
  have hlen : ((eentries e).length : ℤ) < n0 := by
    by_contra hcon
    have h1 := hein e n0 he hn1 (by omega)
    have h2 := helt e n0 he hn1 (by omega)
    rw [het] at h1
    rw [← h1.2, hn3, het] at h2
    exact lt_irrefl _ h2
  obtain ⟨g1, g2⟩ := hgood e he (by rw [het]; exact hT) (by rw [het]; exact hTt)
  refine ⟨by omega, fun X h1 h2 => ?_⟩
  have l2 := hein e X he h1 (by omega)
  rw [het] at l2
  rw [l2.2, g2 X h1 h2]
end

-- The build's draft invariant
-- Draft invariant for the head (v9). Fields: no messages (monotone `sent`), no persistedTerm; ghosts
-- voted / votedLog / tlog / ackIdx / commitTerm. [repr] = representation, [proto] = protocol argument,
-- [core] = the reconfiguration-quorum argument kept isolated (see notes.md).

-- ===================== log shape =====================
-- [repr] entries carry positive terms, bounded by the holder's term.
invariant [entry_term_pos] ∀ S (K : Int), 1 ≤ K → K ≤ TSeq.len (logs S) →
  1 ≤ entryTerm (TSeq.nth (logs S) K)
invariant [entry_term_le_current] ∀ S (K : Int), 1 ≤ K → K ≤ TSeq.len (logs S) →
  entryTerm (TSeq.nth (logs S) K) ≤ currentTerm S
-- [repr] candidates and leaders are in a positive term.
invariant [active_term_pos] ∀ S, pcRole S ≠ Follower → 1 ≤ currentTerm S

-- ===================== tlog: log of the leader of each term =====================
invariant [tlog_terms_le] ∀ (T K : Int), 1 ≤ K → K ≤ TSeq.len (tlog T) →
  entryTerm (TSeq.nth (tlog T) K) ≤ T
invariant [tlog_terms_pos] ∀ (T K : Int), 1 ≤ K → K ≤ TSeq.len (tlog T) →
  1 ≤ entryTerm (TSeq.nth (tlog T) K)
-- [proto] an entry of term T' at K in tlog T: tlog T' has the same prefix up to K.
invariant [tlog_match] ∀ (T K J : Int), 1 ≤ J → J ≤ K → K ≤ TSeq.len (tlog T) →
  K ≤ TSeq.len (tlog (entryTerm (TSeq.nth (tlog T) K))) ∧
  TSeq.nth (tlog (entryTerm (TSeq.nth (tlog T) K))) J = TSeq.nth (tlog T) J
-- [proto] every log is prefix-consistent with the leader log of each of its entries' terms.
invariant [log_match] ∀ S (K J : Int), 1 ≤ J → J ≤ K → K ≤ TSeq.len (logs S) →
  K ≤ TSeq.len (tlog (entryTerm (TSeq.nth (logs S) K))) ∧
  TSeq.nth (tlog (entryTerm (TSeq.nth (logs S) K))) J = TSeq.nth (logs S) J
invariant [leader_tlog] ∀ S, pcRole S = Leader → tlog (currentTerm S) = logs S
invariant [tlog_elected] ∀ (T : Int), 0 < TSeq.len (tlog T) → ∃ E, electionHistory E ∧ eterm E = T

-- ===================== elections =====================
invariant [election_term_le] ∀ E, electionHistory E → eterm E ≤ currentTerm (eserver E)
invariant [elected_not_candidate] ∀ E, electionHistory E → pcRole (eserver E) = Candidate →
  currentTerm (eserver E) ≠ eterm E
invariant [leader_elected] ∀ S, pcRole S = Leader → ∃ L, electionHistory (makeElection S (currentTerm S) L)
invariant [election_in_tlog] ∀ E (J : Int), electionHistory E → 1 ≤ J → J ≤ TSeq.len (eentries E) →
  J ≤ TSeq.len (tlog (eterm E)) ∧ TSeq.nth (tlog (eterm E)) J = TSeq.nth (eentries E) J

-- ===================== AppendEntries requests (every one ever sent) =====================
invariant [msg_ae_elected] ∀ M, sent M → mtype M = MsgKind.AppendEntriesRequest →
  ∃ E, electionHistory E ∧ eterm E = mterm M
invariant [msg_ae_match] ∀ M (J : Int), sent M → mtype M = MsgKind.AppendEntriesRequest →
  0 ≤ mprevLogIndex M → 1 ≤ J → J ≤ TSeq.len (mentries M) →
  mprevLogIndex M + J ≤ TSeq.len (tlog (mterm M)) ∧
  TSeq.nth (tlog (mterm M)) (mprevLogIndex M + J) = TSeq.nth (mentries M) J
invariant [msg_ae_prev] ∀ M, sent M → mtype M = MsgKind.AppendEntriesRequest →
  1 ≤ mprevLogIndex M → 1 ≤ mprevLogTerm M →
  mprevLogIndex M ≤ TSeq.len (tlog (mterm M)) ∧
  mprevLogTerm M = entryTerm (TSeq.nth (tlog (mterm M)) (mprevLogIndex M))
invariant [msg_ae_commit_le] ∀ M, sent M → mtype M = MsgKind.AppendEntriesRequest →
  mcommitIndex M ≤ TSeq.len (tlog (mterm M)) ∧
  mcommitIndex M ≤ mprevLogIndex M + TSeq.len (mentries M)
invariant [msg_commit_rec] ∀ M, sent M → mtype M = MsgKind.AppendEntriesRequest → 0 < mcommitIndex M →
  ∃ C, commitHistory C ∧ cterm C ≤ mterm M ∧ TSeq.len (centries C) = mcommitIndex M ∧
    ∀ (J : Int), 1 ≤ J → J ≤ mcommitIndex M → TSeq.nth (centries C) J = TSeq.nth (tlog (mterm M)) J

-- ===================== commits =====================
invariant [commit_le_len] ∀ S, commitIndex S ≤ TSeq.len (logs S)
invariant [commit_cur] ∀ S, 0 < commitIndex S →
  ∃ C, commitHistory C ∧ cterm C ≤ currentTerm S ∧ TSeq.len (centries C) = commitIndex S ∧
    ∀ (J : Int), 1 ≤ J → J ≤ commitIndex S → TSeq.nth (centries C) J = TSeq.nth (logs S) J
invariant [cep_pw] ∀ C (J : Int), commitHistory C → 1 ≤ J → J ≤ TSeq.len (centries C) →
  J ≤ TSeq.len (logs (cserver C)) ∧ TSeq.nth (logs (cserver C)) J = TSeq.nth (centries C) J
invariant [commit_in_tlog] ∀ C (J : Int), commitHistory C → 1 ≤ J → J ≤ TSeq.len (centries C) →
  J ≤ TSeq.len (tlog (cterm C)) ∧ TSeq.nth (tlog (cterm C)) J = TSeq.nth (centries C) J
invariant [commit_elected] ∀ C, commitHistory C → ∃ E, electionHistory E ∧ eterm E = cterm C
-- [proto] a commit record's term is at most its server's current term (needed: merge keeps every record of i).
invariant [commit_term_le] ∀ C, commitHistory C → cterm C ≤ currentTerm (cserver C)

-- ===================== configuration bookkeeping =====================
invariant [latest_cfg_idx] ∀ S, latestConfigIndex S = lastConfigIndex (logs S)
invariant [latest_cfg] ∀ S, latestConfig S = configAt allServers (logs S) (latestConfigIndex S)
invariant [cci_ge_prev] ∀ S, previousConfigIndex (logs S) ≤ committedConfigIndex S

-- ===================== votes =====================
invariant [pending_term_le] ∀ S, pendingVoteDef S → pendingVoteTerm S ≤ currentTerm S
invariant [pending_votedfor] ∀ S, pendingVoteDef S → pendingVoteTerm S = currentTerm S →
  votedForDef S ∧ votedFor S = pendingVoteCand S
invariant [pending_no_vote] ∀ S C, pendingVoteDef S →
  ¬ voted S (pendingVoteTerm S) C ∧ ¬ voted S (currentTerm S) C
invariant [voted_le_term] ∀ J (T : Int) C, voted J T C → T ≤ currentTerm J
invariant [voted_cur] ∀ J (T : Int) C, voted J T C → T = currentTerm J →
  votedForDef J ∧ votedFor J = C ∧ persistedVoteTerm J = T ∧ persistedVotedFor J = C ∧ persistedVotedForDef J
invariant [voted_unique] ∀ J (T : Int) C1 C2, voted J T C1 → voted J T C2 → C1 = C2
invariant [msg_vote_granted] ∀ M, sent M → mtype M = MsgKind.RequestVoteResponse → mvoteGranted M →
  voted (msource M) (mterm M) (mdest M)
invariant [votes_granted] ∀ C J, pcRole C ≠ Follower → FinSet.mem J (votesGranted C) →
  voted J (currentTerm C) C

-- ===================== [core] reconfiguration-quorum argument (isolated) =====================
-- A rival candidate in a term that already has a leader never holds a quorum of its config.
invariant [no_rival_quorum] ∀ E C, electionHistory E → pcRole C = Candidate → currentTerm C = eterm E →
  C ≠ eserver E →
  ¬ (FinSet.card (FinSet.inter (votesGranted C) (latestConfig C)) * 2 > FinSet.card (latestConfig C))
-- A candidate holding a quorum already has every entry committed in an earlier term.
invariant [quorum_candidate_complete] ∀ C S (J : Int), commitHistory C → pcRole S = Candidate →
  cterm C < currentTerm S →
  FinSet.card (FinSet.inter (votesGranted S) (latestConfig S)) * 2 > FinSet.card (latestConfig S) →
  1 ≤ J → J ≤ TSeq.len (centries C) →
  J ≤ TSeq.len (logs S) ∧ TSeq.nth (logs S) J = TSeq.nth (centries C) J

-- ===================== derived =====================
invariant [leader_unique] ∀ A B, pcRole A = Leader → pcRole B = Leader → currentTerm A = currentTerm B → A = B
derive [leader_unique] from [ElectionSafety, leader_elected]
derive [LogMatching] from [log_match]
derive [CommittedEntriesPreserved] from [cep_pw]
derive [StateMachineSafety] from [commit_in_tlog, commit_elected, LeaderCompleteness, election_in_tlog]
derive [ConfigurationSafety] from [cci_ge_prev]

-- ===================== [deep] reconfiguration-safety argument (draft, appended after the current batch) =====================
-- Notation used in comments: has(l, K, T0) := K <= len l /\ l[1..K] = (tlog T0)[1..K];
-- quorum(Q, Cf) := card (Q ∩ Cf) * 2 > card Cf; cfgAt(l, N) := configAt allServers l (latestConfigIdxIn l N).

-- [repr] a pending voter is a follower; heartbeats carry no entries (so a pending voter's log never changes).
invariant [pending_follower] ∀ S, pendingVoteDef S → pcRole S = Follower
invariant [msg_hb_empty] ∀ M, sent M → mtype M = MsgKind.AppendEntriesRequest → msubtype M = SubKind.Heartbeat →
  TSeq.len (mentries M) = 0
-- [repr] a candidate's request carries its (unchanging) log's last term and length.
invariant [msg_rv_req] ∀ M, sent M → mtype M = MsgKind.RequestVoteRequest → pcRole (msource M) = Candidate →
  currentTerm (msource M) = mterm M →
  mlastLogTerm M = lastLogTermOf (logs (msource M)) ∧ mlastLogIndex M = TSeq.len (logs (msource M))
-- [repr] candidates' and election logs hold only entries of earlier terms.
invariant [cand_log_lt] ∀ S (K : Int), pcRole S = Candidate → 1 ≤ K → K ≤ TSeq.len (logs S) →
  entryTerm (TSeq.nth (logs S) K) < currentTerm S
invariant [election_entries_lt] ∀ E (K : Int), electionHistory E → 1 ≤ K → K ≤ TSeq.len (eentries E) →
  entryTerm (TSeq.nth (eentries E) K) < eterm E

-- [repr] every message's term is at most its sender's current term; a vote's term is reached by its candidate.
invariant [msg_term_le] ∀ M, sent M → mterm M ≤ currentTerm (msource M)
invariant [voted_cand_term] ∀ J (T : Int) C, voted J T C → T ≤ currentTerm C
-- [proto] a vote is only given to a candidate at least as up to date as the voter's recorded log.
invariant [voted_utd] ∀ J (T : Int) C, voted J T C → pcRole C = Candidate → currentTerm C = T →
  lastLogTermOf (votedLog J T) < lastLogTermOf (logs C) ∨
  (lastLogTermOf (votedLog J T) = lastLogTermOf (logs C) ∧ TSeq.len (votedLog J T) ≤ TSeq.len (logs C))
invariant [pending_utd] ∀ S, pendingVoteDef S → pcRole (pendingVoteCand S) = Candidate →
  currentTerm (pendingVoteCand S) = pendingVoteTerm S →
  lastLogTermOf (logs S) < lastLogTermOf (logs (pendingVoteCand S)) ∨
  (lastLogTermOf (logs S) = lastLogTermOf (logs (pendingVoteCand S)) ∧
    TSeq.len (logs S) ≤ TSeq.len (logs (pendingVoteCand S)))
-- [repr] a pending vote's term was reached by its candidate (the request's term <= its sender's term).
invariant [pending_cand_term] ∀ S, pendingVoteDef S → pendingVoteTerm S ≤ currentTerm (pendingVoteCand S)
-- [repr] a recorded voter log is prefix-consistent with the leader logs.
invariant [voted_log_match] ∀ J (T : Int) C (K X : Int), voted J T C → 1 ≤ X → X ≤ K → K ≤ TSeq.len (votedLog J T) →
  K ≤ TSeq.len (tlog (entryTerm (TSeq.nth (votedLog J T) K))) ∧
  TSeq.nth (tlog (entryTerm (TSeq.nth (votedLog J T) K))) X = TSeq.nth (votedLog J T) X
-- [proto] a voter's recorded log contains its own commit records of earlier terms.
invariant [voted_own_commits] ∀ J (T : Int) C R (X : Int), voted J T C → commitHistory R → cserver R = J →
  cterm R < T → 1 ≤ X → X ≤ TSeq.len (centries R) →
  X ≤ TSeq.len (votedLog J T) ∧ TSeq.nth (votedLog J T) X = TSeq.nth (centries R) X

-- ===================== acknowledgements =====================
invariant [ack_nonneg] ∀ J (T : Int), 0 ≤ ackIdx J T
invariant [ack_term_le] ∀ J (T : Int), 0 < ackIdx J T → T ≤ currentTerm J
invariant [ack_le_tlog] ∀ J (T : Int), ackIdx J T ≤ TSeq.len (tlog T)
invariant [msg_ae_resp] ∀ M, sent M → mtype M = MsgKind.AppendEntriesResponse → msuccess M →
  mmatchIndex M ≤ ackIdx (msource M) (mterm M)
invariant [match_le_ack] ∀ L S, pcRole L = Leader → matchIndex L S ≤ ackIdx S (currentTerm L)
-- [proto] an acknowledged prefix stays in the acknowledger's log unless a later election (up to its term) lacks it.
invariant [ack_has] ∀ J (T0 K : Int), 1 ≤ K → K ≤ ackIdx J T0 →
  (K ≤ TSeq.len (logs J) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (logs J) X = TSeq.nth (tlog T0) X) ∨
  (∃ E, electionHistory E ∧ T0 < eterm E ∧ eterm E ≤ currentTerm J ∧
    ¬ (K ≤ TSeq.len (eentries E) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (eentries E) X = TSeq.nth (tlog T0) X))
invariant [pending_has] ∀ S (T0 K : Int), pendingVoteDef S → 1 ≤ K → K ≤ ackIdx S T0 → T0 < pendingVoteTerm S →
  (K ≤ TSeq.len (logs S) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (logs S) X = TSeq.nth (tlog T0) X) ∨
  (∃ E, electionHistory E ∧ T0 < eterm E ∧ eterm E ≤ pendingVoteTerm S ∧
    ¬ (K ≤ TSeq.len (eentries E) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (eentries E) X = TSeq.nth (tlog T0) X))
invariant [vote_has] ∀ J (T0 K T : Int) C, 1 ≤ K → K ≤ ackIdx J T0 → T0 < T → voted J T C →
  (K ≤ TSeq.len (votedLog J T) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (votedLog J T) X = TSeq.nth (tlog T0) X) ∨
  (∃ E, electionHistory E ∧ T0 < eterm E ∧ eterm E ≤ T ∧
    ¬ (K ≤ TSeq.len (eentries E) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (eentries E) X = TSeq.nth (tlog T0) X))

-- ===================== election quorums =====================
-- [proto] an election had a quorum of its configuration that voted for it, and each such voter's acknowledged
-- own-term entries are in the election log unless an earlier election (after the ack) already lacked them.
invariant [election_votes] ∀ E, electionHistory E →
  ∃ Q, FinSet.card (FinSet.inter Q (configAt allServers (eentries E) (lastConfigIndex (eentries E)))) * 2 >
         FinSet.card (configAt allServers (eentries E) (lastConfigIndex (eentries E))) ∧
    ∀ J, FinSet.mem J Q → voted J (eterm E) (eserver E) ∧
      ∀ (T0 K : Int), 1 ≤ K → K ≤ ackIdx J T0 → T0 < eterm E → entryTerm (TSeq.nth (tlog T0) K) = T0 →
        (K ≤ TSeq.len (eentries E) ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (eentries E) X = TSeq.nth (tlog T0) X) ∨
        (∃ E', electionHistory E' ∧ T0 < eterm E' ∧ eterm E' < eterm E ∧
          ¬ (K ≤ TSeq.len (eentries E') ∧ ∀ (X : Int), 1 ≤ X → X ≤ K → TSeq.nth (eentries E') X = TSeq.nth (tlog T0) X))

-- ===================== commit quorums =====================
-- [proto] every commit record is a prefix of a record C' (term <= its own) whose last entry is of term cterm C' and
-- which a quorum of the leader's configuration (at some log length N) acknowledged in term cterm C'.
invariant [commit_ackq] ∀ C, commitHistory C → 0 < TSeq.len (centries C) →
  ∃ C', commitHistory C' ∧ cterm C' ≤ cterm C ∧ TSeq.len (centries C) ≤ TSeq.len (centries C') ∧
    (∀ (X : Int), 1 ≤ X → X ≤ TSeq.len (centries C) → TSeq.nth (centries C') X = TSeq.nth (centries C) X) ∧
    entryTerm (TSeq.nth (tlog (cterm C')) (TSeq.len (centries C'))) = cterm C' ∧
    ∃ A, ∃ (N : Int), TSeq.len (centries C') ≤ N ∧ N ≤ TSeq.len (tlog (cterm C')) ∧
      FinSet.card (FinSet.inter A (configAt allServers (tlog (cterm C')) (latestConfigIdxIn (tlog (cterm C')) N))) * 2 >
        FinSet.card (configAt allServers (tlog (cterm C')) (latestConfigIdxIn (tlog (cterm C')) N)) ∧
      ∀ S, FinSet.mem S A → S = cserver C' ∨ TSeq.len (centries C') ≤ ackIdx S (cterm C')
-- [proto] a leader whose commit index points at an entry of its own term committed it with a quorum.
invariant [leader_commit_ackq] ∀ L, pcRole L = Leader → 0 < commitIndex L →
  entryTerm (TSeq.nth (logs L) (commitIndex L)) = currentTerm L →
  ∃ C', commitHistory C' ∧ cterm C' = currentTerm L ∧ cserver C' = L ∧ TSeq.len (centries C') = commitIndex L ∧
    (∀ (X : Int), 1 ≤ X → X ≤ commitIndex L → TSeq.nth (centries C') X = TSeq.nth (logs L) X) ∧
    ∃ A, ∃ (N : Int), commitIndex L ≤ N ∧ N ≤ TSeq.len (logs L) ∧
      FinSet.card (FinSet.inter A (configAt allServers (logs L) (latestConfigIdxIn (logs L) N))) * 2 >
        FinSet.card (configAt allServers (logs L) (latestConfigIdxIn (logs L) N)) ∧
      ∀ S, FinSet.mem S A → S = L ∨ commitIndex L ≤ ackIdx S (currentTerm L)
-- [proto] a leader that created its latest configuration entry itself has committed it before cci catches up.
invariant [leader_cci] ∀ L, pcRole L = Leader → committedConfigIndex L = latestConfigIndex L →
  1 ≤ latestConfigIndex L → entryTerm (TSeq.nth (logs L) (latestConfigIndex L)) = currentTerm L →
  latestConfigIndex L ≤ commitIndex L

-- ===================== configuration lineage =====================
-- [proto] a configuration entry created in term T was preceded in tlog T by a record of term T, at or after the parent
-- configuration's index, acknowledged in term T by a quorum of the parent configuration.
invariant [config_sealed] ∀ (T K : Int), 1 ≤ K → K ≤ TSeq.len (tlog T) →
  entryKind (TSeq.nth (tlog T) K) = EntryKind.ConfigEntry → entryTerm (TSeq.nth (tlog T) K) = T →
  ∃ C', commitHistory C' ∧ cterm C' = T ∧ latestConfigIdxIn (tlog T) (K - 1) ≤ TSeq.len (centries C') ∧
    TSeq.len (centries C') < K ∧ 1 ≤ TSeq.len (centries C') ∧
    (∀ (X : Int), 1 ≤ X → X ≤ TSeq.len (centries C') → TSeq.nth (centries C') X = TSeq.nth (tlog T) X) ∧
    entryTerm (TSeq.nth (tlog T) (TSeq.len (centries C'))) = T ∧
    ∃ A, FinSet.card (FinSet.inter A (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1)))) * 2 >
           FinSet.card (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1))) ∧
      ∀ S, FinSet.mem S A → S = cserver C' ∨ TSeq.len (centries C') ≤ ackIdx S T
-- [proto] each configuration entry differs from its parent configuration by exactly one server.
invariant [config_adjacent] ∀ (T K : Int), 1 ≤ K → K ≤ TSeq.len (tlog T) →
  entryKind (TSeq.nth (tlog T) K) = EntryKind.ConfigEntry →
  ∃ X, (¬ FinSet.mem X (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1))) ∧
         entryConfig (TSeq.nth (tlog T) K) =
           FinSet.insert X (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1)))) ∨
       (FinSet.mem X (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1))) ∧
         entryConfig (TSeq.nth (tlog T) K) =
           FinSet.remove X (configAt allServers (tlog T) (latestConfigIdxIn (tlog T) (K - 1))))
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem CommittedEntriesPreserved_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub th) →
        (@cep_pw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@CommittedEntriesPreserved ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
            (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [cep_pw]
  intro hc
  have h := fun J => h_cep_pw c J hc
  refine ⟨?_, ?_⟩
  · by_cases hz : (th.centries c).length = 0
    · omega
    · have := (h ((th.centries c).length : Int) (by omega) le_rfl).1
      omega
  · conv_lhs => rw [← listSubSeq_self (th.centries c)]
    apply listSubSeq_congr_nth
    intro j h1 h2
    exact ((h j h1 h2).2).symm

@[veil]
theorem HandleReplicateResponse_NumericDomains (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@NumericDomains ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [NumericDomains]
  intro hs _ _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_NumericDomains
  have hm := h3 m hs
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := hm
  split_ifs
  · refine ⟨fun s => ?_, fun s t => h2 s t, h3, h4, h5, h6⟩
    have := h1 s
    split_ifs <;> omega
  · refine ⟨h1, fun s t => ?_, h3, h4, h5, h6⟩
    have := h2 s t
    simp only [maxI]
    split_ifs <;> omega
  · refine ⟨h1, fun s t => ?_, h3, h4, h5, h6⟩
    have := h2 s t
    simp only [maxI]
    split_ifs <;> omega
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

@[veil]
theorem LogMatching_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub th) →
        (@log_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@LogMatching ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [log_match]
  intro h1 h2 h3
  unfold minI at h2
  have hxl : k ≤ ((st.logs a).length : Int) := by split_ifs at h2 <;> omega
  have hyl : k ≤ ((st.logs b).length : Int) := by split_ifs at h2 <;> omega
  rw [if_pos ⟨h1, hxl⟩, if_pos ⟨h1, hyl⟩] at h3
  apply listSubSeq_congr_nth
  intro j hj1 hj2
  have e1 := (h_log_match a k j hj1 hj2 hxl).2
  have e2 := (h_log_match b k j hj1 hj2 hyl).2
  rw [h3] at e1
  rw [← e1, ← e2]

@[veil]
theorem StateMachineSafety_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub th) →
        (@commit_in_tlog ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@commit_elected ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
              logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
              st) →
            (@LeaderCompleteness ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited
                role_Enum logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
                electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@election_in_tlog ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                  (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited
                  role_Enum logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
                  th st) →
                (@StateMachineSafety ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                  (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited
                  role_Enum logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
                  th st) := by
  unveil_named [commit_in_tlog, commit_elected, LeaderCompleteness, election_in_tlog]
  intro ha hb
  have key : ∀ (c : commitRec) (T : ℤ), st.commitHistory c = true → th.cterm c ≤ T →
      (∃ E, st.electionHistory E = true ∧ th.eterm E = T) →
      ∀ j : ℤ, 1 ≤ j → j ≤ ((th.centries c).length : Int) →
        listNth (th.centries c) j = listNth (st.tlog T) j := by
    intro c T hc hle ⟨E, hE, hET⟩ j hj1 hj2
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 := h_LeaderCompleteness c E j hc hE hj1 hj2 (by omega)
      have h2 := h_election_in_tlog E j hE hj1 h1.1
      rw [hET] at h2
      rw [h2.2, h1.2]
    · have h2 := h_commit_in_tlog c j hc hj1 hj2
      rw [heq] at h2
      exact h2.2.symm
  obtain ⟨Ea, hEa, hEaT⟩ := h_commit_elected _ ha
  obtain ⟨Eb, hEb, hEbT⟩ := h_commit_elected _ hb
  have hcmp : ∀ T : ℤ, (∀ j : ℤ, 1 ≤ j → j ≤ ((th.centries a).length : Int) →
        listNth (th.centries a) j = listNth (st.tlog T) j) →
      (∀ j : ℤ, 1 ≤ j → j ≤ ((th.centries b).length : Int) →
        listNth (th.centries b) j = listNth (st.tlog T) j) →
      ((th.centries a).length ≤ (th.centries b).length ∧ th.centries a = listSubSeq (th.centries b) 1 ((th.centries a).length : Int)) ∨
      ((th.centries b).length ≤ (th.centries a).length ∧ th.centries b = listSubSeq (th.centries a) 1 ((th.centries b).length : Int)) := by
    intro T h1 h2
    rcases seq_prefix_cmp _ _ (st.tlog T) h1 h2 with ⟨h', e'⟩ | ⟨h', e'⟩
    · exact Or.inl ⟨by omega, e'⟩
    · exact Or.inr ⟨by omega, e'⟩
  rcases le_total (th.cterm a) (th.cterm b) with h | h
  · exact hcmp (th.cterm b)
      (key a _ ha h ⟨Eb, hEb, hEbT⟩) (key b _ hb le_rfl ⟨Eb, hEb, hEbT⟩)
  · exact hcmp (th.cterm a)
      (key a _ ha le_rfl ⟨Ea, hEa, hEaT⟩) (key b _ hb h ⟨Ea, hEa, hEaT⟩)

@[veil]
theorem HandleRequestVoteRequest_Reject_NumericDomains (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@NumericDomains ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [NumericDomains]
  intro hs _ _ _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_NumericDomains
  have hm := h3 m hs
  have hd := h1 (th.mdest m)
  have key : ∀ m1 : message, (¬th.makeMessage MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0
                      0 false 0 0 [] 0 false 0 (th.mdest m) (th.msource m) = m1 → st.sent m1 = true) →
              0 ≤ th.mterm m1 ∧ 0 ≤ th.mlastLogTerm m1 ∧ 0 ≤ th.mlastLogIndex m1 ∧ 0 ≤ th.mprevLogTerm m1 ∧ 0 ≤ th.mcommitIndex m1 ∧ 0 ≤ th.mmatchIndex m1 := by
    intro m1 hh
    by_cases heq : th.makeMessage MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0
                      0 false 0 0 [] 0 false 0 (th.mdest m) (th.msource m) = m1
    · subst heq
      have hf := ((has.2.2.1 MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m)
      obtain ⟨_, _, e3, e4, e5, _, e7, e8, e9, e10, _, e12, _, _⟩ := hf
      rw [e3, e4, e5, e8, e10, e12]
      simp only [maxI]
      split_ifs <;> omega
    · exact h3 m1 (hh heq)
  split_ifs
  · exact ⟨fun s => by have := h1 s; split_ifs <;> omega, h2, key, h4, h5, h6⟩
  · exact ⟨h1, h2, key, h4, h5, h6⟩

@[veil]
theorem ConfigurationSafety_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub th) →
        (@cci_ge_prev ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@ConfigurationSafety ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
            (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
            logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [cci_ge_prev] (assumptions := [latest_config_member, latest_config_greatest])
  intro hl
  have hc := h_cci_ge_prev s
  have key : ∀ x : ℤ, 1 ≤ x → x ≤ ((st.logs s).length : Int) →
      th.entryKind (listNth (st.logs s) x) = EntryKind.ConfigEntry →
      st.committedConfigIndex s < x →
      x = th.latestConfigIdxIn (st.logs s) ((st.logs s).length : Int) := by
    intro x hx1 hx2 hx3 hx4
    have g1 := h_latest_config_greatest (st.logs s) ((st.logs s).length : Int) x hx1 hx2 hx3 hx2
    by_contra hne
    have g2 := h_latest_config_greatest (st.logs s)
      (th.latestConfigIdxIn (st.logs s) ((st.logs s).length : Int) - 1) x hx1 hx2 hx3 (by omega)
    omega
  intro h1 h2 h3 h4 h5 h6 h7 h8
  have hm : st.committedConfigIndex s ≤ maxI (st.commitIndex s) (st.committedConfigIndex s) := by
    unfold maxI; split_ifs <;> omega
  rw [key a h1 h2 h3 (by omega), key b h4 h5 h6 (by omega)]

@[veil]
theorem ReplicateEntries_msg_ae_commit_le (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplicateEntries.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@msg_ae_commit_le ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [msg_ae_commit_le, commit_le_len, leader_tlog]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  have hf := fun a0 a1 a2 a3 a4 a6 a7 a8 a9 a11 a12 a13 => ((hM1 a0 a1 a2 a3 a4).1 a6 a7 a8 a9).1 a11 a12 a13
  intro hl hne M hM ht
  by_cases heq : th.makeMessage MsgKind.AppendEntriesRequest SubKind.Replicate (st.currentTerm i) 0 0 false
                  (st.nextIndex i j - 1)
                  (if 1 ≤ st.nextIndex i j - 1 ∧ st.nextIndex i j ≤ ↑(List.length (st.logs i)) + 1 then
                    th.entryTerm (listNth (st.logs i) (st.nextIndex i j - 1))
                  else 0)
                  (listSubSeq (st.logs i) (st.nextIndex i j) ↑(List.length (st.logs i))) (st.commitIndex i) false 0 i j = M
  · subst heq
    rw [(hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.1, (hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1,
      (hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2.1, (hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2.2.1]
    rw [h_leader_tlog i hl, hSubLen]
    have := h_commit_le_len i
    simp only [maxI]
    split_ifs <;> omega
  · exact h_msg_ae_commit_le M (hM heq) ht

@[veil]
theorem ReplicateEntries_msg_ae_match (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplicateEntries.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@msg_ae_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [msg_ae_match, leader_tlog]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  have hf := fun a0 a1 a2 a3 a4 a6 a7 a8 a9 a11 a12 a13 => ((hM1 a0 a1 a2 a3 a4).1 a6 a7 a8 a9).1 a11 a12 a13
  intro hl hne M J hM ht h0 hJ1 hJ2
  by_cases heq : th.makeMessage MsgKind.AppendEntriesRequest SubKind.Replicate (st.currentTerm i) 0 0 false
                  (st.nextIndex i j - 1)
                  (if 1 ≤ st.nextIndex i j - 1 ∧ st.nextIndex i j ≤ ↑(List.length (st.logs i)) + 1 then
                    th.entryTerm (listNth (st.logs i) (st.nextIndex i j - 1))
                  else 0)
                  (listSubSeq (st.logs i) (st.nextIndex i j) ↑(List.length (st.logs i))) (st.commitIndex i) false 0 i j = M
  · subst heq
    rw [(hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.1, (hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.1,
      (hf _ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2.1] at *
    rw [h_leader_tlog i hl]
    rw [hSubLen] at hJ2
    simp only [maxI] at hJ2
    split_ifs at hJ2 with hc
    · omega
    · refine ⟨by omega, ?_⟩
      rw [hSubNth _ _ _ _ hJ1 (by omega) (by omega) (by omega)]
      congr 1
      omega
  · exact h_msg_ae_match M J (hM heq) ht h0 hJ1 hJ2

@[veil]
theorem ProposeConfigChange_tlog_match (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tlog_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tlog_match, leader_tlog]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  clear hM1 hM2 hEl1 hEl2 hCm1 hCm2 hSetEq hCard1 hCard2 hSI1 hSI2 hSI3 hSeqExt hSubLen hSubNth hFN1 hFN2 hFN3 hLC1 hLC2 hAll hVal
  have key : ∀ (e : logEntry) (c : ℤ) (L : List logEntry), th.entryTerm e = c → st.tlog c = L →
      ∀ (new : ℤ → List logEntry), (∀ T, new T = if c = T then L ++ [e] else st.tlog T) →
      ∀ (T K J : ℤ), 1 ≤ J → J ≤ K → K ≤ ↑(new T).length →
        K ≤ ↑(new (th.entryTerm (listNth (new T) K))).length ∧
        listNth (new (th.entryTerm (listNth (new T) K))) J = listNth (new T) J := by
    intro e c L het hlt new hnew T K J hJ1 hJK hK
    by_cases hcT : c = T
    · subst hcT
      rw [hnew, if_pos rfl] at hK
      by_cases hK' : K ≤ ↑L.length
      · have e1 : listNth (new c) K = listNth L K := by rw [hnew, if_pos rfl, hApp1 L e K (by omega) hK']
        have old := h_tlog_match c K J hJ1 hJK (by rw [hlt]; exact hK')
        rw [hlt] at old
        rw [e1]
        by_cases hct : c = th.entryTerm (listNth L K)
        · rw [hnew, if_pos hct, hnew, if_pos rfl]
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, rfl⟩
        · rw [hnew (th.entryTerm (listNth L K)), if_neg hct, old.2, hnew, if_pos rfl, hApp1 L e J hJ1 (by omega)]
          exact ⟨old.1, rfl⟩
      · obtain rfl : K = ↑L.length + 1 := by simp only [List.length_append, List.length_singleton] at hK; omega
        have e1 : listNth (new c) (↑L.length + 1) = e := by rw [hnew, if_pos rfl, hApp2]
        rw [e1, het, hnew, if_pos rfl]
        refine ⟨?_, rfl⟩
        simp
    · rw [hnew, if_neg hcT] at hK
      have old := h_tlog_match T K J hJ1 hJK hK
      have e1 : new T = st.tlog T := by rw [hnew, if_neg hcT]
      rw [e1]
      by_cases hct : c = th.entryTerm (listNth (st.tlog T) K)
      · rw [hnew, if_pos hct]
        rw [← hct, hlt] at old
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
        rw [hApp1 L e J hJ1 (by omega), old.2]
      · rw [hnew, if_neg hct]
        exact old
  intro hl _ _ _ _
  exact key _ _ _ (hE1 _ _ _ _).1 (h_leader_tlog i hl) (fun T => if st.currentTerm i = T then st.logs i ++ [th.makeEntry (st.currentTerm i) EntryKind.ConfigEntry (@ite (Finset server) (s ∈ st.latestConfig i) (Classical.propDecidable _) (Finset.erase (st.latestConfig i) s) (insert s (st.latestConfig i))) th.NilValue] else st.tlog T) (fun _ => rfl)

@[veil]
theorem AdvanceCommitIndex_cep_pw (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@cep_pw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cep_pw, leader_tlog]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  intro x hl n hn hnl hx hq hterm
  rw [if_pos hn]
  intro C J hh hJ1 hJ2
  by_cases heq : th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n) = C
  · subst heq
    rw [(hCm1 _ _ _).1]
    rw [(hCm1 _ _ _).2.2] at hJ2 ⊢
    rw [hSubLen] at hJ2
    simp only [maxI] at hJ2
    split_ifs at hJ2 with hc
    · omega
    · refine ⟨by omega, ?_⟩
      rw [hSubNth _ _ _ _ hJ1 (by omega) (by omega) (by omega)]
      congr 1
      omega
  · exact h_cep_pw C J (hh heq) hJ1 hJ2

@[veil]
theorem AdvanceCommitIndex_commit_in_tlog (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_in_tlog ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_in_tlog, leader_tlog]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  intro x hl n hn hnl hx hq hterm
  rw [if_pos hn]
  intro C J hh hJ1 hJ2
  by_cases heq : th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n) = C
  · subst heq
    rw [(hCm1 _ _ _).2.1]
    rw [(hCm1 _ _ _).2.2] at hJ2 ⊢
    rw [h_leader_tlog i hl]
    rw [hSubLen] at hJ2
    simp only [maxI] at hJ2
    split_ifs at hJ2 with hc
    · omega
    · refine ⟨by omega, ?_⟩
      rw [hSubNth _ _ _ _ hJ1 (by omega) (by omega) (by omega)]
      congr 1
      omega
  · exact h_commit_in_tlog C J (hh heq) hJ1 hJ2

@[veil]
theorem HandleAppendEntriesRequest_log_match (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@log_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_log_match) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_log_match) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  intro S K J hJ hJK hK
  by_cases hS : th.mdest m = S
  case neg =>
    rw [if_neg hS] at hK ⊢
    exact h_log_match S K J hJ hJK hK
  subst hS
  rw [if_pos rfl] at hK ⊢
  rcases (show K ≤ th.mprevLogIndex m + ↑(th.mentries m).length ∨ th.mprevLogIndex m + ↑(th.mentries m).length < K by omega) with hk | hk
  · obtain ⟨hk1, hk2⟩ := hb K (by omega) hk
    obtain ⟨hj1, hj2⟩ := hb J hJ (by omega)
    rw [hk2, hj2]
    exact h_tlog_match _ K J hJ hJK hk1
  · rcases hc with hc | hc
    · subst hc
      exact h_log_match _ K J hJ hJK hK
    · omega

@[veil]
theorem AdvanceCommitIndex_commit_cur (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_cur ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_cur]
  obtain ⟨hE1, hE2, hM1, hM2, hEl1, hEl2, hCm1, hCm2, hSetEq, hCard1, hCard2, hSI1, hSI2, hSI3, hSeqExt, hApp1, hApp2, hApp3, hApp4, hSubLen, hSubNth, hFN1, hFN2, hFN3, hLC1, hLC2, hAll, hVal⟩ := has
  intro x hl n hn hnl hx hq hterm
  rw [if_pos hn]
  intro S hS
  by_cases hiS : i = S
  · subst hiS
    simp only [if_true] at hS ⊢
    refine ⟨th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n), fun h => absurd rfl h, ?_, ?_, ?_⟩
    · rw [(hCm1 _ _ _).2.1]
    · rw [(hCm1 _ _ _).2.2, hSubLen]
      simp only [maxI]
      split_ifs <;> omega
    · intro J hJ1 hJ2
      rw [(hCm1 _ _ _).2.2]
      rw [hSubNth _ _ _ _ hJ1 (by omega) (by omega) (by omega)]
      congr 1
      omega
  · rw [if_neg hiS] at hS
    simp only [if_neg hiS]
    obtain ⟨C, hC1, hC2, hC3, hC4⟩ := h_commit_cur S hS
    exact ⟨C, fun _ => hC1, hC2, hC3, hC4⟩

@[veil]
theorem HandleAppendEntriesRequest_entry_term_pos (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@entry_term_pos ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, tlog_terms_pos]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_entry_term_pos) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_entry_term_pos) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  intro S K hK1 hK
  by_cases hS : th.mdest m = S
  case neg =>
    rw [if_neg hS] at hK ⊢
    exact h_entry_term_pos S K hK1 hK
  subst hS
  rw [if_pos rfl] at hK ⊢
  rcases (show K ≤ th.mprevLogIndex m + ↑(th.mentries m).length ∨ th.mprevLogIndex m + ↑(th.mentries m).length < K by omega) with hk | hk
  · obtain ⟨hk1, hk2⟩ := hb K hK1 hk
    rw [hk2]
    exact h_tlog_terms_pos _ K hK1 hk1
  · rcases hc with hc | hc
    · subst hc
      exact h_entry_term_pos _ K hK1 hK
    · omega

@[veil]
theorem HandleAppendEntriesRequest_entry_term_le_current (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@entry_term_le_current ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, entry_term_le_current, msg_ae_prev, msg_ae_match, tlog_match, tlog_terms_le]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_entry_term_le_current) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => ?_) (fun hlogOk => ?_)
  · intro S K hK1 hK
    by_cases hS : th.mdest m = S
    case neg =>
      rw [if_neg hS]
      exact h_entry_term_le_current S K hK1 hK
    subst hS
    rw [if_pos rfl]
    have := h_entry_term_le_current _ K hK1 hK
    omega
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  intro S K hK1 hK
  by_cases hS : th.mdest m = S
  case neg =>
    rw [if_neg hS] at hK ⊢
    rw [if_neg hS]
    exact h_entry_term_le_current S K hK1 hK
  subst hS
  rw [if_pos rfl] at hK ⊢
  rw [if_pos rfl]
  rcases (show K ≤ th.mprevLogIndex m + ↑(th.mentries m).length ∨ th.mprevLogIndex m + ↑(th.mentries m).length < K by omega) with hk | hk
  · obtain ⟨hk1, hk2⟩ := hb K hK1 hk
    rw [hk2]
    exact h_tlog_terms_le _ K hK1 hk1
  · rcases hc with hc | hc
    · subst hc
      have := h_entry_term_le_current _ K hK1 hK
      omega
    · omega

@[veil]
theorem HandleAppendEntriesRequest_commit_in_tlog (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@commit_in_tlog ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, commit_in_tlog, msg_ae_commit_le]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_commit_in_tlog) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_commit_in_tlog) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (st.commitIndex (th.mdest m) < th.mcommitIndex m ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1⟩
    · left; rfl
  have hmcl := h_msg_ae_commit_le m hsent htype
  refine ml_ite_intro (fun hgt => ?_) (fun _ => h_commit_in_tlog)
  have hn' : n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length := by
    rcases hn with hn | hn
    · omega
    · exact hn.2
  intro C J hC hJ1 hJ2
  by_cases hCe : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = C
  case neg => exact h_commit_in_tlog C J (hC hCe) hJ1 hJ2
  subst hCe
  obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
  rw [hce] at hJ2 ⊢
  rw [hct]
  obtain ⟨hJn, hJe⟩ := ml_subSeq1 nl n J hJ1 hJ2
  rw [hJe]
  obtain ⟨hr1, hr2⟩ := hb J hJ1 (by omega)
  exact ⟨hr1, hr2.symm⟩

@[veil]
theorem HandleAppendEntriesRequest_commit_le_len (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@commit_le_len ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, commit_le_len, commit_cur, commit_in_tlog, msg_ae_elected, LeaderCompleteness, election_in_tlog]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_commit_le_len) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_commit_le_len) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  have hCR : ∀ C, st.commitHistory C = true → th.cterm C ≤ th.mterm m → ∀ k : ℤ, 1 ≤ k → k ≤ ↑(th.centries C).length → k ≤ ↑(st.tlog (th.mterm m)).length ∧ listNth (st.tlog (th.mterm m)) k = listNth (th.centries C) k := by
    intro C hC hle k hk1 hk2
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨E, hE, hEt⟩ := h_msg_ae_elected m hsent htype
      have h1 := h_LeaderCompleteness C E k hC hE hk1 hk2 (by rw [hEt]; exact hlt)
      have h2 := h_election_in_tlog E k hE hk1 h1.1
      rw [hEt] at h2
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
    · have := h_commit_in_tlog C k hC hk1 hk2
      rw [heq] at this; exact this
  have hold_le : @LE.le ℤ _ (st.commitIndex (th.mdest m)) (nl.length : ℤ) := by
    by_cases hpos : @LT.lt ℤ _ 0 (st.commitIndex (th.mdest m))
    · obtain ⟨C, hC, hCt, hCl, hCe⟩ := h_commit_cur _ hpos
      have hCl' : ((th.centries C).length : ℤ) = st.commitIndex (th.mdest m) := hCl
      have hle : @LE.le ℤ _ (st.commitIndex (th.mdest m)) ((st.logs (th.mdest m)).length : ℤ) := h_commit_le_len (th.mdest m)
      have := hd (th.centries C) (by omega) (fun k hk1 hk2 => ⟨(hCe k hk1 (by omega)).symm, hCR C hC (by omega) k hk1 hk2⟩)
      omega
    · omega
  intro S
  by_cases hS : th.mdest m = S
  case neg =>
    rw [if_neg hS, if_neg hS]; exact h_commit_le_len S
  subst hS
  rw [if_pos rfl, if_pos rfl]
  split
  · have := ml_minI (th.mcommitIndex m) ↑nl.length; omega
  · exact hold_le

@[veil]
theorem HandleRequestVoteRequest_FollowerReject_ack_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_FollowerReject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem Timeout_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem CompletePersistVote_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CompletePersistVote.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_GrantSameTerm_ack_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantSameTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_ack_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem ReplicateEntries_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplicateEntries.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem SendHeartbeat_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SendHeartbeat.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem AdvanceCommitIndex_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem CheckLeaderLease_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (stepDown : Bool),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckLeaderLease.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i
          stepDown)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  rename_i J T0 K hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleAppendEntriesRequest_cep_pw (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@cep_pw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, cep_pw, commit_term_le, commit_in_tlog, msg_ae_elected, LeaderCompleteness, election_in_tlog]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_cep_pw) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_cep_pw) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  have hCR : ∀ C, st.commitHistory C = true → th.cterm C ≤ th.mterm m → ∀ k : ℤ, 1 ≤ k → k ≤ ↑(th.centries C).length → k ≤ ↑(st.tlog (th.mterm m)).length ∧ listNth (st.tlog (th.mterm m)) k = listNth (th.centries C) k := by
    intro C hC hle k hk1 hk2
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨E, hE, hEt⟩ := h_msg_ae_elected m hsent htype
      have h1 := h_LeaderCompleteness C E k hC hE hk1 hk2 (by rw [hEt]; exact hlt)
      have h2 := h_election_in_tlog E k hE hk1 h1.1
      rw [hEt] at h2
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
    · have := h_commit_in_tlog C k hC hk1 hk2
      rw [heq] at this; exact this
  have hkeep : ∀ C, st.commitHistory C = true → ∀ J : ℤ, 1 ≤ J → J ≤ ↑(th.centries C).length → J ≤ ↑(if th.mdest m = th.cserver C then nl else st.logs (th.cserver C)).length ∧ listNth (if th.mdest m = th.cserver C then nl else st.logs (th.cserver C)) J = listNth (th.centries C) J := by
    intro C hC J hJ1 hJ2
    by_cases hS : th.mdest m = th.cserver C
    case neg => rw [if_neg hS]; exact h_cep_pw C J hC hJ1 hJ2
    rw [if_pos hS]
    have hct : th.cterm C ≤ th.mterm m := by
      have := h_commit_term_le C hC
      rw [← hS] at this; omega
    have hlenC : ((th.centries C).length : ℤ) ≤ ↑(st.logs (th.mdest m)).length := by
      have := h_cep_pw C _ hC (by omega) le_rfl
      rw [← hS] at this; exact this.1
    have := hd (th.centries C) hlenC (fun k hk1 hk2 => ⟨by have := h_cep_pw C k hC hk1 hk2; rw [← hS] at this; exact this.2, hCR C hC hct k hk1 hk2⟩)
    exact ⟨by omega, this.2 J hJ1 hJ2⟩
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (st.commitIndex (th.mdest m) < th.mcommitIndex m ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1⟩
    · left; rfl
  refine ml_ite_intro (fun hgt => ?_) (fun _ => fun C J hC hJ1 hJ2 => hkeep C hC J hJ1 hJ2)
  have hn' : n ≤ ↑nl.length := by
    rcases hn with hn | hn
    · omega
    · exact hn.2.2
  intro C J hC hJ1 hJ2
  by_cases hCe : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = C
  case neg => exact hkeep C (hC hCe) J hJ1 hJ2
  subst hCe
  obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
  rw [hce] at hJ2 ⊢
  rw [hcs, if_pos rfl]
  obtain ⟨hJn, hJe⟩ := ml_subSeq1 nl n J hJ1 hJ2
  exact ⟨by omega, hJe.symm⟩

@[veil]
theorem Crash_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Crash.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intro hK1 hK2
  rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    exact ⟨E, h1, h2, h3, h4⟩

@[veil]
theorem HandleRequestVoteResponse_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  split
  all_goals
    intro J T0 K hK1 hK2
    rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right
      refine ⟨E, h1, h2, ?_, h4⟩
      first
        | exact h3
        | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleReplicateResponse_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  split
  all_goals
    intro J T0 K hK1 hK2
    rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right
      refine ⟨E, h1, h2, ?_, h4⟩
      first
        | exact h3
        | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_Reject_ack_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has]
  intros
  split
  all_goals
    intro J T0 K hK1 hK2
    rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right
      refine ⟨E, h1, h2, ?_, h4⟩
      first
        | exact h3
        | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem Timeout_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_FollowerReject_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_FollowerReject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_GrantSameTerm_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantSameTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteRequest_Reject_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem ReplicateEntries_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplicateEntries.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleRequestVoteResponse_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem SendHeartbeat_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SendHeartbeat.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleReplicateResponse_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem CheckLeaderLease_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (stepDown : Bool),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckLeaderLease.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i
          stepDown)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem AdvanceCommitIndex_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i S T0 K hd hK1 hK2 hT
  rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    first
      | exact h3
      | (split <;> first | omega | (rename_i hh; subst hh; omega))

@[veil]
theorem HandleAppendEntriesRequest_commit_cur (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@commit_cur ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, commit_le_len, commit_cur, commit_in_tlog, msg_ae_elected, LeaderCompleteness, election_in_tlog]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_commit_cur) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => ?_) (fun hlogOk => ?_)
  · intro S hpos
    obtain ⟨C, hC, hCt, hCl, hCe⟩ := h_commit_cur S hpos
    refine ⟨C, hC, ?_, hCl, hCe⟩
    by_cases hS : th.mdest m = S
    · rw [if_pos hS]; subst hS; omega
    · rw [if_neg hS]; exact hCt
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  have hCR : ∀ C, st.commitHistory C = true → th.cterm C ≤ th.mterm m → ∀ k : ℤ, 1 ≤ k → k ≤ ↑(th.centries C).length → k ≤ ↑(st.tlog (th.mterm m)).length ∧ listNth (st.tlog (th.mterm m)) k = listNth (th.centries C) k := by
    intro C hC hle k hk1 hk2
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨E, hE, hEt⟩ := h_msg_ae_elected m hsent htype
      have h1 := h_LeaderCompleteness C E k hC hE hk1 hk2 (by rw [hEt]; exact hlt)
      have h2 := h_election_in_tlog E k hE hk1 h1.1
      rw [hEt] at h2
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩
    · have := h_commit_in_tlog C k hC hk1 hk2
      rw [heq] at this; exact this
  have hwit : @LT.lt ℤ _ 0 (st.commitIndex (th.mdest m)) → ∃ C, st.commitHistory C = true ∧ th.cterm C ≤ th.mterm m ∧ ((th.centries C).length : ℤ) = st.commitIndex (th.mdest m) ∧ (∀ J : ℤ, 1 ≤ J → J ≤ st.commitIndex (th.mdest m) → listNth (th.centries C) J = listNth nl J) ∧ @LE.le ℤ _ (st.commitIndex (th.mdest m)) (nl.length : ℤ) := by
    intro hpos
    obtain ⟨C, hC, hCt, hCl, hCe⟩ := h_commit_cur _ hpos
    have hCl' : ((th.centries C).length : ℤ) = st.commitIndex (th.mdest m) := hCl
    have hle : @LE.le ℤ _ (st.commitIndex (th.mdest m)) ((st.logs (th.mdest m)).length : ℤ) := h_commit_le_len (th.mdest m)
    have := hd (th.centries C) (by omega) (fun k hk1 hk2 => ⟨(hCe k hk1 (by omega)).symm, hCR C hC (by omega) k hk1 hk2⟩)
    exact ⟨C, hC, by omega, hCl', fun J hJ1 hJ2 => (this.2 J hJ1 (by omega)).symm, by omega⟩
  have hold_le : @LE.le ℤ _ (st.commitIndex (th.mdest m)) (nl.length : ℤ) := by
    by_cases hpos : @LT.lt ℤ _ 0 (st.commitIndex (th.mdest m))
    · obtain ⟨C, -, -, -, -, h⟩ := hwit hpos
      exact h
    · omega
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (@LT.lt ℤ _ (st.commitIndex (th.mdest m)) (th.mcommitIndex m) ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length ∧ (n = th.mcommitIndex m ∨ n = ↑nl.length)) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1, this.2.2⟩
    · left; rfl
  refine ml_ite_intro (fun hgt => ?_) (fun hng => ?_)
  · intro S hpos
    by_cases hS : th.mdest m = S
    case neg =>
      simp only [if_neg hS] at hpos ⊢
      obtain ⟨C, hC, hCt, hCl, hCe⟩ := h_commit_cur S hpos
      exact ⟨C, fun _ => hC, hCt, hCl, hCe⟩
    subst hS
    simp only [eq_self_iff_true, if_true] at hpos ⊢
    have hn' : n ≤ ↑nl.length := by rcases hn with hn | hn <;> omega
    obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
    refine ⟨th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n), fun h => absurd rfl h, ?_, ?_, ?_⟩
    · rw [hct]
    · rw [hce]; exact ml_len_subSeq1 nl n (by omega)
    · intro J hJ1 hJ2
      rw [hce, ml_nth_subSeq nl 1 n J hJ1 (by omega)]
      congr 1; omega
  · have hneq : n = st.commitIndex (th.mdest m) := by
      rcases hn with hn | ⟨hn1, hn2, hn3, hn4 | hn4⟩ <;> omega
    intro S hpos
    by_cases hS : th.mdest m = S
    case neg =>
      simp only [if_neg hS] at hpos ⊢
      exact h_commit_cur S hpos
    subst hS
    simp only [eq_self_iff_true, if_true] at hpos ⊢
    rw [hneq] at hpos ⊢
    obtain ⟨C, hC, hCt, hCl, hCe, -⟩ := hwit hpos
    exact ⟨C, hC, hCt, hCl, hCe⟩

@[veil]
theorem HandleAppendEntriesRequest_LeaderCompleteness (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@LeaderCompleteness ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, msg_ae_commit_le, msg_commit_rec, LeaderCompleteness]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_LeaderCompleteness) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_LeaderCompleteness) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (@LT.lt ℤ _ (st.commitIndex (th.mdest m)) (th.mcommitIndex m) ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1⟩
    · left; rfl
  have hmcl := h_msg_ae_commit_le m hsent htype
  refine ml_ite_intro (fun hgt => ?_) (fun _ => h_LeaderCompleteness)
  have hn' : n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length := by
    rcases hn with hn | hn
    · omega
    · exact hn.2
  intro C E k hC hE hk1 hk2 hlt
  by_cases hCe : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = C
  case neg => exact h_LeaderCompleteness C E k (hC hCe) hE hk1 hk2 hlt
  subst hCe
  obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
  rw [hce] at hk2 ⊢
  rw [hct] at hlt
  obtain ⟨hkn, hke⟩ := ml_subSeq1 nl n k hk1 hk2
  rw [hke]
  obtain ⟨hr1, hr2⟩ := hb k hk1 (by omega)
  obtain ⟨C2, hC2, hC2t, hC2l, hC2e⟩ := h_msg_commit_rec m hsent htype (by omega)
  have hL := h_LeaderCompleteness C2 E k hC2 hE hk1 (by omega) (by omega)
  refine ⟨hL.1, ?_⟩
  rw [hL.2, hC2e k hk1 (by omega), hr2]

@[veil]
theorem CompletePersistVote_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CompletePersistVote.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i hne hd hK1 hK2 hT
  have key := h_pending_has _ _ _ hd hK1 hK2 (by simpa [hne] using hT)
  rcases key with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    simpa [hne] using h3

@[veil]
theorem Crash_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Crash.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has]
  intros
  rename_i hne hd hK1 hK2 hT
  have key := h_pending_has _ _ _ hd hK1 hK2 (by simpa [hne] using hT)
  rcases key with h | ⟨E, h1, h2, h3, h4⟩
  · left; exact h
  · right
    refine ⟨E, h1, h2, ?_, h4⟩
    simpa [hne] using h3

@[veil]
theorem BecomeLeader_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has, tlog_elected, no_rival_quorum, elected_not_candidate, ack_le_tlog]
  intros
  rename_i g1 g2 S T0 K hd hK1 hK2 hT
  by_cases hc : st.currentTerm i = T0
  · exfalso
    have hle := h_ack_le_tlog S T0
    have hpos : 0 < List.length (st.tlog T0) := by omega
    obtain ⟨E, hE, hEt⟩ := h_tlog_elected T0 hpos
    by_cases hs : th.eserver E = i
    · apply h_elected_not_candidate E hE (by rw [hs]; exact g1)
      rw [hs]
      exact hc.trans hEt.symm
    · have := h_no_rival_quorum E i hE g1 (hc.trans hEt.symm) (Ne.symm hs)
      omega
  · rcases h_pending_has S T0 K hd hK1 hK2 hT with h | ⟨E, h1, h2, h3, h4⟩
    · left; simpa [hc] using h
    · right
      exact ⟨E, fun _ => h1, h2, h3, by simpa [hc] using h4⟩

@[veil]
theorem HandleAppendEntriesRequest_quorum_candidate_complete (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@quorum_candidate_complete ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, msg_ae_commit_le, msg_commit_rec, quorum_candidate_complete]
  intro hsent htype _
  have hdr := role_EnumClass.distinct (role := role)
  simp [distinctN, andN, distinctPairs] at hdr
  refine ml_ite_intro (fun _ => h_quorum_candidate_complete) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => ?_) (fun hlogOk => ?_)
  · intro C S J hC hS
    by_cases hSi : th.mdest m = S
    · rw [if_pos hSi] at hS; exact absurd hS hdr.1
    simp only [if_neg hSi] at hS ⊢
    exact h_quorum_candidate_complete C S J hC hS
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (@LT.lt ℤ _ (st.commitIndex (th.mdest m)) (th.mcommitIndex m) ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1⟩
    · left; rfl
  have hmcl := h_msg_ae_commit_le m hsent htype
  refine ml_ite_intro (fun hgt => ?_) (fun _ => ?_)
  · have hn' : n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length := by
      rcases hn with hn | hn
      · omega
      · exact hn.2
    intro C S J hC hS
    by_cases hSi : th.mdest m = S
    · rw [if_pos hSi] at hS; exact absurd hS hdr.1
    simp only [if_neg hSi] at hS ⊢
    intro hlt hq hJ1 hJ2
    by_cases hCe : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = C
    case neg => exact h_quorum_candidate_complete C S J (hC hCe) hS hlt hq hJ1 hJ2
    subst hCe
    obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
    rw [hce] at hJ2 ⊢
    rw [hct] at hlt
    obtain ⟨hkn, hke⟩ := ml_subSeq1 nl n J hJ1 hJ2
    rw [hke]
    obtain ⟨hr1, hr2⟩ := hb J hJ1 (by omega)
    obtain ⟨C2, hC2, hC2t, hC2l, hC2e⟩ := h_msg_commit_rec m hsent htype (by omega)
    have hL := h_quorum_candidate_complete C2 S J hC2 hS (by omega) hq hJ1 (by omega)
    refine ⟨hL.1, ?_⟩
    rw [hL.2, hC2e J hJ1 (by omega), hr2]
  · intro C S J hC hS
    by_cases hSi : th.mdest m = S
    · rw [if_pos hSi] at hS; exact absurd hS hdr.1
    simp only [if_neg hSi] at hS ⊢
    exact h_quorum_candidate_complete C S J hC hS

@[veil]
theorem HandleAppendEntriesRequest_cci_ge_prev (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@cci_ge_prev ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cci_ge_prev]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_cci_ge_prev) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_cci_ge_prev) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  intro S
  by_cases hS : th.mdest m = S
  case neg =>
    simp only [if_neg hS]; exact h_cci_ge_prev S
  subst hS
  simp only [eq_self_iff_true, if_true]
  have hL := hlcm nl ↑nl.length
  have hP := hlcm nl (th.latestConfigIdxIn nl ↑nl.length - 1)
  have hPL : th.latestConfigIdxIn nl (th.latestConfigIdxIn nl ↑nl.length - 1) ≤ th.latestConfigIdxIn nl ↑nl.length := by
    by_cases h0 : th.latestConfigIdxIn nl (th.latestConfigIdxIn nl ↑nl.length - 1) = 0
    · rw [h0]
      by_cases h0' : th.latestConfigIdxIn nl ↑nl.length = 0
      · omega
      · have := (hL h0').1.1; omega
    · have := (hP h0).2; omega
  have hmx := ml_maxI (th.latestConfigIdxIn nl (th.latestConfigIdxIn nl ↑nl.length - 1)) (minI (st.committedConfigIndex (th.mdest m)) (th.latestConfigIdxIn nl ↑nl.length))
  split_ifs <;> omega

@[veil]
theorem ClientRequest_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has, pending_follower, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 S T0 K hd hK1 hK2 hT
  have hne : i ≠ S := by
    rintro rfl
    have hf := h_pending_follower i hd
    have h := g2.symm.trans hf
    have hdist := role_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hdist
    simp_all
  simp only [if_neg hne]
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    have hle := h_ack_le_tlog S T0
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_pending_has S T0 K hd hK1 hK2 hT with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [h2 X hX1 hX2, ht, frame_nth_append _ _ _ hX1 (by omega)]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    exact h_pending_has S T0 K hd hK1 hK2 hT

@[veil]
theorem ProposeConfigChange_pending_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has, pending_follower, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 S T0 K hd hK1 hK2 hT
  have hne : i ≠ S := by
    rintro rfl
    have hf := h_pending_follower i hd
    have h := g1.symm.trans hf
    have hdist := role_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hdist
    simp_all
  simp only [if_neg hne]
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    have hle := h_ack_le_tlog S T0
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_pending_has S T0 K hd hK1 hK2 hT with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [h2 X hX1 hX2, ht, frame_nth_append _ _ _ hX1 (by omega)]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    exact h_pending_has S T0 K hd hK1 hK2 hT

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has, ack_has]
  intros
  rename_i g1 g2 g3 g4 g5 g6 S T0 K hd hK1 hK2 hT
  by_cases hs : th.mdest m = S
  · subst hs
    simp only [↓reduceIte] at hT ⊢
    rcases h_ack_has _ T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right; exact ⟨E, h1, h2, by omega, h4⟩
  · simp only [if_neg hs] at hT ⊢
    have hd' : st.pendingVoteDef S = true := by simpa [hs] using hd
    exact h_pending_has S T0 K hd' hK1 hK2 hT

@[veil]
theorem BecomeLeader_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has, tlog_elected, no_rival_quorum, elected_not_candidate, ack_le_tlog]
  intros
  rename_i g1 g2 J T0 K hK1 hK2
  by_cases hc : st.currentTerm i = T0
  · exfalso
    have hle := h_ack_le_tlog J T0
    have hpos : 0 < List.length (st.tlog T0) := by omega
    obtain ⟨E, hE, hEt⟩ := h_tlog_elected T0 hpos
    by_cases hs : th.eserver E = i
    · apply h_elected_not_candidate E hE (by rw [hs]; exact g1)
      rw [hs]
      exact hc.trans hEt.symm
    · have := h_no_rival_quorum E i hE g1 (hc.trans hEt.symm) (Ne.symm hs)
      omega
  · rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; simpa [hc] using h
    · right
      exact ⟨E, fun _ => h1, h2, h3, by simpa [hc] using h4⟩

@[veil]
theorem HandleAppendEntriesRequest_NumericDomains (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@NumericDomains ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [NumericDomains, log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, tlog_terms_pos]
  intro hsent htype _
  obtain ⟨-, -, hmr, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := h_NumericDomains
  have hmt := (hC m hsent).1
  have hmc := (hC m hsent).2.2.2.2.1
  refine ml_ite_intro (fun h0 => ?_) (fun h1 => ?_)
  · refine ⟨hA, hB, ?_, hD, hE, hF⟩
    intro M hM
    by_cases hs : st.sent M = true
    · exact hC M hs
    · have hMe := Classical.not_not.mp (mt hM hs)
      subst hMe
      obtain ⟨-, -, r2, r3, r4, -, -, r7, -, r9, -, r11, -, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (st.currentTerm (th.mdest m)) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m)
      rw [r2, r3, r4, r7, r9, r11]
      exact ⟨(hA _).1, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _⟩
  refine ml_ite_intro (fun h0 => ?_) (fun hlogOk => ?_)
  · refine ⟨?_, hB, ?_, hD, hE, hF⟩
    · intro s
      by_cases hs : th.mdest m = s
      · subst hs; simp only [eq_self_iff_true, if_true]; exact ⟨hmt, (hA _).2⟩
      · simp only [if_neg hs]; exact hA s
    · intro M hM
      by_cases hs : st.sent M = true
      · exact hC M hs
      · have hMe := Classical.not_not.mp (mt hM hs)
        subst hMe
        obtain ⟨-, -, r2, r3, r4, -, -, r7, -, r9, -, r11, -, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (th.mterm m) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m)
        rw [r2, r3, r4, r7, r9, r11]
        exact ⟨hmt, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _⟩
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hnn : ∀ (s : List logEntry) (b : ℤ), 0 ≤ th.latestConfigIdxIn s b := by
    intro s b
    by_cases h : th.latestConfigIdxIn s b = 0
    · omega
    · have := (hlcm s b h).1.1; omega
  have hn0 : 0 ≤ n := by
    subst hnd; split
    · have := ml_minI (th.mcommitIndex m) ↑nl.length; omega
    · exact (hA _).2.1
  split
  all_goals refine ⟨?_, hB, ?_, ?_, hE, ?_⟩
  all_goals first
    | exact hF
    | (intro c hc
       by_cases hce : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = c
       · subst hce; rw [(hcr _ _ _).2.1]; exact hmt
       · exact hF c (hc hce))
    | (intro s
       by_cases hs : th.mdest m = s
       · subst hs; simp only [eq_self_iff_true, if_true]
         refine ⟨hmt, hn0, (hA _).2.2.1, (hA _).2.2.2.1, ?_, hnn _ _⟩
         have := ml_maxI (th.latestConfigIdxIn nl (th.latestConfigIdxIn nl ↑nl.length - 1)) (minI (st.committedConfigIndex (th.mdest m)) (th.latestConfigIdxIn nl ↑nl.length))
         have := hnn nl (th.latestConfigIdxIn nl ↑nl.length - 1)
         have := hnn nl ↑nl.length
         split_ifs <;> omega
       · simp only [if_neg hs]; exact hA s)
    | (intro M hM
       by_cases hs : st.sent M = true
       · exact hC M hs
       · have hMe := Classical.not_not.mp (mt hM hs)
         subst hMe
         obtain ⟨-, -, r2, r3, r4, -, -, r7, -, r9, -, r11, -, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (th.mterm m) 0 0).1 0 0 [] 0).2 (th.mprevLogIndex m + ↑(th.mentries m).length) (th.mdest m) (th.msource m)
         rw [r2, r3, r4, r7, r9, r11]
         exact ⟨hmt, le_refl _, le_refl _, le_refl _, le_refl _, by omega⟩)
    | (intro s k hk1 hk2
       by_cases hs : th.mdest m = s
       · subst hs; simp only [eq_self_iff_true, if_true] at hk2 ⊢
         rcases (show k ≤ th.mprevLogIndex m + ↑(th.mentries m).length ∨ th.mprevLogIndex m + ↑(th.mentries m).length < k by omega) with hk | hk
         · obtain ⟨hk1', hk2'⟩ := hb k hk1 hk
           rw [hk2']
           have := h_tlog_terms_pos _ k hk1 hk1'
           omega
         · rcases hc with hc | hc
           · subst hc; exact hD _ k hk1 hk2
           · omega
       · simp only [if_neg hs] at hk2 ⊢; exact hD s k hk1 hk2)

@[veil]
theorem ClientRequest_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 J T0 K hK1 hK2
  have hle := h_ack_le_tlog J T0
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_ack_has J T0 K hK1 hK2 with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      by_cases hij : i = J
      · subst hij
        simp only [↓reduceIte]
        refine ⟨by rw [frame_len_append]; omega, fun X hX1 hX2 => ?_⟩
        first
          | trivial
          | (rw [frame_nth_append _ _ _ hX1 (by omega)]
             rw [h2 X hX1 hX2, ht])
      · simp only [if_neg hij]
        refine ⟨h1, fun X hX1 hX2 => ?_⟩
        rw [frame_nth_append _ _ _ hX1 (by omega)]
        rw [h2 X hX1 hX2, ht]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    rcases h_ack_has J T0 K hK1 hK2 with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      by_cases hij : i = J
      · subst hij
        simp only [↓reduceIte]
        refine ⟨by rw [frame_len_append]; omega, fun X hX1 hX2 => ?_⟩
        rw [frame_nth_append _ _ _ hX1 (by omega)]
        exact h2 X hX1 hX2
      · simp only [if_neg hij]
        exact ⟨h1, h2⟩
    · right
      exact ⟨E, h1, h2, h3, h4⟩

@[veil]
theorem HandleAppendEntriesRequest_ack_nonneg (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_nonneg ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_nonneg]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_ack_nonneg) (fun _ => ml_ite_intro (fun _ => h_ack_nonneg) (fun _ => ?_))
  intro J T
  have := h_ack_nonneg J T
  have := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
  have := h_ack_nonneg (th.mdest m) (th.mterm m)
  split_ifs <;> omega

@[veil]
theorem ProposeConfigChange_ack_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 J T0 K hK1 hK2
  have hle := h_ack_le_tlog J T0
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_ack_has J T0 K hK1 hK2 with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      by_cases hij : i = J
      · subst hij
        simp only [↓reduceIte]
        refine ⟨by rw [frame_len_append]; omega, fun X hX1 hX2 => ?_⟩
        first
          | trivial
          | (rw [frame_nth_append _ _ _ hX1 (by omega)]
             rw [h2 X hX1 hX2, ht])
      · simp only [if_neg hij]
        refine ⟨h1, fun X hX1 hX2 => ?_⟩
        rw [frame_nth_append _ _ _ hX1 (by omega)]
        rw [h2 X hX1 hX2, ht]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    rcases h_ack_has J T0 K hK1 hK2 with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      by_cases hij : i = J
      · subst hij
        simp only [↓reduceIte]
        refine ⟨by rw [frame_len_append]; omega, fun X hX1 hX2 => ?_⟩
        rw [frame_nth_append _ _ _ hX1 (by omega)]
        exact h2 X hX1 hX2
      · simp only [if_neg hij]
        exact ⟨h1, h2⟩
    · right
      exact ⟨E, h1, h2, h3, h4⟩

@[veil]
theorem HandleAppendEntriesRequest_ack_le_tlog (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_le_tlog ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_le_tlog, entry_term_pos, msg_ae_prev, msg_ae_match]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_ack_le_tlog) (fun _ => ml_ite_intro (fun _ => h_ack_le_tlog) (fun hlogOk => ?_))
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hPR : th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(st.tlog (th.mterm m)).length := by
    by_cases hl : (th.mentries m).length = 0
    · rcases hprevc with h | ⟨h1', h2', h3'⟩
      · omega
      · have hpos := h_entry_term_pos _ _ h1' h2'
        have := h_msg_ae_prev m hsent htype h1' (by omega)
        omega
    · exact (hents (↑(th.mentries m).length) (by omega) le_rfl).1
  intro J T
  split_ifs with h
  · obtain ⟨-, rfl⟩ := h
    have := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
    have := h_ack_le_tlog (th.mdest m) (th.mterm m)
    omega
  · exact h_ack_le_tlog J T

@[veil]
theorem HandleRequestVoteResponse_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem HandleRequestVoteRequest_FollowerReject_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_FollowerReject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem HandleRequestVoteRequest_Reject_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem ReplicateEntries_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplicateEntries.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem SendHeartbeat_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (j : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SendHeartbeat.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i j)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem HandleReplicateResponse_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem AdvanceCommitIndex_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem CheckLeaderLease_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (stepDown : Bool),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckLeaderLease.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i
          stepDown)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem Crash_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Crash.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intro hK1 hK2 hT hv
  exact h_vote_has _ _ _ _ _ hK1 hK2 hT hv

@[veil]
theorem HandleAppendEntriesRequest_msg_ae_resp (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@msg_ae_resp ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [msg_ae_resp]
  intro hsent htype _
  obtain ⟨-, -, hmr, -⟩ := has
  refine ml_ite_intro (fun h0 => ?_) (fun h1 => ml_ite_intro (fun h2 => ?_) (fun hlogOk => ?_))
  · intro M hM ht hs
    by_cases hsM : st.sent M = true
    · exact h_msg_ae_resp M hsM ht hs
    · have hMe := Classical.not_not.mp (mt hM hsM)
      subst hMe
      obtain ⟨-, -, -, -, -, -, -, -, -, -, r10, -, -, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (st.currentTerm (th.mdest m)) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m)
      rw [r10] at hs; exact absurd hs (by simp)
  · intro M hM ht hs
    by_cases hsM : st.sent M = true
    · exact h_msg_ae_resp M hsM ht hs
    · have hMe := Classical.not_not.mp (mt hM hsM)
      subst hMe
      obtain ⟨-, -, -, -, -, -, -, -, -, -, r10, -, -, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (th.mterm m) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m)
      rw [r10] at hs; exact absurd hs (by simp)
  · intro M hM ht hs
    have hge := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
    by_cases hsM : st.sent M = true
    · have := h_msg_ae_resp M hsM ht hs
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [← h1, ← h2] at this
        omega
      · exact this
    · have hMe := Classical.not_not.mp (mt hM hsM)
      subst hMe
      obtain ⟨-, -, r2, -, -, -, -, -, -, -, -, r11, r12, -⟩ := ((hmr MsgKind.AppendEntriesResponse (th.msubtype m) (th.mterm m) 0 0).1 0 0 [] 0).2 (th.mprevLogIndex m + ↑(th.mentries m).length) (th.mdest m) (th.msource m)
      rw [r2, r11, r12, if_pos ⟨rfl, rfl⟩]
      omega

@[veil]
theorem HandleAppendEntriesRequest_match_le_ack (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@match_le_ack ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [match_le_ack]
  intro hsent htype _
  have hdr := role_EnumClass.distinct (role := role)
  simp [distinctN, andN, distinctPairs] at hdr
  refine ml_ite_intro (fun h0 => h_match_le_ack) (fun h1 => ml_ite_intro (fun h2 => ?_) (fun hlogOk => ?_))
  · intro L S hL
    by_cases hLi : th.mdest m = L
    · rw [if_pos hLi] at hL; exact absurd hL (by first | exact hdr.1 | exact hdr.2.1 | exact hdr.2.2)
    · simp only [if_neg hLi] at hL ⊢; exact h_match_le_ack L S hL
  · intro L S hL
    by_cases hLi : th.mdest m = L
    · rw [if_pos hLi] at hL; exact absurd hL (by first | exact hdr.1 | exact hdr.2.1 | exact hdr.2.2)
    · simp only [if_neg hLi] at hL ⊢
      have := h_match_le_ack L S hL
      split_ifs with h
      · obtain ⟨rfl, h2'⟩ := h
        have h2'' := h2' hLi
        rw [← h2''] at this
        have := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
        omega
      · exact this

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem BecomeLeader_no_rival_quorum (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@no_rival_quorum ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [no_rival_quorum, quorum_candidate_complete, votes_granted, voted_unique, log_match, cand_log_lt, config_sealed, config_adjacent, latest_cfg, latest_cfg_idx, tlog_terms_le]
  have hd := (distinctN_pairwise_neq _).mp (role_EnumClass.distinct (role := role))
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
    List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hd
  rcases has with ⟨_, _, _, _, hEread, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
  intro hcand hq E C hE hC hterm hne
  by_cases hiC : i = C
  · subst hiC
    rw [if_pos rfl] at hC
    exact (hd.2 hC.symm).elim
  · rw [if_neg hiC] at hC
    by_cases hEq : th.makeElection i (st.currentTerm i) (st.logs i) = E
    · subst hEq
      obtain ⟨hes, het, _⟩ := hEread i (st.currentTerm i) (st.logs i)
      rw [hes] at hne
      rw [het] at hterm
      by_contra hqC
      push_neg at hqC
      have hqi := hq
      have hqC' := hqC
      rw [h_latest_cfg i, h_latest_cfg_idx i] at hqi
      rw [h_latest_cfg C, h_latest_cfg_idx C] at hqC'
      obtain ⟨x, hx1, hx2⟩ := deep_lineage_sym th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig
        th.allServers th.latestConfigIdxIn st.tlog
        (fun s n => ∃ C', st.commitHistory C' = true ∧ th.cterm C' = s ∧ ((th.centries C').length : ℤ) = n ∧
          ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth (th.centries C') X = listNth (st.tlog s) X)
        hm hg h_tlog_terms_le h_config_adjacent
        (fun T K h1 h2 h3 h4 => by
          obtain ⟨C', hc, hct, hl1, hl2, hl3, hag, hterm', _⟩ := h_config_sealed T K h1 h2 h3 h4
          exact ⟨_, hl1, hl2, hl3, hterm', C', hc, hct, rfl, hag⟩)
        (st.currentTerm i) (st.logs i) (st.logs C)
        (h_log_match i) (h_log_match C)
        (fun K h1 h2 => h_cand_log_lt i K hcand h1 h2)
        (fun K h1 h2 => by rw [← hterm]; exact h_cand_log_lt C K hC h1 h2)
        (fun s n hs hP => by
          obtain ⟨C', hc, hct, hl, hag⟩ := hP
          have hlt : th.cterm C' < st.currentTerm i := by rw [hct]; exact hs
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · exact (h_quorum_candidate_complete C' i n hc hcand hlt hq hn (by omega)).1
            · omega
          · rw [(h_quorum_candidate_complete C' i X hc hcand hlt hq h1 (by omega)).2, hag X h1 h2])
        (fun s n hs hP => by
          obtain ⟨C', hc, hct, hl, hag⟩ := hP
          have hlt : th.cterm C' < st.currentTerm C := by rw [hct, hterm]; exact hs
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · exact (h_quorum_candidate_complete C' C n hc hC hlt hqC hn (by omega)).1
            · omega
          · rw [(h_quorum_candidate_complete C' C X hc hC hlt hqC h1 (by omega)).2, hag X h1 h2])
        _ _ hqi hqC'
      have v1 := h_votes_granted i x (by rw [hcand]; exact fun h => hd.1.1 h.symm) hx1
      have v2 := h_votes_granted C x (by rw [hC]; exact fun h => hd.1.1 h.symm) hx2
      rw [hterm] at v2
      exact hiC (h_voted_unique x _ i C v1 v2)
    · exact h_no_rival_quorum E C (hE hEq) hC hterm hne

@[veil]
theorem HandleRequestVoteRequest_GrantSameTerm_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantSameTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, ack_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  by_cases hn : th.mdest m = J ∧ th.mterm m = T
  · have hn' := hn
    obtain ⟨hij, hT'⟩ := hn
    subst hij
    rw [if_pos hn']
    rcases h_ack_has (th.mdest m) T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right; exact ⟨E, h1, h2, by omega, h4⟩
  · have hv' : st.voted J T C = true := hv (fun a b => absurd ⟨a, b⟩ hn)
    rw [if_neg hn]
    exact h_vote_has J T0 K T C hK1 hK2 hT hv'

@[veil]
theorem HandleAppendEntriesRequest_config_sealed (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@config_sealed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [config_sealed]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_config_sealed) (fun _ => ml_ite_intro (fun _ => h_config_sealed) (fun _ => ?_))
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  refine ml_ite_intro (fun _ => ?_) (fun _ => ?_)
  all_goals
    intro T K h1 h2 h3 h4
    obtain ⟨C', hC', ht, hlo, hlt, hge, hX, hte, A, hq, hA⟩ := h_config_sealed T K h1 h2 h3 h4
    refine ⟨C', by first | exact fun _ => hC' | exact hC', ht, hlo, hlt, hge, hX, hte, A, hq, fun S hS => ?_⟩
    rcases hA S hS with h | h
    · exact Or.inl h
    · right
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc
        have := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
        omega
      · exact h

@[veil]
theorem CompletePersistVote_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CompletePersistVote.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, pending_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  by_cases hn : i = J ∧ st.pendingVoteTerm i = T
  · have hn' := hn
    obtain ⟨hij, hT'⟩ := hn
    subst hij
    rw [if_pos hn']
    rcases h_pending_has i T0 K ‹st.pendingVoteDef i = true› hK1 hK2 (by rw [hT']; exact hT) with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right
      refine ⟨E, h1, h2, ?_, h4⟩
      rw [← hT']
      exact h3
  · have hv' : st.voted J T C = true := hv (fun a b => absurd ⟨a, b⟩ hn)
    rw [if_neg hn]
    exact h_vote_has J T0 K T C hK1 hK2 hT hv'

@[veil]
theorem Timeout_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, ack_has]
  intros
  rename_i J T0 K T C hK1 hK2 hT hv
  by_cases hn : i = J ∧ st.currentTerm i + 1 = T
  · have hn' := hn
    obtain ⟨hij, hT'⟩ := hn
    subst hij
    rw [if_pos hn']
    rcases h_ack_has i T0 K hK1 hK2 with h | ⟨E, h1, h2, h3, h4⟩
    · left; exact h
    · right
      refine ⟨E, h1, h2, ?_, h4⟩
      rw [← hT']
      exact Int.le_add_one h3
  · have hv' : st.voted J T C = true := hv (fun a b => absurd ⟨a, b⟩ hn)
    rw [if_neg hn]
    exact h_vote_has J T0 K T C hK1 hK2 hT hv'

@[veil]
theorem HandleAppendEntriesRequest_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intro hsent htype _
  have hdr := role_EnumClass.distinct (role := role)
  simp [distinctN, andN, distinctPairs] at hdr
  refine ml_ite_intro (fun _ => h_leader_commit_ackq) (fun _ => ml_ite_intro (fun _ => ?_) (fun _ => ?_))
  on_goal 2 =>
    generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
    generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
    refine ml_ite_intro (fun _ => ?_) (fun _ => ?_)
  all_goals
    intro L hL
    by_cases hLi : th.mdest m = L
    · rw [if_pos hLi] at hL; exact absurd hL (by first | exact hdr.1 | exact hdr.2.1 | exact hdr.2.2)
    · simp only [if_neg hLi] at hL ⊢
      intro h1 h2
      obtain ⟨C', hC', ht, hs, hl, hX, A, N, hN1, hN2, hq, hA⟩ := h_leader_commit_ackq L hL h1 h2
      refine ⟨C', by first | exact fun _ => hC' | exact hC', ht, hs, hl, hX, A, N, hN1, hN2, hq, fun S hS => ?_⟩
      rcases hA S hS with h | h
      · exact Or.inl h
      · right
        try split_ifs with hc
        all_goals first
          | exact h
          | (obtain ⟨rfl, h2'⟩ := hc
             have e : th.mterm m = st.currentTerm L := by first | exact h2' | exact h2' hLi
             rw [← e] at h
             have := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
             omega)

@[veil]
theorem ClientRequest_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 J T0 K T C hK1 hK2 hT hv
  have hle := h_ack_le_tlog J T0
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_vote_has J T0 K T C hK1 hK2 hT hv with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [frame_nth_append _ _ _ hX1 (by omega)]
      rw [h2 X hX1 hX2, ht]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem BecomeLeader_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, tlog_elected, no_rival_quorum, elected_not_candidate, ack_le_tlog]
  intros
  rename_i g1 g2 J T0 K T C hK1 hK2 hT hv
  by_cases hc : st.currentTerm i = T0
  · exfalso
    have hle := h_ack_le_tlog J T0
    have hpos : 0 < List.length (st.tlog T0) := by omega
    obtain ⟨E, hE, hEt⟩ := h_tlog_elected T0 hpos
    by_cases hs : th.eserver E = i
    · apply h_elected_not_candidate E hE (by rw [hs]; exact g1)
      rw [hs]
      exact hc.trans hEt.symm
    · have := h_no_rival_quorum E i hE g1 (hc.trans hEt.symm) (Ne.symm hs)
      omega
  · rcases h_vote_has J T0 K T C hK1 hK2 hT hv with h | ⟨E, h1, h2, h3, h4⟩
    · left; simpa [hc] using h
    · right
      exact ⟨E, fun _ => h1, h2, h3, by simpa [hc] using h4⟩

@[veil]
theorem ProposeConfigChange_vote_has (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 J T0 K T C hK1 hK2 hT hv
  have hle := h_ack_le_tlog J T0
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    rw [ht] at hle
    simp only [if_pos hc]
    rcases h_vote_has J T0 K T C hK1 hK2 hT hv with ⟨h1, h2⟩ | ⟨E, h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [frame_nth_append _ _ _ hX1 (by omega)]
      rw [h2 X hX1 hX2, ht]
    · right
      refine ⟨E, h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc]
    exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem HandleAppendEntriesRequest_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match, msg_ae_commit_le, msg_commit_rec, commit_ackq]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_commit_ackq) (fun h1 => ?_)
  refine ml_ite_intro (fun _ => h_commit_ackq) (fun hlogOk => ?_)
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  generalize hnd : (@ite ℤ (st.commitIndex (th.mdest m) < th.mcommitIndex m) _ _ _) = n
  have hn : n = st.commitIndex (th.mdest m) ∨ (@LT.lt ℤ _ (st.commitIndex (th.mdest m)) (th.mcommitIndex m) ∧ n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length) := by
    subst hnd
    split
    · right; have := ml_minI (th.mcommitIndex m) ↑nl.length; exact ⟨by assumption, this.1, this.2.1⟩
    · left; rfl
  have hmcl := h_msg_ae_commit_le m hsent htype
  have hge := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
  refine ml_ite_intro (fun hgt => ?_) (fun _ => ?_)
  · have hn' : n ≤ th.mcommitIndex m ∧ n ≤ ↑nl.length := by
      rcases hn with hn | hn
      · omega
      · exact hn.2
    intro C hC hpos
    by_cases hCe : th.makeCommit (th.mdest m) (th.mterm m) (listSubSeq nl 1 n) = C
    · subst hCe
      obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (th.mterm m) (listSubSeq nl 1 n)
      rw [hce] at hpos ⊢
      rw [hct]
      have hn1 := (ml_subSeq1 nl n 1 le_rfl (by omega)).1
      have hlenC := ml_len_subSeq1 nl n (by omega)
      obtain ⟨C2, hC2, hC2t, hC2l, hC2e⟩ := h_msg_commit_rec m hsent htype (by omega)
      obtain ⟨C', hC', ht', hl', hX', hte', A, N, hN1, hN2, hq, hA⟩ := h_commit_ackq C2 hC2 (by omega)
      refine ⟨C', fun _ => hC', by omega, by omega, ?_, hte', A, N, hN1, hN2, hq, fun S hS => ?_⟩
      · intro X hX1 hX2
        rw [hX' X hX1 (by omega), hC2e X hX1 (by omega)]
        obtain ⟨-, hXe⟩ := ml_subSeq1 nl n X hX1 hX2
        rw [hXe]; exact ((hb X hX1 (by omega)).2).symm
      · rcases hA S hS with h | h
        · exact Or.inl h
        · right
          split_ifs with hc
          · obtain ⟨rfl, hc2⟩ := hc
            rw [← hc2] at h
            omega
          · exact h
    · obtain ⟨C', hC', ht', hl', hX', hte', A, N, hN1, hN2, hq, hA⟩ := h_commit_ackq C (hC hCe) hpos
      refine ⟨C', fun _ => hC', ht', hl', hX', hte', A, N, hN1, hN2, hq, fun S hS => ?_⟩
      rcases hA S hS with h | h
      · exact Or.inl h
      · right
        split_ifs with hc
        · obtain ⟨rfl, hc2⟩ := hc
          rw [← hc2] at h
          omega
        · exact h
  · intro C hC hpos
    obtain ⟨C', hC', ht', hl', hX', hte', A, N, hN1, hN2, hq, hA⟩ := h_commit_ackq C hC hpos
    refine ⟨C', hC', ht', hl', hX', hte', A, N, hN1, hN2, hq, fun S hS => ?_⟩
    rcases hA S hS with h | h
    · exact Or.inl h
    · right
      split_ifs with hc
      · obtain ⟨rfl, hc2⟩ := hc
        rw [← hc2] at h
        omega
      · exact h

@[veil]
theorem Timeout_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intros
  rename_i L hL h0 hT
  by_cases hiL : i = L
  · exfalso
    have hdist := role_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hdist
    rw [if_pos hiL] at hL
    first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
  · simp only [if_neg hiL] at hL hT ⊢
    exact h_leader_commit_ackq L hL h0 hT

@[veil]
theorem HandleRequestVoteRequest_Reject_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intros
  split
  all_goals
    intro L hL h0 hT
    first
      | (by_cases hiL : th.mdest m = L
         · exfalso
           have hdist := role_Enum.distinct
           simp [distinctN, distinctPairs, andN] at hdist
           rw [if_pos hiL] at hL
           first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
         · simp only [if_neg hiL] at hL hT ⊢
           exact h_leader_commit_ackq L hL h0 hT)
      | exact h_leader_commit_ackq L hL h0 hT

@[veil]
theorem HandleAppendEntriesRequest_vote_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@vote_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vote_has, voted_le_term]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_vote_has) (fun h1 => ml_ite_intro (fun _ => h_vote_has) (fun _ => ?_))
  intro J T0 K T C hK1 hK2 hT hv
  split_ifs at hK2 with hc
  · obtain ⟨rfl, rfl⟩ := hc
    have := h_voted_le_term _ _ _ hv
    omega
  · exact h_vote_has J T0 K T C hK1 hK2 hT hv

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intros
  first
    | (rename_i L hL h0 hT
       by_cases hiL : th.mdest m = L
       · exfalso
         have hdist := role_Enum.distinct
         simp [distinctN, distinctPairs, andN] at hdist
         rw [if_pos hiL] at hL
         first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
       · simp only [if_neg hiL] at hL hT ⊢
         exact h_leader_commit_ackq L hL h0 hT)
    | (split
       all_goals
         intro L hL h0 hT
         first
           | (by_cases hiL : th.mdest m = L
              · exfalso
                have hdist := role_Enum.distinct
                simp [distinctN, distinctPairs, andN] at hdist
                rw [if_pos hiL] at hL
                first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
              · simp only [if_neg hiL] at hL hT ⊢
                exact h_leader_commit_ackq L hL h0 hT)
           | exact h_leader_commit_ackq L hL h0 hT)

@[veil]
theorem HandleRequestVoteResponse_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intros
  first
    | (rename_i L hL h0 hT
       by_cases hiL : th.mdest m = L
       · exfalso
         have hdist := role_Enum.distinct
         simp [distinctN, distinctPairs, andN] at hdist
         rw [if_pos hiL] at hL
         first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
       · simp only [if_neg hiL] at hL hT ⊢
         exact h_leader_commit_ackq L hL h0 hT)
    | (split
       all_goals
         intro L hL h0 hT
         first
           | (by_cases hiL : th.mdest m = L
              · exfalso
                have hdist := role_Enum.distinct
                simp [distinctN, distinctPairs, andN] at hdist
                rw [if_pos hiL] at hL
                first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
              · simp only [if_neg hiL] at hL hT ⊢
                exact h_leader_commit_ackq L hL h0 hT)
           | exact h_leader_commit_ackq L hL h0 hT)

@[veil]
theorem HandleReplicateResponse_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intros
  first
    | (rename_i L hL h0 hT
       by_cases hiL : th.mdest m = L
       · exfalso
         have hdist := role_Enum.distinct
         simp [distinctN, distinctPairs, andN] at hdist
         rw [if_pos hiL] at hL
         first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
       · simp only [if_neg hiL] at hL hT ⊢
         exact h_leader_commit_ackq L hL h0 hT)
    | (split
       all_goals
         intro L hL h0 hT
         first
           | (by_cases hiL : th.mdest m = L
              · exfalso
                have hdist := role_Enum.distinct
                simp [distinctN, distinctPairs, andN] at hdist
                rw [if_pos hiL] at hL
                first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
              · simp only [if_neg hiL] at hL hT ⊢
                exact h_leader_commit_ackq L hL h0 hT)
           | exact h_leader_commit_ackq L hL h0 hT)

@[veil]
theorem Crash_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Crash.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq]
  intro hL h0 hT
  by_cases hiL : i = L
  · exfalso
    rw [if_pos hiL] at h0
    exact lt_irrefl _ h0
  · simp only [if_neg hiL] at hL h0 hT ⊢
    exact h_leader_commit_ackq L hL h0 hT

@[veil]
theorem Timeout_election_votes (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@election_votes ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [election_votes]
  intros
  rename_i E hE
  obtain ⟨Q, hQ, hQ2⟩ := h_election_votes E hE
  exact ⟨Q, hQ, fun J hJ => ⟨fun _ => (hQ2 J hJ).1, (hQ2 J hJ).2⟩⟩

@[veil]
theorem HandleRequestVoteRequest_GrantSameTerm_election_votes (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantSameTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@election_votes ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [election_votes]
  intros
  rename_i E hE
  obtain ⟨Q, hQ, hQ2⟩ := h_election_votes E hE
  exact ⟨Q, hQ, fun J hJ => ⟨fun _ => (hQ2 J hJ).1, (hQ2 J hJ).2⟩⟩

@[veil]
theorem HandleAppendEntriesRequest_pending_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@pending_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pending_has, msg_hb_empty, log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match]
  intro hsent htype hpv
  refine ml_ite_intro (fun _ => h_pending_has) (fun h1 => ml_ite_intro (fun _ => h_pending_has) (fun hlogOk => ?_))
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  intro S T0 K hpd hK1 hK2 hT
  by_cases hS : th.mdest m = S
  case neg =>
    rw [if_neg (fun h => hS h.1)] at hK2
    simp only [if_neg hS]
    exact h_pending_has S T0 K hpd hK1 hK2 hT
  subst hS
  have hhb : th.msubtype m = SubKind.Heartbeat := by
    rcases hpv with h | h
    · rw [h] at hpd; exact absurd hpd (by simp)
    · exact h
  have he : th.mentries m = [] := by
    have := h_msg_hb_empty m hsent htype hhb
    first | exact this | simpa using this
  have hl0 : ((th.mentries m).length : ℤ) = 0 := by simp [he]
  rw [if_pos rfl, if_pos he]
  by_cases hT0 : th.mterm m = T0
  · subst hT0
    rw [if_pos ⟨rfl, rfl⟩] at hK2
    have hm := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
    by_cases hKo : K ≤ st.ackIdx (th.mdest m) (th.mterm m)
    · exact h_pending_has _ _ K hpd hK1 hKo hT
    · left
      have hKp : K ≤ th.mprevLogIndex m := by omega
      refine ⟨by omega, fun X hX1 hX2 => (hold X hX1 (by omega)).2⟩
  · rw [if_neg (fun h => hT0 h.2)] at hK2
    exact h_pending_has _ _ K hpd hK1 hK2 hT

@[veil]
theorem ClientRequest_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq, commit_le_len]
  intros
  rename_i g1 g2 L hL h0 hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hiL : i = L
  · subst hiL
    have cl := h_commit_le_len i
    simp only [↓reduceIte] at hT ⊢
    rw [frame_nth_append _ _ _ (by omega) cl] at hT
    obtain ⟨C', hC', ht, hs, hl, hn, A, N, hN1, hN2, hq, hA⟩ := h_leader_commit_ackq i hL h0 hT
    refine ⟨C', hC', ht, hs, hl, ?_, A, N, hN1, ?_, ?_, hA⟩
    · intro X hX1 hX2
      rw [frame_nth_append _ _ _ hX1 (by omega)]
      exact hn X hX1 hX2
    · have := frame_len_append (st.logs i) (th.makeEntry (st.currentTerm i) EntryKind.ValueEntry ∅ v)
      omega
    · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers _ _ N hN2]
      exact hq
  · simp only [if_neg hiL] at hT ⊢
    exact h_leader_commit_ackq L hL h0 hT

@[veil]
theorem ProposeConfigChange_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq, commit_le_len]
  intros
  rename_i g1 g2 g3 g4 g5 L hL h0 hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hiL : i = L
  · subst hiL
    have cl := h_commit_le_len i
    simp only [↓reduceIte] at hT ⊢
    rw [frame_nth_append _ _ _ (by omega) cl] at hT
    obtain ⟨C', hC', ht, hs, hl, hn, A, N, hN1, hN2, hq, hA⟩ := h_leader_commit_ackq i hL h0 hT
    refine ⟨C', hC', ht, hs, hl, ?_, A, N, hN1, ?_, ?_, hA⟩
    · intro X hX1 hX2
      rw [frame_nth_append _ _ _ hX1 (by omega)]
      exact hn X hX1 hX2
    · rw [frame_len_append]
      omega
    · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers _ _ N hN2]
      exact hq
  · simp only [if_neg hiL] at hT ⊢
    exact h_leader_commit_ackq L hL h0 hT

@[veil]
theorem HandleAppendEntriesRequest_ack_has (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ack_has ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ack_has, ack_term_le, ack_le_tlog, msg_ae_elected, election_in_tlog, log_match, entry_term_pos, msg_ae_prev, msg_ae_match, tlog_match]
  intro hsent htype _
  refine ml_ite_intro (fun _ => h_ack_has) (fun h1 => ml_ite_intro (fun _ => ?_) (fun hlogOk => ?_))
  · intro J T0 K hK1 hK2
    rcases h_ack_has J T0 K hK1 hK2 with h | ⟨E, hE, hE1, hE2, hE3⟩
    · exact Or.inl h
    · right; refine ⟨E, hE, hE1, ?_, hE3⟩
      by_cases hJ : th.mdest m = J
      · rw [if_pos hJ]; subst hJ; omega
      · rw [if_neg hJ]; exact hE2
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfnr, hfnb, hfnm, hlcm, hlcg, -, -, -⟩ := has
  have hprevc : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hp : th.mprevLogIndex m = 0
    · exact Or.inl hp
    · right
      push_neg at hlogOk
      obtain ⟨h0, hL, ht⟩ := hlogOk hp
      rw [if_pos ⟨by omega, hL⟩] at ht
      exact ⟨by omega, hL, ht⟩
  have hP : 0 ≤ th.mprevLogIndex m := by rcases hprevc with h | h <;> omega
  have hplen : th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length := by rcases hprevc with h | h <;> omega
  have hents := fun J h1 h2 => h_msg_ae_match m J hsent htype hP h1 h2
  have hprevc' : th.mprevLogIndex m = 0 ∨ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(st.logs (th.mdest m)).length ∧ th.mprevLogIndex m ≤ ↑(st.tlog (th.mterm m)).length ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.tlog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hprevc with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have hpos := h_entry_term_pos _ _ h1 h2
      have := h_msg_ae_prev m hsent htype h1 (by omega)
      exact Or.inr ⟨h1, h2, this.1, by rw [h3]; exact this.2⟩
  have hfnr := hfnr (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) hP
  have hold := old_agree_tlog th.entryTerm st.tlog (st.logs (th.mdest m)) (th.mentries m) (th.mterm m) (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) (h_log_match (th.mdest m)) h_tlog_match hprevc' hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) hents
  generalize hnl : (if th.mentries m = [] then (st.logs (th.mdest m)) else (@ite (List logEntry) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1) (Classical.propDecidable _) (st.logs (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length))) = nl
  obtain ⟨ha, hb, hc, hd⟩ := merge_facts th.entryTerm _ _ _ _ _ hP hfnr.1 hfnr.2 (fun j h1 h2 => hfnb _ _ _ j hP h1 h2) (hfnm _ _ _ hP) hplen hents hold nl hnl
  have hkeepK : ∀ (T0 K : ℤ), 1 ≤ K → K ≤ ↑(st.logs (th.mdest m)).length → (∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (st.logs (th.mdest m)) X = listNth (st.tlog T0) X) → (∀ X : ℤ, 1 ≤ X → X ≤ K → X ≤ ↑(st.tlog (th.mterm m)).length ∧ listNth (st.tlog (th.mterm m)) X = listNth (st.logs (th.mdest m)) X) → K ≤ ↑nl.length ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth nl X = listNth (st.tlog T0) X := by
    intro T0 K hK1 hKl hXo hXR
    have hCl := ml_len_subSeq1 (st.logs (th.mdest m)) K (by omega)
    have := hd (listSubSeq (st.logs (th.mdest m)) 1 K) (by omega) (fun k hk1 hk2 => by
      have e := (ml_subSeq1 (st.logs (th.mdest m)) K k hk1 hk2).2
      have r := hXR k hk1 (by omega)
      exact ⟨e.symm, r.1, by rw [r.2, e]⟩)
    refine ⟨by omega, fun X hX1 hX2 => ?_⟩
    rw [this.2 X hX1 (by omega), (ml_subSeq1 (st.logs (th.mdest m)) K X hX1 (by omega)).2, hXo X hX1 hX2]
  intro J T0 K hK1 hK2
  by_cases hJ : th.mdest m = J
  case neg =>
    rw [if_neg (fun h => hJ h.1)] at hK2
    simp only [if_neg hJ]
    exact h_ack_has J T0 K hK1 hK2
  subst hJ
  simp only [if_pos (rfl : th.mdest m = th.mdest m), if_true, ite_true, ↓reduceIte]
  have hcase : K ≤ st.ackIdx (th.mdest m) T0 ∨ (th.mterm m = T0 ∧ K ≤ th.mprevLogIndex m + ↑(th.mentries m).length) := by
    by_cases hT0 : th.mterm m = T0
    · subst hT0
      rw [if_pos ⟨rfl, rfl⟩] at hK2
      have hm := ml_maxI (st.ackIdx (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)
      by_cases hKo : K ≤ st.ackIdx (th.mdest m) (th.mterm m)
      · exact Or.inl hKo
      · exact Or.inr ⟨rfl, by omega⟩
    · rw [if_neg (fun h => hT0 h.2)] at hK2
      exact Or.inl hK2
  rcases hcase with hKo | ⟨rfl, hKp⟩
  · have hT0le : T0 ≤ th.mterm m := by
      have := h_ack_term_le (th.mdest m) T0 (by omega)
      omega
    have hKR := h_ack_le_tlog (th.mdest m) T0
    rcases h_ack_has _ T0 K hK1 hKo with ⟨hKl, hXo⟩ | ⟨E, hE, hE1, hE2, hE3⟩
    · by_cases hTe : T0 = th.mterm m
      · subst hTe
        left
        exact hkeepK _ K hK1 hKl hXo (fun X hX1 hX2 => ⟨by omega, (hXo X hX1 hX2).symm⟩)
      · obtain ⟨E0, hE0, hE0t⟩ := h_msg_ae_elected m hsent htype
        by_cases hhas : K ≤ ↑(th.eentries E0).length ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (th.eentries E0) X = listNth (st.tlog T0) X
        · left
          apply hkeepK T0 K hK1 hKl hXo
          intro X hX1 hX2
          have := h_election_in_tlog E0 X hE0 hX1 (by omega)
          rw [hE0t] at this
          exact ⟨this.1, by rw [this.2, hhas.2 X hX1 hX2, hXo X hX1 hX2]⟩
        · right
          refine ⟨E0, hE0, by omega, by omega, ?_⟩
          intro hk
          by_contra hcon
          push_neg at hcon
          exact hhas ⟨hk, hcon⟩
    · right
      exact ⟨E, hE, hE1, by omega, hE3⟩
  · left
    exact ⟨by omega, fun X hX1 hX2 => (hb X hX1 (by omega)).2⟩

@[veil]
theorem ClientRequest_election_votes (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@election_votes ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [election_votes, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 E hE
  obtain ⟨Q, hQ, hQ2⟩ := h_election_votes E hE
  refine ⟨Q, hQ, fun J hJ => ⟨(hQ2 J hJ).1, ?_⟩⟩
  intro T0 K hK1 hK2 hT hTerm
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    have hle := h_ack_le_tlog J T0
    rw [ht] at hle
    simp only [if_pos hc] at hTerm ⊢
    rw [frame_nth_append _ _ _ hK1 (by omega)] at hTerm
    rcases (hQ2 J hJ).2 T0 K hK1 hK2 hT (by rw [ht]; exact hTerm) with ⟨h1, h2⟩ | ⟨E', h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [frame_nth_append _ _ _ hX1 (by omega), h2 X hX1 hX2, ht]
    · right
      refine ⟨E', h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc] at hTerm ⊢
    exact (hQ2 J hJ).2 T0 K hK1 hK2 hT hTerm

@[veil]
theorem ProposeConfigChange_election_votes (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@election_votes ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [election_votes, leader_tlog, ack_le_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 E hE
  obtain ⟨Q, hQ, hQ2⟩ := h_election_votes E hE
  refine ⟨Q, hQ, fun J hJ => ⟨(hQ2 J hJ).1, ?_⟩⟩
  intro T0 K hK1 hK2 hT hTerm
  by_cases hc : st.currentTerm i = T0
  · have ht : st.tlog T0 = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    have hle := h_ack_le_tlog J T0
    rw [ht] at hle
    simp only [if_pos hc] at hTerm ⊢
    rw [frame_nth_append _ _ _ hK1 (by omega)] at hTerm
    rcases (hQ2 J hJ).2 T0 K hK1 hK2 hT (by rw [ht]; exact hTerm) with ⟨h1, h2⟩ | ⟨E', h1, h2, h3, h4⟩
    · left
      refine ⟨h1, fun X hX1 hX2 => ?_⟩
      rw [frame_nth_append _ _ _ hX1 (by omega), h2 X hX1 hX2, ht]
    · right
      refine ⟨E', h1, h2, h3, fun hK => ?_⟩
      obtain ⟨x, hx1, hx2, hx3⟩ := h4 hK
      refine ⟨x, hx1, hx2, ?_⟩
      rw [frame_nth_append _ _ _ hx1 (by omega)]
      rw [ht] at hx3
      exact hx3
  · simp only [if_neg hc] at hTerm ⊢
    exact (hQ2 J hJ).2 T0 K hK1 hK2 hT hTerm

@[veil]
theorem BecomeLeader_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_ackq, commit_elected, no_rival_quorum, elected_not_candidate]
  intros
  rename_i g1 g2 C hC h0
  obtain ⟨C', hC', hrest⟩ := h_commit_ackq C hC h0
  have hne : ¬ st.currentTerm i = th.cterm C' := by
    intro hc
    obtain ⟨E, hE, hEt⟩ := h_commit_elected C' hC'
    by_cases hs : th.eserver E = i
    · exact h_elected_not_candidate E hE (by rw [hs]; exact g1) (by rw [hs]; exact hc.trans hEt.symm)
    · have := h_no_rival_quorum E i hE g1 (hc.trans hEt.symm) (Ne.symm hs)
      omega
  refine ⟨C', hC', ?_⟩
  simp only [if_neg hne]
  exact hrest

@[veil]
theorem ClientRequest_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_ackq, leader_tlog]
  intros
  rename_i g1 g2 C hC h0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  obtain ⟨C', hC', hrest⟩ := h_commit_ackq C hC h0
  by_cases hc : st.currentTerm i = th.cterm C'
  · have ht : st.tlog (th.cterm C') = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    obtain ⟨h1, h2, h3, h4, A, N, h5, h6, h7, h8⟩ := hrest
    rw [ht] at h4 h6 h7
    refine ⟨C', hC', ?_⟩
    simp only [if_pos hc]
    refine ⟨h1, h2, h3, ?_, A, N, h5, ?_, ?_, h8⟩
    · rw [frame_nth_append _ _ _ (by omega) (by omega)]
      exact h4
    · rw [frame_len_append]
      omega
    · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers _ _ N h6]
      exact h7
  · refine ⟨C', hC', ?_⟩
    simp only [if_neg hc]
    exact hrest

@[veil]
theorem ProposeConfigChange_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_ackq, leader_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 C hC h0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  obtain ⟨C', hC', hrest⟩ := h_commit_ackq C hC h0
  by_cases hc : st.currentTerm i = th.cterm C'
  · have ht : st.tlog (th.cterm C') = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    obtain ⟨h1, h2, h3, h4, A, N, h5, h6, h7, h8⟩ := hrest
    rw [ht] at h4 h6 h7
    refine ⟨C', hC', ?_⟩
    simp only [if_pos hc]
    refine ⟨h1, h2, h3, ?_, A, N, h5, ?_, ?_, h8⟩
    · rw [frame_nth_append _ _ _ (by omega) (by omega)]
      exact h4
    · rw [frame_len_append]
      omega
    · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers _ _ N h6]
      exact h7
  · refine ⟨C', hC', ?_⟩
    simp only [if_neg hc]
    exact hrest

@[veil]
theorem ProposeConfigChange_LeaderCompleteness (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@LeaderCompleteness ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [LeaderCompleteness]
  intros
  rename_i c e k h1 h2 h3 h4 h5
  exact h_LeaderCompleteness c e k h1 h2 h3 h4 h5

@[veil]
theorem ProposeConfigChange_NumericDomains (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@NumericDomains ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [NumericDomains]
  intros
  obtain ⟨hs, hm, hmsg, hlog, hel, hco⟩ := h_NumericDomains
  refine ⟨fun s' => ?_, fun s1 t => ?_, hmsg, fun s1 k hk1 hk2 => ?_, hel, hco⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hs s'
    refine ⟨a, b, c, d, e, ?_⟩
    split_ifs
    · omega
    · exact f
  · refine ⟨(hm s1 t).1, ?_⟩
    split_ifs <;> first | exact le_refl _ | exact (hm _ _).2
  · by_cases h1 : i = s1
    · subst h1
      simp only [↓reduceIte] at hk2 ⊢
      rw [frame_len_append] at hk2
      by_cases hk : k ≤ ↑(st.logs i).length
      · rw [frame_nth_append _ _ _ hk1 hk]
        exact hlog i k hk1 hk
      · have hk' : k = ↑(st.logs i).length + 1 := by omega
        rw [hk', frame_nth_append_last, (has.1 _ _ _ _).1]
        exact (hs i).1
    · simp only [if_neg h1] at hk2 ⊢
      exact hlog s1 k hk1 hk2

@[veil]
theorem HandleReplicateResponse_match_le_ack (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@match_le_ack ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [match_le_ack, msg_ae_resp]
  intros
  split
  · intro L S hL
    by_cases hdL : th.mdest m = L
    · exfalso
      have hdist := role_Enum.distinct
      simp [distinctN, distinctPairs, andN] at hdist
      rw [if_pos hdL] at hL
      first | exact absurd hL hdist.2.2 | exact absurd hL hdist.2.1 | exact absurd hL hdist.1 | simp_all
    · simp only [if_neg hdL] at hL ⊢
      exact h_match_le_ack L S hL
  · split
    · split
      · intro L S hL
        by_cases hc : th.mdest m = L ∧ th.msource m = S
        · have hc' := hc
          obtain ⟨rfl, rfl⟩ := hc
          rw [if_pos hc']
          have h1 := h_match_le_ack (th.mdest m) (th.msource m) hL
          have h2 := h_msg_ae_resp m ‹st.sent m = true› ‹th.mtype m = MsgKind.AppendEntriesResponse› ‹th.msuccess m = true›
          rw [‹th.mterm m = st.currentTerm (th.mdest m)›] at h2
          unfold maxI
          split <;> omega
        · simp only [if_neg hc]
          exact h_match_le_ack L S hL
      · intro L S hL
        exact h_match_le_ack L S hL
    · intro L S hL
      exact h_match_le_ack L S hL

prove_veil_invariant_goals HandleRequestVoteResponse [quorum_candidate_complete, no_rival_quorum] using wp by
  unveil_named [quorum_candidate_complete, no_rival_quorum, voted_utd, vote_has, voted_own_commits, voted_log_match, commit_ackq, LeaderCompleteness, msg_vote_granted, votes_granted, voted_unique, log_match, tlog_match, tlog_terms_le, tlog_terms_pos, tlog_elected, election_in_tlog, election_entries_lt, commit_in_tlog, config_sealed, config_adjacent, latest_cfg, latest_cfg_idx, cand_log_lt, election_votes]
  case quorum_candidate_complete =>
    have hd := (distinctN_pairwise_neq _).mp (role_EnumClass.distinct (role := role))
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hd
    rcases has with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
    have htel : ∀ T : ℤ, (0 : ℤ) < ((st.tlog T).length : ℤ) → ∃ e, st.electionHistory e = true ∧ th.eterm e = T :=
      fun T h => h_tlog_elected T (by exact_mod_cast h)
    intro hsent htype hcand
    split_ifs with h1 h2 h2
    · exfalso
      omega
    · intro C S J hC hS hlt hq hJ1 hJ2
      by_cases hiS : th.mdest m = S
      · subst hiS
        rw [if_pos rfl] at hq
        have hvot : ∀ j, j ∈ insert (th.msource m) (st.votesGranted (th.mdest m)) →
            st.voted j (st.currentTerm (th.mdest m)) (th.mdest m) = true := by
          intro j hj
          rcases Finset.mem_insert.1 hj with hj | hj
          · subst hj
            rw [← h1.1]
            exact h_msg_vote_granted m hsent htype h1.2
          · exact h_votes_granted _ j (by rw [hcand]; exact fun h => hd.1.1 h.symm) hj
        rw [h_latest_cfg, h_latest_cfg_idx] at hq
        exact deep_qcc_core th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig th.allServers
          th.latestConfigIdxIn st.tlog st.commitHistory th.cterm th.centries th.cserver st.ackIdx
          st.electionHistory th.eterm th.eentries hm hg h_tlog_terms_le h_config_adjacent h_tlog_match
          h_config_sealed h_commit_ackq h_LeaderCompleteness htel h_election_in_tlog
          h_election_entries_lt h_commit_in_tlog (st.currentTerm (th.mdest m)) (st.logs (th.mdest m))
          (h_log_match _) _ hq
          (fun c hc hct hk hkt ⟨j, hjV, hj⟩ => by
            have hvj := hvot j hjV
            refine deep_va th.entryTerm st.tlog h_tlog_terms_le h_tlog_terms_pos st.commitHistory th.cterm
              th.centries st.electionHistory th.eterm th.eentries h_LeaderCompleteness htel
              h_election_in_tlog h_election_entries_lt h_commit_in_tlog (st.logs (th.mdest m))
              (st.votedLog j (st.currentTerm (th.mdest m))) (h_log_match _)
              (fun K X h1 h2 h3 => h_voted_log_match j _ _ K X hvj h1 h2 h3)
              (h_voted_utd j _ _ hvj hcand rfl) c hc hk hkt ?_
            rcases hj with hjs | hjack
            · exact ⟨(h_voted_own_commits j _ _ c _ hvj hc hjs.symm hct hk le_rfl).1,
                fun X hX1 hX2 => (h_voted_own_commits j _ _ c X hvj hc hjs.symm hct hX1 hX2).2⟩
            · exact deep_ack_has st.tlog st.commitHistory th.cterm th.centries st.electionHistory th.eterm
                th.eentries h_LeaderCompleteness h_commit_in_tlog c hc _ _
                (h_vote_has j (th.cterm c) _ _ _ hk hjack hct hvj))
          C hC hlt J hJ1 hJ2
      · rw [if_neg hiS] at hq
        exact h_quorum_candidate_complete C S J hC hS hlt hq hJ1 hJ2
    · intro C S J hC hS hlt hq hJ1 hJ2
      by_cases hiS : th.mdest m = S
      · rw [if_pos hiS] at hS
        exact (hd.1.1 hS).elim
      · rw [if_neg hiS] at hS hlt
        exact h_quorum_candidate_complete C S J hC hS hlt hq hJ1 hJ2
    · exact h_quorum_candidate_complete
  case no_rival_quorum =>
    have hd := (distinctN_pairwise_neq _).mp (role_EnumClass.distinct (role := role))
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hd
    rcases has with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
    intro hsent htype hcand
    split_ifs with h1 h2 h2
    · exfalso
      omega
    · intro hqcc E C hE hC hterm hne
      by_contra hqC
      push_neg at hqC
      obtain ⟨Q, hQ, hQv⟩ := h_election_votes E hE
      have hqC' := hqC
      rw [h_latest_cfg C, h_latest_cfg_idx C] at hqC'
      obtain ⟨x, hx1, hx2⟩ := deep_lineage_sym th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig
        th.allServers th.latestConfigIdxIn st.tlog
        (fun s n => ∃ C', st.commitHistory C' = true ∧ th.cterm C' = s ∧ ((th.centries C').length : ℤ) = n ∧
          ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth (th.centries C') X = listNth (st.tlog s) X)
        hm hg h_tlog_terms_le h_config_adjacent
        (fun T K h1 h2 h3 h4 => by
          obtain ⟨C', hc, hct, hl1, hl2, hl3, hag, hterm', _⟩ := h_config_sealed T K h1 h2 h3 h4
          exact ⟨_, hl1, hl2, hl3, hterm', C', hc, hct, rfl, hag⟩)
        (th.eterm E) (th.eentries E) (st.logs C)
        (deep_tc_of_prefix th.entryTerm st.tlog h_tlog_match _ (th.eterm E)
          (fun J h1 h2 => h_election_in_tlog E J hE h1 h2))
        (h_log_match C)
        (fun K h1 h2 => h_election_entries_lt E K hE h1 h2)
        (fun K h1 h2 => by rw [← hterm]; exact h_cand_log_lt C K hC h1 h2)
        (fun s n hs hP => by
          obtain ⟨c, hc, hct, hl, hag⟩ := hP
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · have := (h_LeaderCompleteness c E n hc hE hn (by omega) (by omega)).1
              omega
            · omega
          · rw [(h_LeaderCompleteness c E X hc hE h1 (by omega) (by omega)).2, hag X h1 h2])
        (fun s n hs hP => by
          obtain ⟨c, hc, hct, hl, hag⟩ := hP
          have hlt : th.cterm c < st.currentTerm C := by omega
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · exact (hqcc c C n hc hC hlt hqC hn (by omega)).1
            · omega
          · rw [(hqcc c C X hc hC hlt hqC h1 (by omega)).2, hag X h1 h2])
        Q _ hQ hqC'
      have v1 := (hQv x hx1).1
      have v2 : st.voted x (st.currentTerm C) C = true := by
        split_ifs at hx2 with hmc
        · subst hmc
          rcases Finset.mem_insert.1 hx2 with hx | hx
          · subst hx
            rw [← h1.1]
            exact h_msg_vote_granted m hsent htype h1.2
          · exact h_votes_granted _ x (by rw [hcand]; exact fun h => hd.1.1 h.symm) hx
        · exact h_votes_granted C x (by rw [hC]; exact fun h => hd.1.1 h.symm) hx2
      rw [hterm] at v2
      exact hne (h_voted_unique x _ C (th.eserver E) v2 v1)
    · intro _ E C hE hC hterm hne
      by_cases hiC : th.mdest m = C
      · rw [if_pos hiC] at hC
        exact (hd.1.1 hC).elim
      · rw [if_neg hiC] at hC hterm
        exact h_no_rival_quorum E C hE hC hterm hne
    · intro _
      exact h_no_rival_quorum

@[veil]
theorem HandleRequestVoteRequest_Reject_msg_term_le (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@msg_term_le ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [msg_term_le]
  intros
  have hmsg := (((has.2.2.1 MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0 0).1 0 0 [] 0).1 0 (th.mdest m) (th.msource m))
  obtain ⟨-, -, hmt, -, -, -, -, -, -, -, -, -, hms, -⟩ := hmsg
  split
  · intro M hM
    by_cases hMe : th.makeMessage MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0 0 false 0 0 [] 0 false 0 (th.mdest m) (th.msource m) = M
    · subst hMe
      rw [hmt, hms]
      simp only [↓reduceIte]
      unfold maxI
      split <;> omega
    · have hs := hM hMe
      have h1 := h_msg_term_le M hs
      by_cases hd : th.mdest m = th.msource M
      · rw [if_pos hd]
        rw [← hd] at h1
        omega
      · rw [if_neg hd]
        exact h1
  · intro M hM
    by_cases hMe : th.makeMessage MsgKind.RequestVoteResponse SubKind.NoSub (maxI (st.currentTerm (th.mdest m)) (th.mterm m)) 0 0 false 0 0 [] 0 false 0 (th.mdest m) (th.msource m) = M
    · subst hMe
      rw [hmt, hms]
      unfold maxI
      split <;> omega
    · exact h_msg_term_le M (hM hMe)

@[veil]
theorem ClientRequest_tlog_match (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tlog_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tlog_match, leader_tlog]
  intros
  rename_i g1 g2 T K J hJ1 hJK hKn
  have hold : ∀ (e : logEntry) (U K' J' : ℤ), 1 ≤ J' → J' ≤ K' → K' ≤ ↑(st.tlog U).length →
      K' ≤ ↑(if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U).length ∧
      listNth (if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U) J' = listNth (st.tlog U) J' := by
    intro e U K' J' hj1 hjk hk
    by_cases hc : st.currentTerm i = U
    · have ht : st.tlog U = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
      rw [ht] at hk ⊢
      simp only [if_pos hc]
      refine ⟨?_, ?_⟩
      · rw [frame_len_append]; omega
      · rw [frame_nth_append _ _ _ hj1 (by omega)]
    · simp only [if_neg hc]
      exact ⟨hk, trivial⟩
  by_cases hKold : K ≤ ↑(st.tlog T).length
  · have h1 := hold (th.makeEntry (st.currentTerm i) EntryKind.ValueEntry ∅ v) T K K (by omega) le_rfl hKold
    rw [h1.2]
    obtain ⟨m1, m2⟩ := h_tlog_match T K J hJ1 hJK hKold
    have h2 := hold (th.makeEntry (st.currentTerm i) EntryKind.ValueEntry ∅ v) (th.entryTerm (listNth (st.tlog T) K)) K J hJ1 hJK m1
    exact ⟨h2.1, h2.2.trans (m2.trans (hold (th.makeEntry (st.currentTerm i) EntryKind.ValueEntry ∅ v) T K J hJ1 hJK hKold).2.symm)⟩
  · by_cases hc : st.currentTerm i = T
    · have ht : st.tlog T = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
      rw [if_pos hc] at hKn
      rw [frame_len_append] at hKn
      rw [ht] at hKold
      have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      simp only [if_pos hc]
      rw [frame_nth_append_last, (has.1 _ _ _ _).1]
      simp only [↓reduceIte]
      exact ⟨by rw [frame_len_append], trivial⟩
    · exfalso
      rw [if_neg hc] at hKn
      omega

prove_veil_invariant_goals Timeout [quorum_candidate_complete, no_rival_quorum] using wp by
  unveil_named [quorum_candidate_complete, no_rival_quorum, ack_has, cep_pw, commit_ackq, LeaderCompleteness, log_match, tlog_match, tlog_terms_le, tlog_elected, election_in_tlog, election_entries_lt, commit_in_tlog, config_sealed, config_adjacent, latest_cfg, latest_cfg_idx, election_votes, voted_le_term, entry_term_le_current]
  case quorum_candidate_complete =>
    rcases has with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
    have htel : ∀ T : ℤ, (0 : ℤ) < ((st.tlog T).length : ℤ) → ∃ e, st.electionHistory e = true ∧ th.eterm e = T :=
      fun T h => h_tlog_elected T (by exact_mod_cast h)
    intro _ _ _ C S J hC hS hlt hq hJ1 hJ2
    by_cases hiS : i = S
    · subst hiS
      rw [if_pos rfl] at hlt hq
      rw [h_latest_cfg, h_latest_cfg_idx] at hq
      exact deep_qcc_core th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig th.allServers
        th.latestConfigIdxIn st.tlog st.commitHistory th.cterm th.centries th.cserver st.ackIdx
        st.electionHistory th.eterm th.eentries hm hg h_tlog_terms_le h_config_adjacent h_tlog_match
        h_config_sealed h_commit_ackq h_LeaderCompleteness htel h_election_in_tlog
        h_election_entries_lt h_commit_in_tlog (st.currentTerm i + 1) (st.logs i)
        (h_log_match _) _ hq
        (fun c hc hct hk hkt ⟨j, hjV, hj⟩ => by
          rw [Finset.mem_singleton] at hjV
          rw [hjV] at hj
          rcases hj with hjs | hjack
          · rw [hjs]
            exact ⟨(h_cep_pw c _ hc hk le_rfl).1, fun X hX1 hX2 => (h_cep_pw c X hc hX1 hX2).2⟩
          · exact deep_ack_has st.tlog st.commitHistory th.cterm th.centries st.electionHistory th.eterm
              th.eentries h_LeaderCompleteness h_commit_in_tlog c hc _ _
              (h_ack_has i (th.cterm c) _ hk hjack))
        C hC hlt J hJ1 hJ2
    · rw [if_neg hiS] at hlt hq
      exact h_quorum_candidate_complete C S J hC (hS hiS) hlt hq hJ1 hJ2
  case no_rival_quorum =>
    rcases has with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
    intro _ _ _ hqcc E C hE hC hterm hne
    by_cases hiC : i = C
    · subst hiC
      have hterm' := hterm
      rw [if_pos rfl] at hterm'
      by_contra hqC
      push_neg at hqC
      have hqC' := hqC
      rw [if_pos rfl, h_latest_cfg, h_latest_cfg_idx] at hqC'
      obtain ⟨Q, hQ, hQv⟩ := h_election_votes E hE
      obtain ⟨x, hx1, hx2⟩ := deep_lineage_sym th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig
        th.allServers th.latestConfigIdxIn st.tlog
        (fun s n => ∃ C', st.commitHistory C' = true ∧ th.cterm C' = s ∧ ((th.centries C').length : ℤ) = n ∧
          ∀ X : ℤ, 1 ≤ X → X ≤ n → listNth (th.centries C') X = listNth (st.tlog s) X)
        hm hg h_tlog_terms_le h_config_adjacent
        (fun T K h1 h2 h3 h4 => by
          obtain ⟨C', hc, hct, hl1, hl2, hl3, hag, hterm'', _⟩ := h_config_sealed T K h1 h2 h3 h4
          exact ⟨_, hl1, hl2, hl3, hterm'', C', hc, hct, rfl, hag⟩)
        (th.eterm E) (th.eentries E) (st.logs i)
        (deep_tc_of_prefix th.entryTerm st.tlog h_tlog_match _ (th.eterm E)
          (fun J h1 h2 => h_election_in_tlog E J hE h1 h2))
        (h_log_match i)
        (fun K h1 h2 => h_election_entries_lt E K hE h1 h2)
        (fun K h1 h2 => by have := h_entry_term_le_current i K h1 h2; omega)
        (fun s n hs hP => by
          obtain ⟨c, hc, hct, hl, hag⟩ := hP
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · have := (h_LeaderCompleteness c E n hc hE hn (by omega) (by omega)).1
              omega
            · omega
          · rw [(h_LeaderCompleteness c E X hc hE h1 (by omega) (by omega)).2, hag X h1 h2])
        (fun s n hs hP => by
          obtain ⟨c, hc, hct, hl, hag⟩ := hP
          refine ⟨?_, fun X h1 h2 => ?_⟩
          · by_cases hn : 1 ≤ n
            · exact (hqcc c i n hc (fun h => (h rfl).elim) (by rw [if_pos rfl]; omega) hqC hn (by omega)).1
            · omega
          · rw [(hqcc c i X hc (fun h => (h rfl).elim) (by rw [if_pos rfl]; omega) hqC h1 (by omega)).2,
              hag X h1 h2])
        Q _ hQ hqC'
      rw [Finset.mem_singleton] at hx2
      rw [hx2] at hx1
      have := h_voted_le_term i _ _ (hQv i hx1).1
      omega
    · rw [if_neg hiC] at hterm ⊢
      exact h_no_rival_quorum E C hE (hC hiC) hterm hne

@[veil]
theorem ProposeConfigChange_log_match (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_match, leader_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 S K J hJ1 hJK hKn
  have hold : ∀ (e : logEntry) (U K' J' : ℤ), 1 ≤ J' → J' ≤ K' → K' ≤ ↑(st.tlog U).length →
      K' ≤ ↑(if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U).length ∧
      listNth (if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U) J' = listNth (st.tlog U) J' := by
    intro e U K' J' hj1 hjk hk
    by_cases hc : st.currentTerm i = U
    · have ht : st.tlog U = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
      rw [ht] at hk ⊢
      simp only [if_pos hc]
      refine ⟨?_, ?_⟩
      · rw [frame_len_append]; omega
      · rw [frame_nth_append _ _ _ hj1 (by omega)]
    · simp only [if_neg hc]
      exact ⟨hk, trivial⟩
  by_cases hiS : i = S
  · subst hiS
    simp only [↓reduceIte] at hKn ⊢
    rw [frame_len_append] at hKn
    by_cases hKold : K ≤ ↑(st.logs i).length
    · rw [frame_nth_append _ _ K (by omega) hKold]
      obtain ⟨m1, m2⟩ := h_log_match i K J hJ1 hJK hKold
      rw [frame_nth_append _ _ J hJ1 (by omega)]
      exact ⟨(hold _ _ _ _ hJ1 hJK m1).1, ((hold _ _ _ _ hJ1 hJK m1).2).trans m2⟩
    · have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      rw [frame_nth_append_last, (has.1 _ _ _ _).1]
      simp only [↓reduceIte]
      exact ⟨by rw [frame_len_append], trivial⟩
  · simp only [if_neg hiS] at hKn ⊢
    obtain ⟨m1, m2⟩ := h_log_match S K J hJ1 hJK hKn
    exact ⟨(hold _ _ _ _ hJ1 hJK m1).1, ((hold _ _ _ _ hJ1 hJK m1).2).trans m2⟩

@[veil]
theorem ProposeConfigChange_voted_log_match (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@voted_log_match ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [voted_log_match, leader_tlog]
  intros
  rename_i g1 g2 g3 g4 g5 J T C K X hv hX1 hXK hKn
  have hold : ∀ (e : logEntry) (U K' J' : ℤ), 1 ≤ J' → J' ≤ K' → K' ≤ ↑(st.tlog U).length →
      K' ≤ ↑(if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U).length ∧
      listNth (if st.currentTerm i = U then st.logs i ++ [e] else st.tlog U) J' = listNth (st.tlog U) J' := by
    intro e U K' J' hj1 hjk hk
    by_cases hc : st.currentTerm i = U
    · have ht : st.tlog U = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
      rw [ht] at hk ⊢
      simp only [if_pos hc]
      refine ⟨?_, ?_⟩
      · rw [frame_len_append]; omega
      · rw [frame_nth_append _ _ _ hj1 (by omega)]
    · simp only [if_neg hc]
      exact ⟨hk, trivial⟩
  obtain ⟨m1, m2⟩ := h_voted_log_match J T C K X hv hX1 hXK hKn
  exact ⟨(hold _ _ _ _ hX1 hXK m1).1, ((hold _ _ _ _ hX1 hXK m1).2).trans m2⟩

@[veil]
theorem AdvanceCommitIndex_LeaderCompleteness (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@LeaderCompleteness ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [LeaderCompleteness, election_votes, config_sealed, config_adjacent, latest_cfg, latest_cfg_idx, match_le_ack, leader_tlog, NumericDomains, voted_le_term, tlog_terms_le, tlog_match, tlog_elected, election_in_tlog, election_entries_lt]
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlcm, hlcg, -, -, -⟩ := has
  intro A hL n hlt hle hmem hq hterm
  refine ml_ite_intro (fun hgt => ?_) (fun _ => h_LeaderCompleteness)
  have hLtl := h_leader_tlog i hL
  have hci := ((h_NumericDomains.1 i).2.1)
  have hn1 : 1 ≤ n := by omega
  rw [if_pos ⟨hn1, hle⟩] at hterm
  have hKt : th.entryTerm (listNth (st.tlog (st.currentTerm i)) n) = st.currentTerm i := by
    rw [hLtl]; exact hterm
  have hK2 : n ≤ ↑(List.length (st.tlog (st.currentTerm i))) := by rw [hLtl]; exact hle
  rw [h_latest_cfg i, h_latest_cfg_idx i, ← hLtl] at hq
  have hAm : ∀ s, s ∈ A → s = i ∨ n ≤ st.ackIdx s (st.currentTerm i) := by
    intro s hs
    rcases (hmem s).1 hs with h | h
    · exact Or.inl h
    · right; have := h_match_le_ack i s hL; omega
  have H := deep_aci_has th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig th.allServers
    th.latestConfigIdxIn st.tlog st.commitHistory th.cterm th.centries st.electionHistory th.eterm th.eentries
    th.eserver st.voted st.currentTerm st.ackIdx hlcm hlcg h_tlog_terms_le h_config_adjacent h_tlog_match
    (fun T K h1 h2 h3 h4 => by
      obtain ⟨c, a1, a2, a3, a4, a5, a6, a7, -⟩ := h_config_sealed T K h1 h2 h3 h4
      exact ⟨c, a1, a2, a3, a4, a5, a6, a7⟩)
    h_LeaderCompleteness (fun T h => h_tlog_elected T (by exact_mod_cast h)) h_election_in_tlog
    h_election_entries_lt h_voted_le_term
    (fun e he => by
      obtain ⟨Q, hQ, hQm⟩ := h_election_votes e he
      exact ⟨Q, by convert hQ, hQm⟩)
    i (st.currentTerm i) n rfl hn1 hK2 hKt A (by convert hq) hAm
  intro c e k hc he hk1 hk2 hct
  by_cases hCe : th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n) = c
  case neg => exact h_LeaderCompleteness c e k (hc hCe) he hk1 hk2 hct
  subst hCe
  obtain ⟨hcs, hct', hce⟩ := hcr i (st.currentTerm i) (listSubSeq (st.logs i) 1 n)
  rw [hce] at hk2 ⊢
  rw [hct'] at hct
  obtain ⟨hkn, hke⟩ := ml_subSeq1 (st.logs i) n k hk1 hk2
  obtain ⟨H1, H2⟩ := H e he hct
  refine ⟨by omega, ?_⟩
  rw [hke, H2 k hk1 hkn, hLtl]

@[veil]
theorem ClientRequest_config_adjacent (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@config_adjacent ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [config_adjacent, leader_tlog]
  intros
  rename_i g1 g2 T K hK1 hK2 hKind
  have hmk := has.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hc : st.currentTerm i = T
  · have ht : st.tlog T = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    simp only [if_pos hc] at hK2 hKind ⊢
    rw [frame_len_append] at hK2
    by_cases hKo : K ≤ ↑(st.logs i).length
    · rw [frame_nth_append _ _ K hK1 hKo] at hKind ⊢
      have := h_config_adjacent T K hK1 (by rw [ht]; exact hKo) (by rw [ht]; exact hKind)
      rw [ht] at this
      rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ (K - 1) (by omega)]
      exact this
    · exfalso
      have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      rw [frame_nth_append_last, (hmk _ _ _ _).2.1] at hKind
      exact absurd hKind (by decide)
  · simp only [if_neg hc] at hK2 hKind ⊢
    exact h_config_adjacent T K hK1 hK2 hKind

@[veil]
theorem ClientRequest_config_sealed (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@config_sealed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [config_sealed, leader_tlog]
  intros
  rename_i g1 g2 T K hK1 hK2 hKind hTerm
  have hmk := has.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hc : st.currentTerm i = T
  · have ht : st.tlog T = st.logs i := by rw [← hc]; exact h_leader_tlog i g2
    simp only [if_pos hc] at hK2 hKind hTerm ⊢
    rw [frame_len_append] at hK2
    by_cases hKo : K ≤ ↑(st.logs i).length
    · rw [frame_nth_append _ _ K hK1 hKo] at hKind hTerm
      obtain ⟨C', hC', hct, h1, h2, h3, h4, h5, A, hq, hA⟩ := h_config_sealed T K hK1 (by rw [ht]; exact hKo) (by rw [ht]; exact hKind) (by rw [ht]; exact hTerm)
      rw [ht] at h1 h4 h5 hq
      refine ⟨C', hC', hct, ?_, h2, h3, ?_, ?_, A, ?_, hA⟩
      · rw [frame_lci_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg (st.logs i) _ (K - 1) (by omega)]
        exact h1
      · intro X hX1 hX2
        rw [frame_nth_append _ _ X hX1 (by omega)]
        exact h4 X hX1 hX2
      · rw [frame_nth_append _ _ _ h3 (by omega)]
        exact h5
      · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ (K - 1) (by omega)]
        exact hq
    · exfalso
      have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      rw [frame_nth_append_last, (hmk _ _ _ _).2.1] at hKind
      exact absurd hKind (by decide)
  · simp only [if_neg hc] at hK2 hKind hTerm ⊢
    exact h_config_sealed T K hK1 hK2 hKind hTerm

@[veil]
theorem ProposeConfigChange_config_adjacent (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@config_adjacent ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [config_adjacent, leader_tlog, latest_cfg, latest_cfg_idx]
  intros
  rename_i g1 g2 g3 g4 g5 T K hK1 hK2 hKind
  have hmk := has.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hc : st.currentTerm i = T
  · have ht : st.tlog T = st.logs i := by rw [← hc]; exact h_leader_tlog i g1
    simp only [if_pos hc] at hK2 hKind ⊢
    rw [frame_len_append] at hK2
    by_cases hKo : K ≤ ↑(st.logs i).length
    · rw [frame_nth_append _ _ K hK1 hKo] at hKind ⊢
      have := h_config_adjacent T K hK1 (by rw [ht]; exact hKo) (by rw [ht]; exact hKind)
      rw [ht] at this
      rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ (K - 1) (by omega)]
      exact this
    · have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      have hoc : (if th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length = 0 then th.allServers else th.entryConfig (listNth (st.logs i) (th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length))) = st.latestConfig i := by
        rw [h_latest_cfg i, h_latest_cfg_idx i]
      rw [Int.add_sub_cancel]
      rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ _ le_rfl, hoc]
      rw [frame_nth_append_last, (hmk _ _ _ _).2.2.1]
      refine ⟨s, ?_⟩
      by_cases hs : s ∈ st.latestConfig i
      · right
        rw [if_pos hs]
        exact ⟨hs, rfl⟩
      · left
        rw [if_neg hs]
        exact ⟨hs, rfl⟩
  · simp only [if_neg hc] at hK2 hKind ⊢
    exact h_config_adjacent T K hK1 hK2 hKind

@[veil]
theorem BecomeLeader_election_votes (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@election_votes ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [election_votes, vote_has, voted_utd, no_rival_quorum, elected_not_candidate, ack_le_tlog, tlog_elected, votes_granted, latest_cfg, latest_cfg_idx, log_match, voted_log_match, tlog_terms_le, tlog_terms_pos, election_in_tlog, election_entries_lt, cand_log_lt]
  have hd := (distinctN_pairwise_neq _).mp (role_EnumClass.distinct (role := role))
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
    List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hd
  rcases has with ⟨_, _, _, _, hEread, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, hg, _⟩
  intro hcand hq E hE
  have hnoE : ∀ E', st.electionHistory E' = true → th.eterm E' ≠ st.currentTerm i := by
    intro E' hE' heq
    by_cases hs : i = th.eserver E'
    · exact h_elected_not_candidate E' hE' (by rw [← hs]; exact hcand) (by rw [← hs]; exact heq.symm)
    · have := h_no_rival_quorum E' i hE' hcand heq.symm hs
      omega
  by_cases hnew : th.makeElection i (st.currentTerm i) (st.logs i) = E
  · subst hnew
    obtain ⟨hes, het, hee⟩ := hEread i (st.currentTerm i) (st.logs i)
    rw [hes, het, hee]
    refine ⟨st.votesGranted i, ?_, fun J hJ => ⟨?_, fun T0 K h1 h2 h3 h4 => ?_⟩⟩
    · rw [h_latest_cfg, h_latest_cfg_idx] at hq
      convert hq
    · exact h_votes_granted i J (by rw [hcand]; exact fun h => hd.1.1 h.symm) hJ
    · rw [if_neg h3.ne'] at h4 ⊢
      have hvj := h_votes_granted i J (by rw [hcand]; exact fun h => hd.1.1 h.symm) hJ
      by_cases hlack : ∃ E', st.electionHistory E' = true ∧ T0 < th.eterm E' ∧ th.eterm E' < st.currentTerm i ∧
          (K ≤ ↑(th.eentries E').length → ∃ x, 1 ≤ x ∧ x ≤ K ∧ ¬listNth (th.eentries E') x = listNth (st.tlog T0) x)
      · obtain ⟨E', hE', a1, a2, a3⟩ := hlack
        exact Or.inr ⟨E', fun _ => hE', a1, a2, a3⟩
      · left
        have hgood : ∀ e, st.electionHistory e = true → T0 < th.eterm e → th.eterm e < st.currentTerm i →
            K ≤ ↑(th.eentries e).length ∧ ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (th.eentries e) X = listNth (st.tlog T0) X := by
          intro e he g1 g2
          by_contra hc
          apply hlack
          refine ⟨e, he, g1, g2, fun hk => ?_⟩
          by_contra hne
          push_neg at hne
          exact hc ⟨hk, fun X hX1 hX2 => hne X hX1 hX2⟩
        have hvl : K ≤ ↑(st.votedLog J (st.currentTerm i)).length ∧
            ∀ X : ℤ, 1 ≤ X → X ≤ K → listNth (st.votedLog J (st.currentTerm i)) X = listNth (st.tlog T0) X := by
          rcases h_vote_has J T0 K (st.currentTerm i) i h1 h2 h3 hvj with h | ⟨E', hE', a1, a2, a3⟩
          · exact h
          · exfalso
            rcases lt_or_eq_of_le a2 with a2 | a2
            · obtain ⟨b1, b2⟩ := hgood E' hE' a1 a2
              obtain ⟨x, hx1, hx2, hx3⟩ := a3 b1
              exact hx3 (b2 x hx1 hx2)
            · exact hnoE E' hE' a2
        have hK2 : K ≤ ↑(st.tlog T0).length := le_trans h2 (h_ack_le_tlog J T0)
        exact deep_f3b th.entryTerm st.tlog h_tlog_terms_le h_tlog_terms_pos (st.logs i)
          (st.votedLog J (st.currentTerm i)) (h_log_match i)
          (fun K' X g1 g2 g3 => h_voted_log_match J _ i K' X hvj g1 g2 g3)
          (st.currentTerm i - 1) (fun K' g1 g2 => Int.le_sub_one_of_lt (h_cand_log_lt i K' hcand g1 g2))
          T0 K h1 hvl.1 hK2 hvl.2 h4 (h_voted_utd J _ i hvj hcand rfl)
          (fun T n0 g1 g2 g3 g4 g5 => deep_has_f2 th.entryTerm st.tlog st.electionHistory th.eterm th.eentries
            h_tlog_elected h_election_in_tlog h_election_entries_lt T0 K (st.currentTerm i) hgood T n0 g1
            (Int.lt_of_le_sub_one g2) g3 g4 g5)
  · have hEo := hE hnew
    obtain ⟨Q, hQ, hQv⟩ := h_election_votes E hEo
    refine ⟨Q, hQ, fun J hJ => ⟨(hQv J hJ).1, fun T0 K h1 h2 h3 h4 => ?_⟩⟩
    by_cases hT0 : st.currentTerm i = T0
    · exfalso
      have hl := h_ack_le_tlog J T0
      have hz : (st.tlog T0).length = 0 := by
        by_contra hnz
        obtain ⟨E'', hE'', het''⟩ := h_tlog_elected T0 (by omega)
        exact hnoE E'' hE'' (by rw [het'', hT0])
      rw [hz] at hl
      simp at hl
      omega
    · rw [if_neg hT0] at h4 ⊢
      rcases (hQv J hJ).2 T0 K h1 h2 h3 h4 with h | ⟨E', hE', a1, a2, a3⟩
      · exact Or.inl h
      · exact Or.inr ⟨E', fun _ => hE', a1, a2, a3⟩

@[veil]
theorem AdvanceCommitIndex_commit_ackq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_ackq, match_le_ack, leader_tlog, latest_cfg, latest_cfg_idx]
  rcases has with ⟨_, _, _, _, _, _, hCread, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  intro x hL n hlt hle hx hqx hterm
  rw [if_pos hlt]
  intro C hC hpos
  by_cases hnew : th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n) = C
  · subst hnew
    obtain ⟨hcs, hct, hce⟩ := hCread i (st.currentTerm i) (listSubSeq (st.logs i) 1 n)
    have hpos' := hpos
    rw [hce] at hpos'
    simp [listSubSeq] at hpos'
    have hlen : ((th.centries (th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n))).length : ℤ) = n := by
      rw [hce]
      simp [listSubSeq]
      omega
    refine ⟨_, fun h => (h rfl).elim, le_rfl, le_rfl, fun X _ _ => rfl, ?_⟩
    rw [hlen]
    rw [hct, h_leader_tlog i hL]
    rw [if_pos ⟨by omega, hle⟩] at hterm
    refine ⟨hterm, x, ↑(List.length (st.logs i)), hle, le_rfl, ?_, ?_⟩
    · rw [h_latest_cfg, h_latest_cfg_idx] at hqx
      convert hqx
    · intro S hS
      rw [hcs]
      rcases (hx S).1 hS with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans h (h_match_le_ack i S hL))
  · obtain ⟨C', hC', rest⟩ := h_commit_ackq C (hC hnew) hpos
    exact ⟨C', fun _ => hC', rest⟩

@[veil]
theorem ProposeConfigChange_config_sealed (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@config_sealed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [config_sealed, leader_tlog, leader_commit_ackq, leader_cci, entry_term_le_current, log_match, tlog_terms_le, latest_cfg_idx]
  intros
  rename_i g1 g2 g3 g4 g5 T K hK1 hK2 hKind hTerm
  have hmk := has.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hg, -⟩ := has
  by_cases hc : st.currentTerm i = T
  · subst hc
    have ht : st.tlog (st.currentTerm i) = st.logs i := h_leader_tlog i g1
    simp only [↓reduceIte] at hK2 hKind hTerm ⊢
    rw [frame_len_append] at hK2
    by_cases hKo : K ≤ ↑(st.logs i).length
    · rw [frame_nth_append _ _ K hK1 hKo] at hKind hTerm
      obtain ⟨C', hC', hct, h1, h2, h3, h4, h5, A, hq, hA⟩ := h_config_sealed _ K hK1 (by rw [ht]; exact hKo) (by rw [ht]; exact hKind) (by rw [ht]; exact hTerm)
      rw [ht] at h1 h4 h5 hq
      refine ⟨C', hC', hct, ?_, h2, h3, ?_, ?_, A, ?_, hA⟩
      · rw [frame_lci_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg (st.logs i) _ (K - 1) (by omega)]
        exact h1
      · intro X hX1 hX2
        rw [frame_nth_append _ _ X hX1 (by omega)]
        exact h4 X hX1 hX2
      · rw [frame_nth_append _ _ _ h3 (by omega)]
        exact h5
      · rw [frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ (K - 1) (by omega)]
        exact hq
    · have hKeq : K = ↑(st.logs i).length + 1 := by omega
      subst hKeq
      have hli := h_latest_cfg_idx i
      have hnn : ∀ (s : List logEntry) (b : ℤ), 0 ≤ th.latestConfigIdxIn s b := by
        intro s b
        by_cases h : th.latestConfigIdxIn s b = 0
        · omega
        · have := (hm s b h).1.1
          omega
      obtain ⟨C', hC', hct, hcs, hcl, hcn, A, N, hN1, hN2, hq, hA⟩ := h_leader_commit_ackq i g1 g3 g4
      have hkP : th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length ≤ st.commitIndex i := by
        by_contra hlt
        have hlt := not_le.mp hlt
        have hcfg : ¬ th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length = 0 := by omega
        obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm (st.logs i) _ hcfg
        have hT'le := h_entry_term_le_current i _ a1 a2
        obtain ⟨l1, l2⟩ := h_log_match i _ (st.commitIndex i) g3 (by omega) a2
        have h6 := h_tlog_terms_le (th.entryTerm (listNth (st.logs i) (th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length))) (st.commitIndex i) g3 (by omega)
        rw [l2] at h6
        have hTeq : th.entryTerm (listNth (st.logs i) (th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length)) = st.currentTerm i := by
          omega
        have h7 := h_leader_cci i g1 g2 (by rw [hli]; omega) (by rw [hli]; exact hTeq)
        rw [hli] at h7
        omega
      have hlciN : th.latestConfigIdxIn (st.logs i) N = th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length := by
        have le1 : th.latestConfigIdxIn (st.logs i) N ≤ th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length := by
          by_cases h : th.latestConfigIdxIn (st.logs i) N = 0
          · have := hnn (st.logs i) ↑(st.logs i).length
            omega
          · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm (st.logs i) N h
            exact hg (st.logs i) _ _ a1 a2 a3 (by omega)
        have le2 : th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length ≤ th.latestConfigIdxIn (st.logs i) N := by
          by_cases h : th.latestConfigIdxIn (st.logs i) ↑(st.logs i).length = 0
          · have := hnn (st.logs i) N
            omega
          · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hm (st.logs i) _ h
            exact hg (st.logs i) N _ a1 a2 a3 (by omega)
        omega
      refine ⟨C', hC', ?_, ?_, ?_, ?_, ?_, ?_, A, ?_, ?_⟩
      · exact hct
      · rw [Int.add_sub_cancel, frame_lci_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg (st.logs i) _ _ le_rfl, hcl]
        exact hkP
      · rw [hcl]; omega
      · rw [hcl]; omega
      · intro X hX1 hX2
        rw [hcl] at hX2
        rw [frame_nth_append _ _ X hX1 (by omega)]
        exact hcn X hX1 hX2
      · rw [hcl, frame_nth_append _ _ _ g3 (by omega)]
        exact g4
      · rw [Int.add_sub_cancel, frame_cfg_append th.entryKind EntryKind.ConfigEntry th.latestConfigIdxIn hm hg th.entryConfig th.allServers (st.logs i) _ _ le_rfl, ← hlciN]
        exact hq
      · intro S hS
        rw [hcs, hcl]
        exact hA S hS
  · simp only [if_neg hc] at hK2 hKind hTerm ⊢
    exact h_config_sealed T K hK1 hK2 hKind hTerm

@[veil]
theorem AdvanceCommitIndex_quorum_candidate_complete (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@quorum_candidate_complete ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [quorum_candidate_complete, LeaderCompleteness, election_votes, config_sealed, config_adjacent, latest_cfg, latest_cfg_idx, match_le_ack, leader_tlog, NumericDomains, voted_le_term, tlog_terms_le, tlog_terms_pos, tlog_match, tlog_elected, election_in_tlog, election_entries_lt, commit_in_tlog, commit_ackq, voted_utd, vote_has, voted_own_commits, voted_log_match, votes_granted, log_match]
  obtain ⟨-, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlcm, hlcg, -, -, -⟩ := has
  have hdr := role_EnumClass.distinct (role := role)
  simp [distinctN, andN, distinctPairs] at hdr
  have hFC : ¬ (Follower = Candidate) := by
    first | exact hdr.1 | exact hdr.2.1 | exact hdr.2.2 | exact fun h => hdr.1 h.symm | exact fun h => hdr.2.1 h.symm
  have htel : ∀ T : ℤ, (0 : ℤ) < ((st.tlog T).length : ℤ) → ∃ e, st.electionHistory e = true ∧ th.eterm e = T :=
    fun T h => h_tlog_elected T (by exact_mod_cast h)
  intro A hL n hlt hle hmem hq hterm
  have hLtl := h_leader_tlog i hL
  have hci := ((h_NumericDomains.1 i).2.1)
  have hn1 : 1 ≤ n := by omega
  rw [if_pos ⟨hn1, hle⟩] at hterm
  have hKt : th.entryTerm (listNth (st.tlog (st.currentTerm i)) n) = st.currentTerm i := by
    rw [hLtl]; exact hterm
  have hK2 : n ≤ ↑(List.length (st.tlog (st.currentTerm i))) := by rw [hLtl]; exact hle
  have hq' := hq
  rw [h_latest_cfg i, h_latest_cfg_idx i, ← hLtl] at hq'
  have hAm : ∀ s, s ∈ A → s = i ∨ n ≤ st.ackIdx s (st.currentTerm i) := by
    intro s hs
    rcases (hmem s).1 hs with h | h
    · exact Or.inl h
    · right; have := h_match_le_ack i s hL; omega
  have H := deep_aci_has th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig th.allServers
    th.latestConfigIdxIn st.tlog st.commitHistory th.cterm th.centries st.electionHistory th.eterm th.eentries
    th.eserver st.voted st.currentTerm st.ackIdx hlcm hlcg h_tlog_terms_le h_config_adjacent h_tlog_match
    (fun T K h1 h2 h3 h4 => by
      obtain ⟨c, a1, a2, a3, a4, a5, a6, a7, -⟩ := h_config_sealed T K h1 h2 h3 h4
      exact ⟨c, a1, a2, a3, a4, a5, a6, a7⟩)
    h_LeaderCompleteness htel h_election_in_tlog
    h_election_entries_lt h_voted_le_term
    (fun e he => by
      obtain ⟨Q, hQ, hQm⟩ := h_election_votes e he
      exact ⟨Q, by convert hQ, hQm⟩)
    i (st.currentTerm i) n rfl hn1 hK2 hKt A (by convert hq') hAm
  obtain ⟨hcs0, hct0, hce0⟩ := hcr i (st.currentTerm i) (listSubSeq (st.logs i) 1 n)
  have hlenR : ((listSubSeq (st.logs i) 1 n).length : ℤ) = n := ml_len_subSeq1 _ n (by omega)
  generalize hRdef : th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n) = R at hcs0 hct0 hce0 ⊢
  have hcH : ∀ c, (st.commitHistory c || @decide (c = R) (Classical.propDecidable _)) = true →
      st.commitHistory c = true ∨ c = R := by
    intro c h; simpa using h
  have hcH1 : ∀ c, st.commitHistory c = true → (st.commitHistory c || @decide (c = R) (Classical.propDecidable _)) = true := by
    intro c h; simp [h]
  have hcHR : (st.commitHistory R || @decide (R = R) (Classical.propDecidable _)) = true := by simp
  have hLC' : ∀ (c : commitRec) (e : electionRec) (k : ℤ),
      (st.commitHistory c || @decide (c = R) (Classical.propDecidable _)) = true →
      st.electionHistory e = true → 1 ≤ k → k ≤ ((th.centries c).length : ℤ) → th.cterm c < th.eterm e →
      k ≤ ((th.eentries e).length : ℤ) ∧ listNth (th.eentries e) k = listNth (th.centries c) k := by
    intro c e k hc he hk1 hk2 hct
    rcases hcH c hc with hc | rfl
    · exact h_LeaderCompleteness c e k hc he hk1 hk2 hct
    · rw [hce0] at hk2 ⊢
      rw [hct0] at hct
      obtain ⟨hkn, hke⟩ := ml_subSeq1 (st.logs i) n k hk1 hk2
      obtain ⟨H1, H2⟩ := H e he hct
      exact ⟨by omega, by rw [hke, H2 k hk1 hkn, hLtl]⟩
  have hcit' : ∀ (c : commitRec) (J : ℤ), (st.commitHistory c || @decide (c = R) (Classical.propDecidable _)) = true →
      1 ≤ J → J ≤ ((th.centries c).length : ℤ) →
      J ≤ ((st.tlog (th.cterm c)).length : ℤ) ∧ listNth (st.tlog (th.cterm c)) J = listNth (th.centries c) J := by
    intro c J hc hJ1 hJ2
    rcases hcH c hc with hc | rfl
    · exact h_commit_in_tlog c J hc hJ1 hJ2
    · rw [hce0] at hJ2 ⊢
      rw [hct0, hLtl]
      obtain ⟨hJn, hJe⟩ := ml_subSeq1 (st.logs i) n J hJ1 hJ2
      exact ⟨by omega, hJe.symm⟩
  have KEY : ∀ (C : commitRec) (S : server) (J : ℤ), (¬R = C → st.commitHistory C = true) →
      st.pcRole S = Candidate → th.cterm C < st.currentTerm S →
      ((Finset.card (st.latestConfig S) : ℕ) : ℤ) < (((st.votesGranted S ∩ st.latestConfig S).card : ℕ) : ℤ) * 2 →
      1 ≤ J → J ≤ ((th.centries C).length : ℤ) →
      J ≤ ((st.logs S).length : ℤ) ∧ listNth (st.logs S) J = listNth (th.centries C) J := by
    intro C S J hC hS hlt' hqS hJ1 hJ2
    by_cases hCe : R = C
    case neg => exact h_quorum_candidate_complete C S J (hC hCe) hS hlt' hqS hJ1 hJ2
    rw [← hCe] at hJ2 hlt' ⊢
    rw [h_latest_cfg, h_latest_cfg_idx] at hqS
    exact deep_qcc_core th.entryTerm th.entryKind EntryKind.ConfigEntry th.entryConfig th.allServers
      th.latestConfigIdxIn st.tlog (fun c => st.commitHistory c || @decide (c = R) (Classical.propDecidable _))
      th.cterm th.centries
      th.cserver st.ackIdx st.electionHistory th.eterm th.eentries hlcm hlcg h_tlog_terms_le h_config_adjacent
      h_tlog_match
      (fun T K h1 h2 h3 h4 => by
        obtain ⟨c, a1, rest⟩ := h_config_sealed T K h1 h2 h3 h4
        exact ⟨c, hcH1 c a1, rest⟩)
      (fun c hc hpos => by
        rcases hcH c hc with hc | rfl
        · obtain ⟨c', hc', rest⟩ := h_commit_ackq c hc hpos
          exact ⟨c', hcH1 c' hc', rest⟩
        · refine ⟨c, hcHR, le_rfl, le_rfl, fun X _ _ => rfl, ?_, A, ((st.tlog (st.currentTerm i)).length : ℤ),
            ?_, ?_, ?_, ?_⟩
          · rw [hct0, hce0, hlenR]; exact hKt
          · rw [hce0, hlenR]; exact hK2
          · rw [hct0]
          · rw [hct0]; convert hq'
          · intro s hs
            rw [hcs0, hce0, hlenR, hct0]
            exact hAm s hs)
      hLC' htel h_election_in_tlog h_election_entries_lt hcit' (st.currentTerm S) (st.logs S)
      (h_log_match _) _ hqS
      (fun c hc hct hk hkt ⟨j, hjV, hj⟩ => by
        have hvj : st.voted j (st.currentTerm S) S = true :=
          h_votes_granted S j (by rw [hS]; exact fun h => hFC h.symm) hjV
        refine deep_va th.entryTerm st.tlog h_tlog_terms_le h_tlog_terms_pos
          (fun c => st.commitHistory c || @decide (c = R) (Classical.propDecidable _)) th.cterm
          th.centries st.electionHistory th.eterm th.eentries hLC' htel
          h_election_in_tlog h_election_entries_lt hcit' (st.logs S)
          (st.votedLog j (st.currentTerm S)) (h_log_match _)
          (fun K X h1 h2 h3 => h_voted_log_match j _ _ K X hvj h1 h2 h3)
          (h_voted_utd j _ _ hvj hS rfl) c hc hk hkt ?_
        rcases hj with hjs | hjack
        · rcases hcH c hc with hc0 | rfl
          · exact ⟨(h_voted_own_commits j _ _ c _ hvj hc0 hjs.symm hct hk le_rfl).1,
              fun X hX1 hX2 => (h_voted_own_commits j _ _ c X hvj hc0 hjs.symm hct hX1 hX2).2⟩
          · exfalso
            rw [hcs0] at hjs
            subst hjs
            have := h_voted_le_term _ _ _ hvj
            rw [hct0] at hct
            omega
        · exact deep_ack_has st.tlog (fun c => st.commitHistory c || @decide (c = R) (Classical.propDecidable _))
            th.cterm th.centries
            st.electionHistory th.eterm th.eentries hLC' hcit' c hc _ _
            (h_vote_has j (th.cterm c) _ _ _ hk hjack hct hvj))
      R hcHR hlt' J hJ1 hJ2
  split_ifs with hm1 hm2 hm2
  all_goals first
    | exact KEY
    | exact h_quorum_candidate_complete
    | (intro C S J hC hS
       by_cases hiS : i = S
       · rw [if_pos hiS] at hS
         exact (hFC hS).elim
       · rw [if_neg hiS] at hS
         first | exact KEY C S J hC hS | exact h_quorum_candidate_complete C S J hC hS)

@[veil]
theorem AdvanceCommitIndex_leader_commit_ackq (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) role logEntry (List logEntry) message electionRec commitRec
            __veil_f)
          (State.Label.toCodomain server value (Finset server) role logEntry (List logEntry) message electionRec
            commitRec __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory server value (Finset server) role logEntry (List logEntry) message electionRec commitRec)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v9.AdvanceCommitIndex._veil_dec_type_0 server value (Finset server) role logEntry (List logEntry)
          message electionRec commitRec χ χ_rep (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq) server_dec_eq server_inhabited value_dec_eq
          value_inhabited (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role_dec_eq role_inhabited role_Enum
          logEntry_dec_eq logEntry_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message_dec_eq message_inhabited
          electionRec_dec_eq electionRec_inhabited commitRec_dec_eq commitRec_inhabited] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@leader_commit_ackq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v9.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.serverSet_inhabited server) role role_dec_eq role_inhabited role_Enum
          logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v9.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v9.proof_inst.lq logEntry logEntry_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [leader_commit_ackq, match_le_ack, latest_cfg, latest_cfg_idx]
  rcases has with ⟨_, _, _, _, _, _, hCread, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub, _, _, _, _, _, _⟩
  intro x hL n hlt hle hx hqx hterm
  obtain ⟨hcs, hct, hce⟩ := hCread i (st.currentTerm i) (listSubSeq (st.logs i) 1 n)
  split_ifs
  all_goals try (exfalso; omega)
  all_goals
    intro L hL' hp ht
    by_cases hiL : i = L
    · subst hiL
      rw [if_pos rfl] at hp ht ⊢
      have hlen : ((th.centries (th.makeCommit i (st.currentTerm i) (listSubSeq (st.logs i) 1 n))).length : ℤ) = n := by
        rw [hce]
        simp [listSubSeq]
        omega
      refine ⟨_, fun h => (h rfl).elim, hct, hcs, hlen, fun X h1 h2 => ?_, x, ↑(List.length (st.logs i)), hle, le_rfl, ?_, ?_⟩
      · rw [hce, hsub (st.logs i) 1 n X h1 (by omega) (by omega) (by omega)]
        congr 1
        omega
      · rw [h_latest_cfg, h_latest_cfg_idx] at hqx
        convert hqx
      · intro S hS
        rcases (hx S).1 hS with h | h
        · exact Or.inl h
        · exact Or.inr (le_trans h (h_match_le_ack i S hL))
    · rw [if_neg hiL] at hp ht ⊢
      try rw [if_neg hiL] at hL'
      obtain ⟨C', hC', rest⟩ := h_leader_commit_ackq L hL' hp ht
      exact ⟨C', fun _ => hC', rest⟩
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/hashicorp-raft-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end HashicorpRaft_v9
