import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Original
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

veil module HashicorpRaft_v11

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
open HashicorpRaftShared
open HashicorpRaftShared.role
open HashicorpRaftShared.EntryKind
open HashicorpRaftShared.MsgKind
open HashicorpRaftShared.SubKind

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

type server
type value
type serverSet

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

type commitSet
type electionSet
instantiate committed : TLA.FinSet commitRec commitSet
instantiate elected : TLA.FinSet electionRec electionSet

function currentTerm : server → Int
function votedFor : server → server
relation votedForDef : server → Bool
function logs : server → logSeq
function pcRole : server → role
function commitIndex : server → Int
function nextIndex : server → server → Int
function matchIndex : server → server → Int
function votesGranted : server → serverSet
function leaseContact : server → serverSet
function committedConfigIndex : server → Int
function latestConfigIndex : server → Int
function latestConfig : server → serverSet
relation pendingVoteDef : server → Bool
function pendingVoteCand : server → server
function pendingVoteTerm : server → Int
individual elections : electionSet
individual commits : commitSet
-- Ghost history (add_ghost): every message ever sent; the log of each term's leader;
-- each candidate's log at its timeout; each election's voters and configuration;
-- the highest index each server accepted in each term.
relation sent : message → Bool
function leaderLog : Int → logSeq
function candLog : server → Int → logSeq
function elecVotes : server → Int → serverSet
function elecCfg : server → Int → serverSet
function acc : server → Int → Int
-- Ghost: each leader commit's quorum and configuration (by term and index); the commit index a
-- configuration change was proposed at (by term and the change's index); each server's latest
-- commit record's term.
function commitQ : Int → Int → serverSet
function commitCfg : Int → Int → serverSet
function fixIdx : Int → Int → Int
function lastCT : server → Int
-- Ghost: whether a term has had an election, and its winner.
relation termElected : Int → Bool
function termLeader : Int → server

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

ghost relation commitHistory (c : commitRec) := FinSet.mem c commits
ghost relation electionHistory (e : electionRec) := FinSet.mem e elections

attribute [local nextSimp, local smtSimp] commitHistory electionHistory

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
  leaseContact S := FinSet.empty
  latestConfig S := allServers
  committedConfigIndex S := (0 : Int)
  latestConfigIndex S := (0 : Int)
  pendingVoteDef S := false
  pendingVoteCand S := nilServer
  pendingVoteTerm S := (0 : Int)
  elections := FinSet.empty
  commits := FinSet.empty
  sent M := false
  leaderLog T := TSeq.empty
  candLog S T := TSeq.empty
  elecVotes S T := FinSet.empty
  elecCfg S T := allServers
  acc S T := (0 : Int)
  commitQ T K := FinSet.empty
  commitCfg T K := allServers
  fixIdx T K := (0 : Int)
  lastCT S := (0 : Int)
  termElected T := false
  termLeader T := nilServer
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
  -- SetToBag adds exactly one request for each eligible destination.
  sent M := sent M ∨ (mdest M ≠ i ∧ FinSet.mem (mdest M) targets ∧
    M = makeMessage (.RequestVoteRequest) (.NoSub) newTerm lastT lastI false 0 0 TSeq.empty 0 false 0 i (mdest M))
  candLog i newTerm := logs i
}

/-! `HandleRequestVoteRequest` is a four-way disjunction whose first branch
(reject while `Follower`) overlaps the other three, so the branches become four
separate actions rather than one `if`-chain. -/

action HandleRequestVoteRequest_FollowerReject {
  let m : message :| sent m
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
  sent reply := true
}

action HandleRequestVoteRequest_Reject {
  let m : message :| sent m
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
  sent reply := true
  if (mterm m) > oldTerm then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
}

action HandleRequestVoteRequest_GrantSameTerm {
  let m : message :| sent m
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
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
    0 true 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  sent reply := true
}

action HandleRequestVoteRequest_GrantHigherTerm {
  let m : message :| sent m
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
  pendingVoteDef i := false
  pendingVoteCand i := nilServer
  pendingVoteTerm i := (0 : Int)
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) trm 0
    0 true 0 0
    TSeq.empty 0 false 0
    i cand)
  sent reply := true
}

action HandleRequestVoteResponse {
  let m : message :| sent m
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
  leaseContact i := FinSet.empty
  -- RecordEvents: this is the only action that makes a server a Leader.
  elections := FinSet.insert (makeElection i (currentTerm i) (logs i)) elections
  elecVotes i (currentTerm i) := votesGranted i
  termElected (currentTerm i) := true
  termLeader (currentTerm i) := i
  elecCfg i (currentTerm i) := latestConfig i
  leaderLog (currentTerm i) := logs i
}

action ClientRequest (i : server) (v : value) {
  require isValue v
  require pcRole i = Leader
  logs i := TSeq.append (logs i)
    (makeEntry (currentTerm i) (.ValueEntry) FinSet.empty v)
  leaderLog (currentTerm i) := logs i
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
  leaderLog (currentTerm i) := newLog
  fixIdx (currentTerm i) (TSeq.len newLog) := commitIndex i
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
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Replicate) (currentTerm i) 0
    0 false prevIdx prevTerm
    entries (commitIndex i) false 0
    i j)
  sent reply := true
}

action SendHeartbeat (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i j)
  sent reply := true
}

-- The three disjuncts are guarded by `mterm < currentTerm`, `≥ ∧ ¬logOk` and
-- `≥ ∧ logOk`, which are mutually exclusive, so one `if`-chain suffices.
action HandleAppendEntriesRequest {
  let m : message :| sent m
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
    sent reply := true
  else
    if ¬ logOk then
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i ((msource m)))
      sent reply := true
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
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 true ((mprevLogIndex m) + (TSeq.len (mentries m)))
        i ((msource m)))
      sent reply := true
      acc i (mterm m) := maxI (acc i (mterm m)) ((mprevLogIndex m) + (TSeq.len (mentries m)))
      currentTerm i := (mterm m)
      pcRole i := Follower
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
      -- RecordEvents; `currentTerm'[i]` is `(mterm m)`.
      if newCommitIdx > oldCommit then
        commits := FinSet.insert (makeCommit i ((mterm m)) (TSeq.subSeq newLog 1 newCommitIdx)) commits
        lastCT i := (mterm m)
}

action HandleReplicateResponse {
  let m : message :| sent m
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Replicate)
  let i := (mdest m)
  require pcRole i = Leader
  if (mterm m) > currentTerm i then
    currentTerm i := (mterm m)
    pcRole i := Follower
    votedFor i := nilServer
    votedForDef i := false
    leaseContact i := FinSet.empty
  else
    if (mterm m) = currentTerm i then
      if (msuccess m) then
        nextIndex i (msource m) := maxI (nextIndex i (msource m)) ((mmatchIndex m) + (1 : Int))
        matchIndex i (msource m) := maxI (matchIndex i (msource m)) (mmatchIndex m)
        leaseContact i := FinSet.insert (msource m) (leaseContact i)
      else
        nextIndex i (msource m) := maxI 1 (nextIndex i (msource m) - (1 : Int))
}

action HandleHeartbeatResponse {
  let m : message :| sent m
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Heartbeat)
  let i := (mdest m)
  require pcRole i = Leader
  leaseContact i := FinSet.insert (msource m) (leaseContact i)
}

action AdvanceCommitIndex (i : server) {
  require pcRole i = Leader
  let oldCommit := commitIndex i
  let lastIdx := (TSeq.len (logs i))
  let voters := latestConfig i
  -- CHOOSE the unique maximum of agreeIdxs. There is no candidate exactly
  -- when the source's agreeIdxs = {}; the source action is then disabled.
  -- Weakened (chain): any agreed index of the current term, not only the greatest, with an
  -- explicit quorum of servers that store it.
  let newCommitIdx : Int :|
    oldCommit < newCommitIdx ∧ newCommitIdx ≤ lastIdx ∧
    logTermAt (logs i) newCommitIdx = currentTerm i
  let cq : serverSet :| (∀ s, FinSet.mem s cq → s = i ∨ matchIndex i s ≥ newCommitIdx) ∧
    FinSet.card (FinSet.inter cq voters) * 2 > FinSet.card voters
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
    commits := FinSet.insert (makeCommit i (currentTerm i) ((TSeq.subSeq (logs i) 1 newCommitIdx))) commits
    lastCT i := currentTerm i
  commitQ (currentTerm i) newCommitIdx := cq
  commitCfg (currentTerm i) newCommitIdx := voters
}

action CheckLeaderLease (i : server) {
  require pcRole i = Leader
  let voters := latestConfig i
  let contacted := FinSet.inter voters (FinSet.insert i (leaseContact i))
  if ¬ (FinSet.card contacted * 2 > FinSet.card voters) then
    pcRole i := Follower
  leaseContact i := FinSet.empty
}

action Crash (i : server) {
  pcRole i := Follower
  commitIndex i := (0 : Int)
  nextIndex i J := (1 : Int)
  matchIndex i J := (0 : Int)
  votesGranted i := FinSet.empty
  leaseContact i := FinSet.empty
  -- (chain) The vote survives a crash unless it is the current term's unpersisted pending vote.
  if pendingVoteDef i ∧ pendingVoteTerm i = currentTerm i then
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

-- The source's four `mtype` disjuncts all carry the same term test, so their
-- disjunction is exactly `(mterm m) < currentTerm[(mdest m)]`.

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
  (∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧
    0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s) ∧
  (∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t) ∧
  (∀ m, sent m → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)) ∧
  (∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ (entryTerm (TSeq.nth (logs s) k))) ∧
  (∀ e, electionHistory e → 0 ≤ (eterm e)) ∧
  (∀ c, commitHistory c → 0 ≤ (cterm c))

-- lemma module QuorumLemmas
section
theorem quorum_key {α : Type} [DecidableEq α] (A B C : Finset α)
    (h : C.card < (A ∩ C).card + (B ∩ C).card) : ∃ x ∈ A, x ∈ B ∧ x ∈ C := by
  have h1 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h2 : ((A ∩ C) ∪ (B ∩ C)).card ≤ C.card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with hx | hx <;> exact hx.2
  have h3 : 0 < ((A ∩ C) ∩ (B ∩ C)).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h3
  simp only [Finset.mem_inter] at hx
  exact ⟨x, hx.1.1, hx.2.1, hx.1.2⟩

theorem quorum_same {α : Type} [DecidableEq α] (A B C : Finset α)
    (h1 : (C.card : Int) < (A ∩ C).card * 2) (h2 : (C.card : Int) < (B ∩ C).card * 2) :
    ∃ x ∈ A, x ∈ B ∧ x ∈ C :=
  quorum_key A B C (by omega)

theorem quorum_add {α : Type} [DecidableEq α] (A B C : Finset α) (y : α) (hy : y ∉ C)
    (h1 : (C.card : Int) < (A ∩ C).card * 2)
    (h2 : ((insert y C).card : Int) < (B ∩ insert y C).card * 2) :
    ∃ x ∈ A, x ∈ B ∧ x ∈ C := by
  have hc : (insert y C).card = C.card + 1 := Finset.card_insert_of_notMem hy
  have hs : (B ∩ insert y C) ⊆ insert y (B ∩ C) := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
    rcases hx with ⟨hb, hx | hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hb, hx⟩
  have h3 := Finset.card_le_card hs
  have h4 := Finset.card_insert_le y (B ∩ C)
  apply quorum_key A B C
  omega

theorem quorum_remove {α : Type} [DecidableEq α] (A B C : Finset α) (y : α) (hy : y ∈ C)
    (h1 : (C.card : Int) < (A ∩ C).card * 2)
    (h2 : ((C.erase y).card : Int) < (B ∩ C.erase y).card * 2) :
    ∃ x ∈ A, x ∈ B ∧ x ≠ y ∧ x ∈ C := by
  have hc : (C.erase y).card = C.card - 1 := Finset.card_erase_of_mem hy
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨y, hy⟩
  have hs : (A ∩ C) ⊆ insert y (A ∩ C.erase y) := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨hx.1, hxy, hx.2⟩
  have h3 := Finset.card_le_card hs
  have h4 := Finset.card_insert_le y (A ∩ C.erase y)
  obtain ⟨x, hxA, hxB, hxC⟩ := quorum_key A B (C.erase y) (by omega)
  rw [Finset.mem_erase] at hxC
  exact ⟨x, hxA, hxB, hxC.1, hxC.2⟩
end

-- lemma module ReconfigCore
section
theorem rc_lci_nonneg {E K : Type} {nth : List E → ℤ → E} {kind : E → K} {cK : K}
    {lci : List E → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (s : List E) (b : ℤ) : 0 ≤ lci s b := by
  by_cases h : lci s b = 0
  · omega
  · have := (hmem s b h).1.1
    omega

theorem rc_lci_le_of_agree {E K : Type} {nth : List E → ℤ → E} {kind : E → K} {cK : K}
    {lci : List E → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (A B : List E) (b x : ℤ) (hB : b ≤ ↑B.length)
    (hag : ∀ j : ℤ, 1 ≤ j → j ≤ b → nth A j = nth B j) (hx : x ≤ b) : lci A x ≤ lci B x := by
  by_cases h : lci A x = 0
  · rw [h]; exact rc_lci_nonneg hmem B x
  · obtain ⟨⟨h1, _, h3⟩, h4⟩ := hmem A x h
    refine hgr B x (lci A x) h1 (by omega) ?_ h4
    rw [← hag _ h1 (by omega)]; exact h3

theorem rc_lci_eq_of_agree {E K : Type} {nth : List E → ℤ → E} {kind : E → K} {cK : K}
    {lci : List E → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (A B : List E) (b x : ℤ) (hA : b ≤ ↑A.length) (hB : b ≤ ↑B.length)
    (hag : ∀ j : ℤ, 1 ≤ j → j ≤ b → nth A j = nth B j) (hx : x ≤ b) : lci A x = lci B x :=
  le_antisymm (rc_lci_le_of_agree hmem hgr A B b x hB hag hx)
    (rc_lci_le_of_agree hmem hgr B A b x hA (fun j h1 h2 => (hag j h1 h2).symm) hx)

theorem rc_term_mono {E : Type} {nth : List E → ℤ → E} {term : E → ℤ} {LL : ℤ → List E}
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (L : List E)
    (hcons : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L.length →
      k ≤ ↑(LL (term (nth L k))).length ∧ nth L j = nth (LL (term (nth L k))) j)
    (j k : ℤ) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ ↑L.length) : term (nth L j) ≤ term (nth L k) := by
  obtain ⟨hl, he⟩ := hcons k j hj hjk hk
  have he2 := (hcons k k (by omega) le_rfl hk).2
  calc term (nth L j) = term (nth (LL (term (nth L k))) j) := congrArg term he
    _ ≤ term (nth (LL (term (nth L k))) k) := hMono _ j k hj hjk hl
    _ = term (nth L k) := (congrArg term he2).symm

theorem rc_cfg_held {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (T : ℤ) (L1 L2 : List E)
    (hcons1 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L1.length →
      k ≤ ↑(LL (term (nth L1 k))).length ∧ nth L1 j = nth (LL (term (nth L1 k))) j)
    (hbelow1 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L1.length → term (nth L1 k) < T)
    (hact2 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L2.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L2 j = nth (LL t) j)
    (z : ℤ) (hz1 : 1 ≤ z) (hz2 : z ≤ ↑L1.length) (hzk : kind (nth L1 z) = cK) :
    ∃ q : ℤ, lci L1 (z - 1) ≤ q ∧ q < z ∧ 1 ≤ q ∧ q ≤ ↑L2.length ∧
      term (nth L1 q) = term (nth L1 z) ∧ ∀ j : ℤ, 1 ≤ j → j ≤ q → nth L1 j = nth L2 j := by
  obtain ⟨hzl, -⟩ := hcons1 z z hz1 le_rfl hz2
  have hag : ∀ j : ℤ, 1 ≤ j → j ≤ z → nth L1 j = nth (LL (term (nth L1 z))) j :=
    fun j h1 h2 => (hcons1 z j h1 h2 hz2).2
  have hk : kind (nth (LL (term (nth L1 z))) z) = cK := by
    rw [← hag z hz1 le_rfl]; exact hzk
  have ht : term (nth (LL (term (nth L1 z))) z) = term (nth L1 z) := by
    rw [← hag z hz1 le_rfl]
  obtain ⟨hA, hB, hC, hD, hE, -⟩ := hCfg _ z hz1 hzl hk ht
  have hlci : lci L1 (z - 1) = lci (LL (term (nth L1 z))) (z - 1) :=
    rc_lci_eq_of_agree hmem hgr L1 _ z (z - 1) hz2 hzl hag (by omega)
  obtain ⟨hq2, hq⟩ := hact2 _ _ hE (hbelow1 z hz1 hz2)
  refine ⟨fix (term (nth L1 z)) z, by omega, hB, hC, hq2, ?_, ?_⟩
  · rw [hag _ hC (by omega)]; exact hD
  · intro j h1 h2
    rw [hq j h1 h2]; exact hag j h1 (by omega)

theorem rc_adj {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (T : ℤ) (L1 L2 : List E) (p1 p2 : ℤ)
    (hP1 : p1 = 0 ∨ (1 ≤ p1 ∧ p1 ≤ ↑L1.length ∧ kind (nth L1 p1) = cK))
    (hG1 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L1.length → kind (nth L1 k) = cK → k ≤ p1)
    (hP2 : p2 = 0 ∨ (1 ≤ p2 ∧ p2 ≤ ↑L2.length ∧ kind (nth L2 p2) = cK))
    (hG2 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L2.length → kind (nth L2 k) = cK → k ≤ p2)
    (hcons2 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L2.length →
      k ≤ ↑(LL (term (nth L2 k))).length ∧ nth L2 j = nth (LL (term (nth L2 k))) j)
    (hbelow2 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L2.length → term (nth L2 k) < T)
    (hact1 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L1.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L1 j = nth (LL t) j)
    (hp : p1 ≤ ↑L2.length) (hag : ∀ j : ℤ, 1 ≤ j → j ≤ p1 → nth L1 j = nth L2 j) :
    (if p1 = 0 then allS else ecfg (nth L1 p1)) = (if p2 = 0 then allS else ecfg (nth L2 p2)) ∨
    (∃ y, y ∉ (if p1 = 0 then allS else ecfg (nth L1 p1)) ∧
      (if p2 = 0 then allS else ecfg (nth L2 p2)) = insert y (if p1 = 0 then allS else ecfg (nth L1 p1))) ∨
    (∃ y, y ∈ (if p1 = 0 then allS else ecfg (nth L1 p1)) ∧
      (if p2 = 0 then allS else ecfg (nth L2 p2)) = (if p1 = 0 then allS else ecfg (nth L1 p1)).erase y) := by
  have hp1nn : 0 ≤ p1 := by rcases hP1 with h | h <;> omega
  have hle : p1 ≤ p2 := by
    rcases hP1 with h | ⟨h1, h2, h3⟩
    · rcases hP2 with h' | h' <;> omega
    · apply hG2 p1 h1 hp
      rw [← hag p1 h1 le_rfl]; exact h3
  rcases eq_or_lt_of_le hle with heq | hlt
  · left
    subst heq
    by_cases h0 : p1 = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, hag p1 (by omega) le_rfl]
  · right
    obtain ⟨h21, h22, h23⟩ : 1 ≤ p2 ∧ p2 ≤ ↑L2.length ∧ kind (nth L2 p2) = cK := by
      rcases hP2 with h | h
      · omega
      · exact h
    obtain ⟨hl2, -⟩ := hcons2 p2 p2 h21 le_rfl h22
    have hagT : ∀ j : ℤ, 1 ≤ j → j ≤ p2 → nth L2 j = nth (LL (term (nth L2 p2))) j :=
      fun j a b => (hcons2 p2 j a b h22).2
    have hpar : lci L2 (p2 - 1) = p1 := by
      apply le_antisymm
      · by_cases hz : lci L2 (p2 - 1) = 0
        · omega
        · obtain ⟨⟨hz1, hz2, hz3⟩, hz4⟩ := hmem L2 (p2 - 1) hz
          obtain ⟨q, hq1, hq2, hq3, hq4, -, hq6⟩ :=
            rc_cfg_held hmem hgr hCfg T L2 L1 hcons2 hbelow2 hact1 p2 h21 h22 h23
          apply hG1 _ hz1 (by omega)
          rw [← hq6 _ hz1 (by omega)]; exact hz3
      · rcases hP1 with h | ⟨h1, h2, h3⟩
        · rw [h]; exact rc_lci_nonneg hmem L2 (p2 - 1)
        · refine hgr L2 (p2 - 1) p1 h1 (by omega) ?_ (by omega)
          rw [← hag p1 h1 le_rfl]; exact h3
    have hparT : lci (LL (term (nth L2 p2))) (p2 - 1) = p1 := by
      rw [← hpar]
      exact (rc_lci_eq_of_agree hmem hgr L2 _ p2 (p2 - 1) h22 hl2 hagT (by omega)).symm
    have hk : kind (nth (LL (term (nth L2 p2))) p2) = cK := by
      rw [← hagT p2 h21 le_rfl]; exact h23
    have ht : term (nth (LL (term (nth L2 p2))) p2) = term (nth L2 p2) := by
      rw [← hagT p2 h21 le_rfl]
    have hadj := (hCfg _ p2 h21 hl2 hk ht).2.2.2.2.2
    rw [hparT] at hadj
    have e1 : (if p1 = 0 then allS else ecfg (nth (LL (term (nth L2 p2))) p1)) =
        (if p1 = 0 then allS else ecfg (nth L1 p1)) := by
      by_cases h0 : p1 = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0, hag p1 (by omega) le_rfl, hagT p1 (by omega) (by omega)]
    have e2 : (if p2 = 0 then allS else ecfg (nth L2 p2)) = ecfg (nth (LL (term (nth L2 p2))) p2) := by
      rw [if_neg (by omega), ← hagT p2 h21 le_rfl]
    rw [e1] at hadj
    rw [e2]
    exact hadj

theorem rc_close_core {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (T : ℤ) (L1 L2 : List E) (p1 p2 : ℤ)
    (hP1 : p1 = 0 ∨ (1 ≤ p1 ∧ p1 ≤ ↑L1.length ∧ kind (nth L1 p1) = cK))
    (hG1 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L1.length → kind (nth L1 k) = cK → k ≤ p1)
    (hP2 : p2 = 0 ∨ (1 ≤ p2 ∧ p2 ≤ ↑L2.length ∧ kind (nth L2 p2) = cK))
    (hG2 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L2.length → kind (nth L2 k) = cK → k ≤ p2)
    (hcons1 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L1.length →
      k ≤ ↑(LL (term (nth L1 k))).length ∧ nth L1 j = nth (LL (term (nth L1 k))) j)
    (hcons2 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L2.length →
      k ≤ ↑(LL (term (nth L2 k))).length ∧ nth L2 j = nth (LL (term (nth L2 k))) j)
    (hbelow1 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L1.length → term (nth L1 k) < T)
    (hbelow2 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L2.length → term (nth L2 k) < T)
    (hact1 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L1.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L1 j = nth (LL t) j)
    (hact2 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L2.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L2 j = nth (LL t) j) :
    (if p1 = 0 then allS else ecfg (nth L1 p1)) = (if p2 = 0 then allS else ecfg (nth L2 p2)) ∨
    (∃ y, y ∉ (if p1 = 0 then allS else ecfg (nth L1 p1)) ∧
      (if p2 = 0 then allS else ecfg (nth L2 p2)) = insert y (if p1 = 0 then allS else ecfg (nth L1 p1))) ∨
    (∃ y, y ∈ (if p1 = 0 then allS else ecfg (nth L1 p1)) ∧
      (if p2 = 0 then allS else ecfg (nth L2 p2)) = (if p1 = 0 then allS else ecfg (nth L1 p1)).erase y) ∨
    (∃ y, y ∉ (if p2 = 0 then allS else ecfg (nth L2 p2)) ∧
      (if p1 = 0 then allS else ecfg (nth L1 p1)) = insert y (if p2 = 0 then allS else ecfg (nth L2 p2))) ∨
    (∃ y, y ∈ (if p2 = 0 then allS else ecfg (nth L2 p2)) ∧
      (if p1 = 0 then allS else ecfg (nth L1 p1)) = (if p2 = 0 then allS else ecfg (nth L2 p2)).erase y) := by
  by_cases hA : p1 ≤ ↑L2.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ p1 → nth L1 j = nth L2 j
  · rcases rc_adj hmem hgr hCfg T L1 L2 p1 p2 hP1 hG1 hP2 hG2 hcons2 hbelow2 hact1 hA.1 hA.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hB : p2 ≤ ↑L1.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ p2 → nth L2 j = nth L1 j
  · rcases rc_adj hmem hgr hCfg T L2 L1 p2 p1 hP2 hG2 hP1 hG1 hcons1 hbelow1 hact2 hB.1 hB.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  exfalso
  obtain ⟨h11, h12, h13⟩ : 1 ≤ p1 ∧ p1 ≤ ↑L1.length ∧ kind (nth L1 p1) = cK := by
    rcases hP1 with h | h
    · exact absurd ⟨by omega, fun j a b => by omega⟩ hA
    · exact h
  obtain ⟨h21, h22, h23⟩ : 1 ≤ p2 ∧ p2 ≤ ↑L2.length ∧ kind (nth L2 p2) = cK := by
    rcases hP2 with h | h
    · exact absurd ⟨by omega, fun j a b => by omega⟩ hB
    · exact h
  obtain ⟨q1, -, hq12, hq13, hq14, hq15, hq16⟩ :=
    rc_cfg_held hmem hgr hCfg T L1 L2 hcons1 hbelow1 hact2 p1 h11 h12 h13
  obtain ⟨q2, -, hq22, hq23, hq24, hq25, hq26⟩ :=
    rc_cfg_held hmem hgr hCfg T L2 L1 hcons2 hbelow2 hact1 p2 h21 h22 h23
  rcases lt_trichotomy (term (nth L1 p1)) (term (nth L2 p2)) with hlt | heq | hgt
  · have e : term (nth L1 q2) = term (nth L2 p2) := by
      rw [← hq25, hq26 q2 hq23 le_rfl]
    by_cases hc : q2 ≤ p1
    · have := rc_term_mono hMono L1 hcons1 q2 p1 hq23 hc h12
      omega
    · exact hA ⟨by omega, fun j a b => (hq26 j a (by omega)).symm⟩
  · by_cases hc : p1 ≤ p2
    · refine hA ⟨by omega, fun j a b => ?_⟩
      rw [(hcons1 p1 j a b h12).2, (hcons2 p2 j a (by omega) h22).2, heq]
    · refine hB ⟨by omega, fun j a b => ?_⟩
      rw [(hcons1 p1 j a (by omega) h12).2, (hcons2 p2 j a b h22).2, heq]
  · have e : term (nth L2 q1) = term (nth L1 p1) := by
      rw [← hq15, hq16 q1 hq13 le_rfl]
    by_cases hc : q1 ≤ p2
    · have := rc_term_mono hMono L2 hcons2 q1 p2 hq13 hc h22
      omega
    · exact hB ⟨by omega, fun j a b => (hq16 j a (by omega)).symm⟩

theorem rc_cfg_close_active {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (L1 L2 : List E) (T : ℤ)
    (hcons1 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L1.length →
      k ≤ ↑(LL (term (nth L1 k))).length ∧ nth L1 j = nth (LL (term (nth L1 k))) j)
    (hcons2 : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L2.length →
      k ≤ ↑(LL (term (nth L2 k))).length ∧ nth L2 j = nth (LL (term (nth L2 k))) j)
    (hb1 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L1.length → 1 ≤ term (nth L1 k) ∧ term (nth L1 k) < T)
    (hb2 : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L2.length → 1 ≤ term (nth L2 k) ∧ term (nth L2 k) < T)
    (hact1 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L1.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L1 j = nth (LL t) j)
    (hact2 : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → t < T →
      k ≤ ↑L2.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth L2 j = nth (LL t) j) :
    (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))) =
        (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))) ∨
    (∃ y, y ∉ (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))) ∧
      (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))) =
        insert y (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length)))) ∨
    (∃ y, y ∈ (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))) ∧
      (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))) =
        (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))).erase y) ∨
    (∃ y, y ∉ (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))) ∧
      (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))) =
        insert y (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length)))) ∨
    (∃ y, y ∈ (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))) ∧
      (if lci L1 ↑L1.length = 0 then allS else ecfg (nth L1 (lci L1 ↑L1.length))) =
        (if lci L2 ↑L2.length = 0 then allS else ecfg (nth L2 (lci L2 ↑L2.length))).erase y) := by
  have hP : ∀ L : List E, lci L ↑L.length = 0 ∨
      (1 ≤ lci L ↑L.length ∧ lci L ↑L.length ≤ ↑L.length ∧ kind (nth L (lci L ↑L.length)) = cK) := by
    intro L
    by_cases h : lci L ↑L.length = 0
    · exact Or.inl h
    · exact Or.inr (hmem L _ h).1
  exact rc_close_core hmem hgr hMono hCfg T L1 L2 _ _ (hP L1)
    (fun k a b c => hgr L1 _ k a b c b) (hP L2) (fun k a b c => hgr L2 _ k a b c b)
    hcons1 hcons2 (fun k a b => (hb1 k a b).2) (fun k a b => (hb2 k a b).2) hact1 hact2
end

-- lemma module UpToDate
section
theorem upToDate_core {E L : Type} (et : E → Int) (nth : L → Int → E) (len : L → Int) (lt : L → Int)
    (LL EL : Int → L) (el : Int → Prop) (Lx Lc : L) (T t k : Int)
    (hk : 1 ≤ k) (ht1 : 1 ≤ t) (hLLk : et (nth (LL t) k) = t)
    (hx : k ≤ len Lx ∧ ∀ j : Int, 1 ≤ j → j ≤ k → nth Lx j = nth (LL t) j)
    (hlt1 : ∀ l : L, 1 ≤ len l → lt l = et (nth l (len l)))
    (hlt0 : ∀ l : L, len l ≤ 0 → lt l = 0)
    (hok : lt Lc > lt Lx ∨ (lt Lc = lt Lx ∧ len Lc ≥ len Lx))
    (hOx : ∀ k j : Int, 1 ≤ j → j ≤ k → k ≤ len Lx →
      k ≤ len (LL (et (nth Lx k))) ∧ nth Lx j = nth (LL (et (nth Lx k))) j)
    (hMono : ∀ t j k : Int, 1 ≤ j → j ≤ k → k ≤ len (LL t) →
      et (nth (LL t) j) ≤ et (nth (LL t) k))
    (hOc : ∀ k j : Int, 1 ≤ j → j ≤ k → k ≤ len Lc →
      k ≤ len (LL (et (nth Lc k))) ∧ nth Lc j = nth (LL (et (nth Lc k))) j)
    (hCLT : ∀ k : Int, 1 ≤ k → k ≤ len Lc → 1 ≤ et (nth Lc k) ∧ et (nth Lc k) < T)
    (hLLE : ∀ t : Int, ¬ el t → len (LL t) = 0)
    (hELLL : ∀ T j : Int, el T → len (EL T) ≤ len (LL T) ∧
      (1 ≤ j → j ≤ len (EL T) → nth (EL T) j = nth (LL T) j))
    (hELT : ∀ T : Int, el T → ∀ k : Int, 1 ≤ k → k ≤ len (EL T) → et (nth (EL T) k) < T)
    (hT : ∀ T' : Int, el T' → t < T' → T' ≤ T →
      k ≤ len (EL T') ∧ ∀ j : Int, 1 ≤ j → j ≤ k → nth (EL T') j = nth (LL t) j) :
    k ≤ len Lc ∧ ∀ j : Int, 1 ≤ j → j ≤ k → nth Lc j = nth (LL t) j := by
  obtain ⟨hxk, hxj⟩ := hx
  have hxt : et (nth Lx k) = t := by rw [hxj k hk (Int.le_refl k)]; exact hLLk
  have hm1 : 1 ≤ len Lx := Int.le_trans hk hxk
  have htx : t ≤ lt Lx := by
    rw [hlt1 Lx hm1]
    have a := hOx (len Lx) k hk hxk (Int.le_refl _)
    have b := hOx (len Lx) (len Lx) hm1 (Int.le_refl _) (Int.le_refl _)
    have c := hMono (et (nth Lx (len Lx))) k (len Lx) hk hxk b.1
    rw [← a.2, ← b.2, hxt] at c
    exact c
  have htau : t ≤ lt Lc := by
    rcases hok with h | ⟨h, _⟩ <;> omega
  have hn1 : 1 ≤ len Lc := by
    by_contra h
    have := hlt0 Lc (by omega)
    omega
  have hτ : lt Lc = et (nth Lc (len Lc)) := hlt1 Lc hn1
  have hlt := hCLT (len Lc) hn1 (Int.le_refl _)
  by_cases hτt : lt Lc = t
  · have hlen : len Lx ≤ len Lc := by
      rcases hok with h | ⟨h, h'⟩
      · omega
      · omega
    refine ⟨by omega, ?_⟩
    intro j h1 h2
    have := (hOc (len Lc) j h1 (by omega) (Int.le_refl _)).2
    rw [← hτ, hτt] at this
    exact this
  · have htlt : t < lt Lc := by omega
    have hτT : lt Lc < T := by omega
    have hel : el (lt Lc) := by
      by_contra h
      have h0 := hLLE _ h
      have h1 := (hOc (len Lc) (len Lc) hn1 (Int.le_refl _) (Int.le_refl _)).1
      rw [← hτ] at h1
      omega
    have hTT := hT (lt Lc) hel htlt (Int.le_of_lt hτT)
    have hcon : len (EL (lt Lc)) < len Lc := by
      by_contra h
      have hle : len Lc ≤ len (EL (lt Lc)) := by omega
      have e := (hELLL (lt Lc) (len Lc) hel).2 hn1 hle
      have o := (hOc (len Lc) (len Lc) hn1 (Int.le_refl _) (Int.le_refl _)).2
      rw [← hτ] at o
      have := hELT (lt Lc) hel (len Lc) hn1 hle
      rw [e, ← o, ← hτ] at this
      omega
    refine ⟨by omega, ?_⟩
    intro j h1 h2
    have a1 := (hOc (len Lc) j h1 (by omega) (Int.le_refl _)).2
    rw [← hτ] at a1
    have a2 := ((hELLL (lt Lc) j hel).2 h1 (by omega))
    have a3 := hTT.2 j h1 h2
    rw [a1, ← a2, a3]
end

-- lemma module MergeFacts
section
theorem mf_nth_sub {α : Type} [Inhabited α] (l : List α) (m n i : Int) (h1 : 1 ≤ i) (h2 : i ≤ n - m + 1) :
    TLA.listNth (TLA.listSubSeq l m n) i = TLA.listNth l (m + i - 1) :=
  TLA.LawfulTSeq.nth_subSeq (σ := List α) l m n i h1 h2

theorem mf_len_sub {α : Type} [Inhabited α] (l : List α) (m n : Int) :
    ((TLA.listSubSeq l m n).length : Int) = ((n - m + 1).toNat : Int) := by
  simp [TLA.listSubSeq]

theorem mf_nth_app_left {α : Type} [Inhabited α] (a b : List α) (i : Int) (h1 : 1 ≤ i)
    (h2 : i ≤ (a.length : Int)) :
    TLA.listNth (a ++ b) i = TLA.listNth a i :=
  TLA.LawfulTSeq.nth_concat_left (σ := List α) a b i h1 h2

theorem mf_nth_app_right {α : Type} [Inhabited α] (a b : List α) (i : Int) (h1 : (a.length : Int) < i)
    (h2 : i ≤ (a.length : Int) + (b.length : Int)) :
    TLA.listNth (a ++ b) i = TLA.listNth b (i - (a.length : Int)) :=
  TLA.LawfulTSeq.nth_concat_right (σ := List α) a b i h1 h2

theorem merge_facts {α : Type} [Inhabited α] (tm : α → Int) (old E LT N : List α) (P0 f : Int)
    (hP0 : 0 ≤ P0)
    (hE : ∀ j : Int, 1 ≤ j → j ≤ (E.length : Int) →
      P0 + j ≤ (LT.length : Int) ∧ TLA.listNth E j = TLA.listNth LT (P0 + j))
    (hPrev : P0 = 0 ∨ (P0 ≤ (old.length : Int) ∧ P0 ≤ (LT.length : Int) ∧
      tm (TLA.listNth old P0) = tm (TLA.listNth LT P0)))
    (hAgree : ∀ k : Int, 1 ≤ k → k ≤ (old.length : Int) → k ≤ (LT.length : Int) →
      tm (TLA.listNth old k) = tm (TLA.listNth LT k) →
      ∀ j : Int, 1 ≤ j → j ≤ k → TLA.listNth old j = TLA.listNth LT j)
    (hf1 : 1 ≤ f) (hf2 : f ≤ (E.length : Int) + 1)
    (hfb : ∀ j : Int, 1 ≤ j → j < f →
      P0 + j ≤ (old.length : Int) ∧ tm (TLA.listNth old (P0 + j)) = tm (TLA.listNth E j))
    (hfm : f ≤ (E.length : Int) →
      (old.length : Int) < P0 + f ∨ tm (TLA.listNth old (P0 + f)) ≠ tm (TLA.listNth E f))
    (hN : N = if E = [] then old else if f = (E.length : Int) + 1 then old else
            TLA.listSubSeq old 1 (P0 + f - 1) ++ TLA.listSubSeq E f (E.length : Int)) :
    P0 + (E.length : Int) ≤ (LT.length : Int) ∧
    P0 + (E.length : Int) ≤ (N.length : Int) ∧
    (∀ j : Int, 1 ≤ j → j ≤ P0 + (E.length : Int) → TLA.listNth N j = TLA.listNth LT j) ∧
    (N = old ∨ (N.length : Int) = P0 + (E.length : Int)) ∧
    (∀ k : Int, k ≤ (old.length : Int) → k ≤ (LT.length : Int) →
      (∀ j : Int, 1 ≤ j → j ≤ k → TLA.listNth old j = TLA.listNth LT j) →
      k ≤ (N.length : Int) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TLA.listNth N j = TLA.listNth LT j) := by
  have hLT : P0 + (E.length : Int) ≤ (LT.length : Int) := by
    by_cases h : (E.length : Int) = 0
    · rcases hPrev with h' | ⟨_, h2, _⟩
      · have : (0 : Int) ≤ LT.length := by omega
        omega
      · omega
    · exact (hE E.length (by omega) le_rfl).1
  refine ⟨hLT, ?_⟩
  have hpre : ∀ j : Int, 1 ≤ j → j ≤ P0 → TLA.listNth old j = TLA.listNth LT j := by
    intro j hj1 hj2
    rcases hPrev with h | ⟨h1, h2, h3⟩
    · omega
    · exact hAgree P0 (by omega) h1 h2 h3 j hj1 hj2
  by_cases hE0 : E = []
  · subst hE0
    rw [if_pos rfl] at hN
    subst hN
    have h0 : (([] : List α).length : Int) = 0 := by simp
    have hlen : P0 ≤ (N.length : Int) := by
      rcases hPrev with h | ⟨h1, _, _⟩ <;> omega
    exact ⟨by omega, fun j hj1 hj2 => hpre j hj1 (by omega), Or.inl rfl,
      fun k hk1 _ hk => ⟨hk1, hk⟩⟩
  · rw [if_neg hE0] at hN
    have hEpos : (1 : Int) ≤ (E.length : Int) := by
      have : E.length ≠ 0 := fun h => hE0 (List.length_eq_zero_iff.mp h)
      omega
    by_cases hfe : f = (E.length : Int) + 1
    · rw [if_pos hfe] at hN
      subst hN
      have hb := hfb E.length (by omega) (by omega)
      have he := hE E.length (by omega) le_rfl
      have hag := hAgree (P0 + E.length) (by omega) hb.1 he.1 (by rw [hb.2, he.2])
      exact ⟨hb.1, hag, Or.inl rfl, fun k hk1 _ hk => ⟨hk1, hk⟩⟩
    · rw [if_neg hfe] at hN
      have hfle : f ≤ (E.length : Int) := by omega
      have hla : ((TLA.listSubSeq old 1 (P0 + f - 1)).length : Int) = P0 + f - 1 := by
        rw [mf_len_sub]; omega
      have hlb : ((TLA.listSubSeq E f E.length).length : Int) = E.length - f + 1 := by
        rw [mf_len_sub]; omega
      have hlN : (N.length : Int) = P0 + E.length := by
        rw [hN, List.length_append]; push_cast; omega
      have hagr : ∀ j : Int, 1 ≤ j → j ≤ P0 + (E.length : Int) →
          TLA.listNth N j = TLA.listNth LT j := by
        intro j hj1 hj2
        rw [hN]
        by_cases hja : j ≤ P0 + f - 1
        · rw [mf_nth_app_left _ _ j hj1 (by omega), mf_nth_sub _ _ _ j hj1 (by omega)]
          have e1 : (1 : Int) + j - 1 = j := by omega
          rw [e1]
          by_cases hf1' : f = 1
          · exact hpre j hj1 (by omega)
          · have hb := hfb (f - 1) (by omega) (by omega)
            have he := hE (f - 1) (by omega) (by omega)
            have e2 : P0 + (f - 1) = P0 + f - 1 := by omega
            rw [e2] at hb he
            exact hAgree (P0 + f - 1) (by omega) hb.1 he.1 (by rw [hb.2, he.2]) j hj1 hja
        · rw [mf_nth_app_right _ _ j (by omega) (by omega), mf_nth_sub _ _ _ _ (by omega) (by omega)]
          have he := hE (j - P0) (by omega) (by omega)
          have e3 : f + (j - ((TLA.listSubSeq old 1 (P0 + f - 1)).length : Int)) - 1 = j - P0 := by
            omega
          rw [e3, he.2]
          congr 1
          omega
      refine ⟨by omega, hagr, Or.inr hlN, ?_⟩
      intro k hk1 hk2 hk
      have hkf : k < P0 + f := by
        by_contra hc
        rcases hfm hfle with h | h
        · omega
        · apply h
          have he := hE f hf1 hfle
          rw [he.2, hk (P0 + f) (by omega) (by omega)]
      exact ⟨by omega, fun j hj1 hj2 => hagr j hj1 (by omega)⟩
end

-- lemma module ReconfigLack
section
theorem rc_lci_mid {E K : Type} {nth : List E → ℤ → E} {kind : E → K} {cK : K}
    {lci : List E → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (s : List E) (x y : ℤ) (h1 : lci s x ≤ y) (h2 : y ≤ x) : lci s x = lci s y := by
  apply le_antisymm
  · by_cases h : lci s x = 0
    · rw [h]; exact rc_lci_nonneg hmem s y
    · obtain ⟨⟨a1, a2, a3⟩, _⟩ := hmem s x h
      exact hgr s y _ a1 a2 a3 h1
  · by_cases h : lci s y = 0
    · rw [h]; exact rc_lci_nonneg hmem s x
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hmem s y h
      exact hgr s x _ a1 a2 a3 (by omega)

theorem rc_child {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (X : List E) (a : ℤ) (ha1 : 1 ≤ a) (ha2 : a ≤ ↑X.length) (hk : kind (nth X a) = cK)
    (hl : a ≤ ↑(LL (term (nth X a))).length)
    (hag : ∀ j : ℤ, 1 ≤ j → j ≤ a → nth X j = nth (LL (term (nth X a))) j) :
    (∃ y, y ∉ (if lci X (a - 1) = 0 then allS else ecfg (nth X (lci X (a - 1)))) ∧
        ecfg (nth X a) = insert y (if lci X (a - 1) = 0 then allS else ecfg (nth X (lci X (a - 1))))) ∨
    (∃ y, y ∈ (if lci X (a - 1) = 0 then allS else ecfg (nth X (lci X (a - 1)))) ∧
        ecfg (nth X a) = (if lci X (a - 1) = 0 then allS else ecfg (nth X (lci X (a - 1)))).erase y) := by
  have hk' : kind (nth (LL (term (nth X a))) a) = cK := by rw [← hag a ha1 le_rfl]; exact hk
  have ht : term (nth (LL (term (nth X a))) a) = term (nth X a) := by rw [← hag a ha1 le_rfl]
  have hpar : lci (LL (term (nth X a))) (a - 1) = lci X (a - 1) :=
    (rc_lci_eq_of_agree hmem hgr X _ a (a - 1) ha2 hl hag (by omega)).symm
  have hadj := (hCfg _ a ha1 hl hk' ht).2.2.2.2.2
  rw [hpar] at hadj
  have e1 : (if lci X (a - 1) = 0 then allS else ecfg (nth (LL (term (nth X a))) (lci X (a - 1)))) =
      (if lci X (a - 1) = 0 then allS else ecfg (nth X (lci X (a - 1)))) := by
    by_cases h0 : lci X (a - 1) = 0
    · simp [h0]
    · obtain ⟨⟨z1, _, _⟩, z4⟩ := hmem X (a - 1) h0
      rw [if_neg h0, if_neg h0, hag _ z1 (by omega)]
  have e2 : ecfg (nth (LL (term (nth X a))) a) = ecfg (nth X a) := by rw [← hag a ha1 le_rfl]
  rw [e1, e2] at hadj
  exact hadj

theorem rc_orig_cfg {E K α : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    (hOrig : ∀ t k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      k ≤ ↑(LL (term (nth (LL t) k))).length ∧ nth (LL t) j = nth (LL (term (nth (LL t) k))) j)
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (t d : ℤ) (hd1 : 1 ≤ d) (hd2 : d ≤ ↑(LL t).length) (hdk : kind (nth (LL t) d) = cK) :
    ((cC (term (nth (LL t) d)) (fix (term (nth (LL t) d)) d)).card : ℤ) <
      ((cQ (term (nth (LL t) d)) (fix (term (nth (LL t) d)) d) ∩
        cC (term (nth (LL t) d)) (fix (term (nth (LL t) d)) d)).card : ℤ) * 2 ∧
    fix (term (nth (LL t) d)) d < d := by
  obtain ⟨hdl, he⟩ := hOrig t d d hd1 le_rfl hd2
  have hk : kind (nth (LL (term (nth (LL t) d))) d) = cK := by rw [← he]; exact hdk
  have ht : term (nth (LL (term (nth (LL t) d))) d) = term (nth (LL t) d) := by rw [← he]
  obtain ⟨-, hB, -, -, hE, -⟩ := hCfg _ d hd1 hdl hk ht
  exact ⟨hE, hB⟩

theorem rc_close_lack_core {E K α S : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    {cand : S → ℤ → List E} {leader : ℤ → S} {el : ℤ → Bool}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (hOrig : ∀ t k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      k ≤ ↑(LL (term (nth (LL t) k))).length ∧ nth (LL t) j = nth (LL (term (nth (LL t) k))) j)
    (hLCq : ∀ t k T : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → el T = true → t < T →
      k ≤ ↑(cand (leader T) T).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T) T) j = nth (LL t) j)
    (hELin : ∀ T j : ℤ, el T = true → (cand (leader T) T).length ≤ (LL T).length ∧
      (1 ≤ j → j ≤ ↑(cand (leader T) T).length → nth (cand (leader T) T) j = nth (LL T) j))
    (hCLlt : ∀ (s : S) (T k : ℤ), 1 ≤ k → k ≤ ↑(cand s T).length →
      1 ≤ term (nth (cand s T) k) ∧ term (nth (cand s T) k) < T)
    (hLLEmpty : ∀ t : ℤ, el t = false → LL t = [])
    (L : List E) (T t k : ℤ) (R : ℤ → Prop) (C : Finset α)
    (hk1 : 1 ≤ k) (hkP : k ≤ ↑(LL t).length) (hel : el t = true)
    (hcons : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L.length →
      k ≤ ↑(LL (term (nth L k))).length ∧ nth L j = nth (LL (term (nth L k))) j)
    (hb : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L.length → 1 ≤ term (nth L k) ∧ term (nth L k) < T)
    (hlack : k ≤ ↑L.length → ∃ x : ℤ, 1 ≤ x ∧ x ≤ k ∧ ¬ nth L x = nth (LL t) x)
    (helect : ∀ T2 : ℤ, el T2 = true → t < T2 → T2 < T →
      k ≤ ↑(cand (leader T2) T2).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T2) T2) j = nth (LL t) j)
    (hRfix : ∀ d : ℤ, 1 ≤ d → d ≤ ↑(LL t).length → kind (nth (LL t) d) = cK → R d →
      fix (term (nth (LL t) d)) d ≤ ↑L.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ fix (term (nth (LL t) d)) d →
        nth L j = nth (LL (term (nth (LL t) d))) j)
    (hRlow : ∀ p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → p < k → R p)
    (hTlast : ∀ p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → R p →
      (∀ p2 : ℤ, p < p2 → p2 ≤ ↑(LL t).length → kind (nth (LL t) p2) = cK → ¬ R p2) → C = ecfg (nth (LL t) p))
    (hTnone : (∀ p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → ¬ R p) → C = allS) :
    (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = C ∨
    (∃ y, y ∉ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      C = insert y (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length)))) ∨
    (∃ y, y ∈ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      C = (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))).erase y) ∨
    (∃ y, y ∉ C ∧ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = insert y C) ∨
    (∃ y, y ∈ C ∧ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = C.erase y) := by
  classical
  have hex : ∃ n : ℕ, (n : ℤ) + 1 ≤ k ∧
      (↑L.length < (n : ℤ) + 1 ∨ ¬ nth L ((n : ℤ) + 1) = nth (LL t) ((n : ℤ) + 1)) := by
    by_cases hkl : k ≤ ↑L.length
    · obtain ⟨x, hx1, hx2, hx3⟩ := hlack hkl
      refine ⟨(x - 1).toNat, ?_⟩
      have e0 : ((x - 1).toNat : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
      have e : ((x - 1).toNat : ℤ) + 1 = x := by omega
      rw [e]
      exact ⟨hx2, Or.inr hx3⟩
    · exact ⟨L.length, by omega, Or.inl (by omega)⟩
  obtain ⟨hbk, hbad⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < Nat.find hex → ¬ ((m : ℤ) + 1 ≤ k ∧
      (↑L.length < (m : ℤ) + 1 ∨ ¬ nth L ((m : ℤ) + 1) = nth (LL t) ((m : ℤ) + 1))) :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨b, hbdef⟩ : ∃ b : ℤ, b = (Nat.find hex : ℤ) := ⟨_, rfl⟩
  rw [← hbdef] at hbk hbad
  have hb0 : 0 ≤ b := by omega
  have hagb : ∀ j : ℤ, 1 ≤ j → j ≤ b → j ≤ ↑L.length ∧ nth L j = nth (LL t) j := by
    intro j hj1 hj2
    have e0 : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
    have hm := hmin (j - 1).toNat (by omega)
    have e : ((j - 1).toNat : ℤ) + 1 = j := by omega
    rw [e] at hm
    refine ⟨?_, ?_⟩
    · by_contra hc; exact hm ⟨by omega, Or.inl (by omega)⟩
    · by_contra hc; exact hm ⟨by omega, Or.inr hc⟩
  have hbL : b ≤ ↑L.length := by
    by_cases h : b = 0
    · omega
    · exact (hagb b (by omega) le_rfl).1
  have hbP : b < ↑(LL t).length := by omega
  have hcontra : ∀ j : ℤ, b < j → j ≤ ↑L.length →
      (∀ i : ℤ, 1 ≤ i → i ≤ j → nth L i = nth (LL t) i) → False := by
    intro j h1 h2 h3
    rcases hbad with h | h
    · omega
    · exact h (h3 _ (by omega) (by omega))
  -- every entry of L has term ≤ t
  have hF1 : ∀ u : ℤ, 1 ≤ u → u ≤ ↑L.length → term (nth L u) ≤ t := by
    intro u hu1 hu2
    by_contra hlt
    push_neg at hlt
    obtain ⟨hul, -⟩ := hcons u u hu1 le_rfl hu2
    have hag : ∀ j : ℤ, 1 ≤ j → j ≤ u → nth L j = nth (LL (term (nth L u))) j :=
      fun j a c => (hcons u j a c hu2).2
    have hel1 : el (term (nth L u)) = true := by
      cases h : el (term (nth L u))
      · have := hLLEmpty _ h
        rw [this] at hul
        simp at hul
        omega
      · rfl
    obtain ⟨hek, heag⟩ := helect _ hel1 hlt (hb u hu1 hu2).2
    by_cases hue : u ≤ ↑(cand (leader (term (nth L u))) (term (nth L u))).length
    · have h1 := (hCLlt _ _ u hu1 hue).2
      rw [(hELin _ u hel1).2 hu1 hue, ← hag u hu1 le_rfl] at h1
      exact lt_irrefl _ h1
    · obtain ⟨x, hx1, hx2, hx3⟩ := hlack (by omega)
      apply hx3
      rw [hag x hx1 (by omega), ← (hELin _ x hel1).2 hx1 (by omega), heag x hx1 hx2]
  have hF1' : ∀ u : ℤ, b < u → u ≤ ↑L.length → term (nth L u) < t := by
    intro u hu1 hu2
    rcases lt_or_eq_of_le (hF1 u (by omega) hu2) with h | h
    · exact h
    · exfalso
      apply hcontra u hu1 hu2
      intro i hi1 hi2
      have := (hcons u i hi1 hi2 hu2).2
      rw [h] at this
      exact this
  have hzP : lci (LL t) b = lci L b :=
    (rc_lci_eq_of_agree hmem hgr L (LL t) b b hbL (by omega) (fun j a c => (hagb j a c).2) le_rfl).symm
  -- config entries of L beyond b
  have hFL : ∀ a : ℤ, b < a → a ≤ ↑L.length → kind (nth L a) = cK →
      lci L (a - 1) ≤ b ∧ 1 ≤ fix (term (nth L a)) a ∧ fix (term (nth L a)) a ≤ b ∧
      term (nth L (fix (term (nth L a)) a)) = term (nth L a) := by
    intro a ha1 ha2 hak
    obtain ⟨hal, -⟩ := hcons a a (by omega) le_rfl ha2
    have hag : ∀ j : ℤ, 1 ≤ j → j ≤ a → nth L j = nth (LL (term (nth L a))) j :=
      fun j h1 h2 => (hcons a j h1 h2 ha2).2
    have hk : kind (nth (LL (term (nth L a))) a) = cK := by
      rw [← hag a (by omega) le_rfl]; exact hak
    have ht : term (nth (LL (term (nth L a))) a) = term (nth L a) := by
      rw [← hag a (by omega) le_rfl]
    obtain ⟨hA, hB, hC, hD, hE, -⟩ := hCfg _ a (by omega) hal hk ht
    have hlci : lci L (a - 1) = lci (LL (term (nth L a))) (a - 1) :=
      rc_lci_eq_of_agree hmem hgr L _ a (a - 1) ha2 hal hag (by omega)
    have hlt := hF1' a ha1 ha2
    obtain ⟨hq1, hq2⟩ := hLCq _ _ t hE hel hlt
    have hqb : fix (term (nth L a)) a ≤ b := by
      by_contra hc
      apply hcontra (fix (term (nth L a)) a) (by omega) (by omega)
      intro i hi1 hi2
      rw [hag i hi1 (by omega), ← hq2 i hi1 hi2, (hELin t i hel).2 hi1 (by omega)]
    refine ⟨by omega, hC, hqb, ?_⟩
    rw [hag _ hC (by omega)]; exact hD
  -- relevant config entries of P beyond b
  have hFP : ∀ d : ℤ, b < d → d ≤ ↑(LL t).length → kind (nth (LL t) d) = cK → R d →
      lci (LL t) (d - 1) ≤ b ∧ 1 ≤ fix (term (nth (LL t) d)) d ∧ fix (term (nth (LL t) d)) d ≤ b ∧
      term (nth (LL t) (fix (term (nth (LL t) d)) d)) = term (nth (LL t) d) := by
    intro d hd1 hd2 hdk hR
    obtain ⟨hdl, -⟩ := hOrig t d d (by omega) le_rfl hd2
    have hag : ∀ j : ℤ, 1 ≤ j → j ≤ d → nth (LL t) j = nth (LL (term (nth (LL t) d))) j :=
      fun j h1 h2 => (hOrig t d j h1 h2 hd2).2
    have hk : kind (nth (LL (term (nth (LL t) d))) d) = cK := by
      rw [← hag d (by omega) le_rfl]; exact hdk
    have ht : term (nth (LL (term (nth (LL t) d))) d) = term (nth (LL t) d) := by
      rw [← hag d (by omega) le_rfl]
    obtain ⟨hA, hB, hC, hD, hE, -⟩ := hCfg _ d (by omega) hdl hk ht
    have hlci : lci (LL t) (d - 1) = lci (LL (term (nth (LL t) d))) (d - 1) :=
      rc_lci_eq_of_agree hmem hgr (LL t) _ d (d - 1) hd2 hdl hag (by omega)
    obtain ⟨hq1, hq2⟩ := hRfix d (by omega) hd2 hdk hR
    have hqb : fix (term (nth (LL t) d)) d ≤ b := by
      by_contra hc
      apply hcontra (fix (term (nth (LL t) d)) d) (by omega) hq1
      intro i hi1 hi2
      rw [hq2 i hi1 hi2, hag i hi1 (by omega)]
    refine ⟨by omega, hC, hqb, ?_⟩
    rw [hag _ hC (by omega)]; exact hD
  have hparL : ∀ a : ℤ, b < a → a ≤ ↑L.length → kind (nth L a) = cK → lci L (a - 1) = lci L b :=
    fun a h1 h2 h3 => rc_lci_mid hmem hgr L (a - 1) b (hFL a h1 h2 h3).1 (by omega)
  have hparP : ∀ d : ℤ, b < d → d ≤ ↑(LL t).length → kind (nth (LL t) d) = cK → R d →
      lci (LL t) (d - 1) = lci L b := by
    intro d h1 h2 h3 h4
    rw [← hzP]
    exact rc_lci_mid hmem hgr (LL t) (d - 1) b (hFP d h1 h2 h3 h4).1 (by omega)
  -- the target side
  have hPd : ∀ d : ℤ, b < d → d ≤ ↑(LL t).length → kind (nth (LL t) d) = cK → R d →
      C = ecfg (nth (LL t) d) ∧
      ((∃ y, y ∉ (if lci L b = 0 then allS else ecfg (nth L (lci L b))) ∧
          ecfg (nth (LL t) d) = insert y (if lci L b = 0 then allS else ecfg (nth L (lci L b)))) ∨
        (∃ y, y ∈ (if lci L b = 0 then allS else ecfg (nth L (lci L b))) ∧
          ecfg (nth (LL t) d) = (if lci L b = 0 then allS else ecfg (nth L (lci L b))).erase y)) := by
    intro d hd1 hd2 hd3 hd4
    constructor
    · apply hTlast d (by omega) hd2 hd3 hd4
      intro p2 hp1 hp2 hp3 hp4
      have h1 := (hFP p2 (by omega) hp2 hp3 hp4).1
      have h2 := hgr (LL t) (p2 - 1) d (by omega) hd2 hd3 (by omega)
      omega
    · obtain ⟨hdl, -⟩ := hOrig t d d (by omega) le_rfl hd2
      have := rc_child hmem hgr hCfg (LL t) d (by omega) hd2 hd3 hdl
        (fun j h1 h2 => (hOrig t d j h1 h2 hd2).2)
      rw [hparP d hd1 hd2 hd3 hd4] at this
      have e : (if lci L b = 0 then allS else ecfg (nth (LL t) (lci L b))) =
          (if lci L b = 0 then allS else ecfg (nth L (lci L b))) := by
        by_cases h0 : lci L b = 0
        · simp [h0]
        · obtain ⟨⟨z1, _, _⟩, z4⟩ := hmem L b h0
          rw [if_neg h0, if_neg h0, (hagb _ z1 z4).2]
      rw [e] at this
      exact this
  have hP0 : (∀ d : ℤ, b < d → d ≤ ↑(LL t).length → kind (nth (LL t) d) = cK → ¬ R d) →
      C = (if lci L b = 0 then allS else ecfg (nth L (lci L b))) := by
    intro hno
    by_cases h0 : lci L b = 0
    · rw [if_pos h0]
      apply hTnone
      intro p hp1 hp2 hp3
      apply hno p _ hp2 hp3
      by_contra hc
      have := hgr (LL t) b p hp1 hp2 hp3 (by omega)
      rw [hzP] at this
      omega
    · rw [if_neg h0]
      obtain ⟨⟨z1, z2, z3⟩, z4⟩ := hmem L b h0
      have hzeq := (hagb _ z1 z4).2
      rw [hzeq] at z3 ⊢
      apply hTlast _ z1 (by omega) z3 (hRlow _ z1 (by omega) z3 (by omega))
      intro p2 hp1 hp2 hp3 hp4
      by_cases hc : p2 ≤ b
      · have := hgr (LL t) b p2 (by omega) hp2 hp3 hc
        rw [hzP] at this
        omega
      · exact hno p2 (by omega) hp2 hp3 hp4
  by_cases hPc : ∃ d : ℤ, b < d ∧ d ≤ ↑(LL t).length ∧ kind (nth (LL t) d) = cK ∧ R d
  · obtain ⟨d, hd1, hd2, hd3, hd4⟩ := hPc
    obtain ⟨eC, hchP⟩ := hPd d hd1 hd2 hd3 hd4
    by_cases hLc : lci L ↑L.length ≤ b
    · rw [rc_lci_mid hmem hgr L _ b hLc hbL, eC]
      rcases hchP with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exfalso
      have h0 : lci L ↑L.length ≠ 0 := by omega
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := hmem L _ h0
      generalize ha : lci L ↑L.length = a at a1 a2 a3 hLc
      obtain ⟨hla, hqa1, hqa2, hqa3⟩ := hFL a (by omega) a2 a3
      obtain ⟨hld, hqd1, hqd2, hqd3⟩ := hFP d hd1 hd2 hd3 hd4
      rcases lt_trichotomy (term (nth L a)) (term (nth (LL t) d)) with hlt | heq | hgt
      · have e : term (nth L (fix (term (nth (LL t) d)) d)) = term (nth (LL t) d) := by
          rw [(hagb _ hqd1 hqd2).2]; exact hqd3
        have := rc_term_mono hMono L hcons _ a hqd1 (by omega) a2
        omega
      · have hagL : ∀ j : ℤ, 1 ≤ j → j ≤ a → nth L j = nth (LL (term (nth (LL t) d))) j := by
          intro j h1 h2; rw [← heq]; exact (hcons a j h1 h2 a2).2
        have hagP : ∀ j : ℤ, 1 ≤ j → j ≤ d → nth (LL t) j = nth (LL (term (nth (LL t) d))) j :=
          fun j h1 h2 => (hOrig t d j h1 h2 hd2).2
        rcases lt_trichotomy a d with had | had | had
        · have hkP : kind (nth (LL t) a) = cK := by
            rw [hagP a a1 (by omega), ← hagL a a1 le_rfl]; exact a3
          have := hgr (LL t) (d - 1) a a1 (by omega) hkP (by omega)
          omega
        · exact hcontra a (by omega) a2 (fun i h1 h2 => by rw [hagL i h1 h2, hagP i h1 (by omega)])
        · have hkL : kind (nth L d) = cK := by
            rw [hagL d (by omega) (by omega), ← hagP d (by omega) le_rfl]; exact hd3
          have := hgr L (a - 1) d (by omega) (by omega) hkL (by omega)
          omega
      · have e : term (nth (LL t) (fix (term (nth L a)) a)) = term (nth L a) := by
          rw [← (hagb _ hqa1 hqa2).2]; exact hqa3
        have := hMono t _ d hqa1 (by omega) hd2
        omega
  · have eC := hP0 (fun d h1 h2 h3 h4 => hPc ⟨d, h1, h2, h3, h4⟩)
    by_cases hLc : lci L ↑L.length ≤ b
    · left
      rw [rc_lci_mid hmem hgr L _ b hLc hbL, eC]
    · right; right; right
      have h0 : lci L ↑L.length ≠ 0 := by omega
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := hmem L _ h0
      obtain ⟨hal, -⟩ := hcons _ _ a1 le_rfl a2
      have := rc_child hmem hgr hCfg L _ a1 a2 a3 hal (fun j h1 h2 => (hcons _ j h1 h2 a2).2)
      rw [hparL _ (by omega) a2 a3] at this
      rw [if_neg h0, eC]
      exact this

theorem rc_cfg_close_lack {E K α S : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    {cand : S → ℤ → List E} {leader : ℤ → S} {el : ℤ → Bool}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (hOrig : ∀ t k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      k ≤ ↑(LL (term (nth (LL t) k))).length ∧ nth (LL t) j = nth (LL (term (nth (LL t) k))) j)
    (hLLle : ∀ t k : ℤ, 1 ≤ k → k ≤ ↑(LL t).length → 1 ≤ term (nth (LL t) k) ∧ term (nth (LL t) k) ≤ t)
    (hQCProps : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 →
      el t = true ∧ 1 ≤ k ∧ k ≤ ↑(LL t).length ∧ term (nth (LL t) k) = t)
    (hQCLast : ∀ t k p : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → 1 ≤ p →
      p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) < t ∨ fix t p < k →
      (∀ p2 : ℤ, p < p2 → p2 ≤ ↑(LL t).length → kind (nth (LL t) p2) = cK →
        term (nth (LL t) p2) = t ∧ k ≤ fix t p2) →
      cC t k = ecfg (nth (LL t) p))
    (hQCNone : ∀ t k : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 →
      (∀ p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK →
        term (nth (LL t) p) = t ∧ k ≤ fix t p) → cC t k = allS)
    (hLCq : ∀ t k T : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → el T = true → t < T →
      k ≤ ↑(cand (leader T) T).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T) T) j = nth (LL t) j)
    (hELin : ∀ T j : ℤ, el T = true → (cand (leader T) T).length ≤ (LL T).length ∧
      (1 ≤ j → j ≤ ↑(cand (leader T) T).length → nth (cand (leader T) T) j = nth (LL T) j))
    (hCLlt : ∀ (s : S) (T k : ℤ), 1 ≤ k → k ≤ ↑(cand s T).length →
      1 ≤ term (nth (cand s T) k) ∧ term (nth (cand s T) k) < T)
    (hLLEmpty : ∀ t : ℤ, el t = false → LL t = [])
    (L : List E) (T t k : ℤ)
    (hcons : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L.length →
      k ≤ ↑(LL (term (nth L k))).length ∧ nth L j = nth (LL (term (nth L k))) j)
    (hb : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L.length → 1 ≤ term (nth L k) ∧ term (nth L k) < T)
    (hqc : ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2) (htT : t < T)
    (hlack : k ≤ ↑L.length → ∃ x : ℤ, 1 ≤ x ∧ x ≤ k ∧ ¬ nth L x = nth (LL t) x)
    (hmin : ∀ t2 k2 : ℤ, ((cC t2 k2).card : ℤ) < ((cQ t2 k2 ∩ cC t2 k2).card : ℤ) * 2 →
      t2 < t ∨ t2 = t ∧ k2 < k →
      k2 ≤ ↑L.length ∧ ∀ j2 : ℤ, 1 ≤ j2 → j2 ≤ k2 → nth L j2 = nth (LL t2) j2)
    (helect : ∀ T2 : ℤ, el T2 = true → t < T2 → T2 < T →
      k ≤ ↑(cand (leader T2) T2).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T2) T2) j = nth (LL t) j) :
    (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = cC t k ∨
    (∃ y, y ∉ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      cC t k = insert y (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length)))) ∨
    (∃ y, y ∈ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      cC t k = (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))).erase y) ∨
    (∃ y, y ∉ cC t k ∧ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = insert y (cC t k)) ∨
    (∃ y, y ∈ cC t k ∧ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) = (cC t k).erase y) := by
  obtain ⟨hel, hk1, hkP, -⟩ := hQCProps t k hqc
  exact rc_close_lack_core hmem hgr hMono hCfg hOrig hLCq hELin hCLlt hLLEmpty L T t k
    (fun p => term (nth (LL t) p) < t ∨ fix t p < k) (cC t k) hk1 hkP hel hcons hb hlack helect
    (by
      intro d hd1 hd2 hd3 hR
      obtain ⟨hE, -⟩ := rc_orig_cfg hOrig hCfg t d hd1 hd2 hd3
      have hle := (hLLle t d hd1 hd2).2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hmin _ _ hE (Or.inl hlt)
      · have hR' : fix t d < k := by
          rcases hR with h | h
          · omega
          · exact h
        rw [heq] at hE ⊢
        exact hmin _ _ hE (Or.inr ⟨rfl, hR'⟩))
    (by
      intro p hp1 hp2 hp3 hpk
      have hle := (hLLle t p hp1 hp2).2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · right
        have := (rc_orig_cfg hOrig hCfg t p hp1 hp2 hp3).2
        rw [heq] at this
        omega)
    (by
      intro p hp1 hp2 hp3 hR hno
      apply hQCLast t k p hqc hp1 hp2 hp3 hR
      intro p2 h1 h2 h3
      have hn := hno p2 h1 h2 h3
      have hle := (hLLle t p2 (by omega) h2).2
      constructor
      · by_contra hc; exact hn (Or.inl (by omega))
      · by_contra hc; exact hn (Or.inr (by omega)))
    (by
      intro hno
      apply hQCNone t k hqc
      intro p h1 h2 h3
      have hn := hno p h1 h2 h3
      have hle := (hLLle t p h1 h2).2
      constructor
      · by_contra hc; exact hn (Or.inl (by omega))
      · by_contra hc; exact hn (Or.inr (by omega)))

theorem rc_cfg_close_leader {E K α S : Type} [DecidableEq α] {nth : List E → ℤ → E} {term : E → ℤ}
    {kind : E → K} {cK : K} {ecfg : E → Finset α} {allS : Finset α} {lci : List E → ℤ → ℤ}
    {LL : ℤ → List E} {cQ cC : ℤ → ℤ → Finset α} {fix : ℤ → ℤ → ℤ}
    {cand : S → ℤ → List E} {leader : ℤ → S} {el : ℤ → Bool}
    (hmem : ∀ (s : List E) (bound : ℤ), ¬ lci s bound = 0 →
      (1 ≤ lci s bound ∧ lci s bound ≤ ↑s.length ∧ kind (nth s (lci s bound)) = cK) ∧ lci s bound ≤ bound)
    (hgr : ∀ (s : List E) (bound k : ℤ), 1 ≤ k → k ≤ ↑s.length → kind (nth s k) = cK → k ≤ bound →
      k ≤ lci s bound)
    (hMono : ∀ t j k : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      term (nth (LL t) j) ≤ term (nth (LL t) k))
    (hCfg : ∀ t p : ℤ, 1 ≤ p → p ≤ ↑(LL t).length → kind (nth (LL t) p) = cK → term (nth (LL t) p) = t →
      lci (LL t) (p - 1) ≤ fix t p ∧ fix t p < p ∧ 1 ≤ fix t p ∧ term (nth (LL t) (fix t p)) = t ∧
      ((cC t (fix t p)).card : ℤ) < ((cQ t (fix t p) ∩ cC t (fix t p)).card : ℤ) * 2 ∧
      ((∃ y, y ∉ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = insert y (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1))))) ∨
        (∃ y, y ∈ (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))) ∧
          ecfg (nth (LL t) p) = (if lci (LL t) (p - 1) = 0 then allS else ecfg (nth (LL t) (lci (LL t) (p - 1)))).erase y)))
    (hOrig : ∀ t k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑(LL t).length →
      k ≤ ↑(LL (term (nth (LL t) k))).length ∧ nth (LL t) j = nth (LL (term (nth (LL t) k))) j)
    (hLLle : ∀ t k : ℤ, 1 ≤ k → k ≤ ↑(LL t).length → 1 ≤ term (nth (LL t) k) ∧ term (nth (LL t) k) ≤ t)
    (hLCq : ∀ t k T : ℤ, ((cC t k).card : ℤ) < ((cQ t k ∩ cC t k).card : ℤ) * 2 → el T = true → t < T →
      k ≤ ↑(cand (leader T) T).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T) T) j = nth (LL t) j)
    (hELin : ∀ T j : ℤ, el T = true → (cand (leader T) T).length ≤ (LL T).length ∧
      (1 ≤ j → j ≤ ↑(cand (leader T) T).length → nth (cand (leader T) T) j = nth (LL T) j))
    (hCLlt : ∀ (s : S) (T k : ℤ), 1 ≤ k → k ≤ ↑(cand s T).length →
      1 ≤ term (nth (cand s T) k) ∧ term (nth (cand s T) k) < T)
    (hLLEmpty : ∀ t : ℤ, el t = false → LL t = [])
    (L : List E) (T t k : ℤ)
    (hcons : ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑L.length →
      k ≤ ↑(LL (term (nth L k))).length ∧ nth L j = nth (LL (term (nth L k))) j)
    (hb : ∀ k : ℤ, 1 ≤ k → k ≤ ↑L.length → 1 ≤ term (nth L k) ∧ term (nth L k) < T)
    (htT : t < T) (hk1 : 1 ≤ k) (hkP : k ≤ ↑(LL t).length)
    (hlack : k ≤ ↑L.length → ∃ x : ℤ, 1 ≤ x ∧ x ≤ k ∧ ¬ nth L x = nth (LL t) x)
    (hact : ∀ t2 k2 : ℤ, ((cC t2 k2).card : ℤ) < ((cQ t2 k2 ∩ cC t2 k2).card : ℤ) * 2 → t2 < T →
      k2 ≤ ↑L.length ∧ ∀ j2 : ℤ, 1 ≤ j2 → j2 ≤ k2 → nth L j2 = nth (LL t2) j2)
    (helect : ∀ T2 : ℤ, el T2 = true → t < T2 → T2 < T →
      k ≤ ↑(cand (leader T2) T2).length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → nth (cand (leader T2) T2) j = nth (LL t) j) :
    (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) =
      (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))) ∨
    (∃ y, y ∉ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))) =
        insert y (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length)))) ∨
    (∃ y, y ∈ (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) ∧
      (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))) =
        (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))).erase y) ∨
    (∃ y, y ∉ (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))) ∧
      (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) =
        insert y (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length)))) ∨
    (∃ y, y ∈ (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))) ∧
      (if lci L ↑L.length = 0 then allS else ecfg (nth L (lci L ↑L.length))) =
        (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length))).erase y) := by
  have hel : el t = true := by
    cases h : el t
    · have := hLLEmpty t h
      rw [this] at hkP
      simp at hkP
      omega
    · rfl
  exact rc_close_lack_core hmem hgr hMono hCfg hOrig hLCq hELin hCLlt hLLEmpty L T t k
    (fun _ => True)
    (if lci (LL t) ↑(LL t).length = 0 then allS else ecfg (nth (LL t) (lci (LL t) ↑(LL t).length)))
    hk1 hkP hel hcons hb hlack helect
    (by
      intro d hd1 hd2 hd3 _
      obtain ⟨hE, -⟩ := rc_orig_cfg hOrig hCfg t d hd1 hd2 hd3
      have hle := (hLLle t d hd1 hd2).2
      exact hact _ _ hE (by omega))
    (fun _ _ _ _ _ => trivial)
    (by
      intro p hp1 hp2 hp3 _ hno
      have e : lci (LL t) ↑(LL t).length = p := by
        apply le_antisymm
        · by_contra hc
          have h0 : lci (LL t) ↑(LL t).length ≠ 0 := by omega
          obtain ⟨⟨a1, a2, a3⟩, -⟩ := hmem _ _ h0
          exact hno _ (by omega) a2 a3 trivial
        · exact hgr _ _ p hp1 hp2 hp3 hp2
      have hp0 : p ≠ 0 := by omega
      rw [e, if_neg hp0])
    (by
      intro hno
      have e : lci (LL t) ↑(LL t).length = 0 := by
        by_contra h0
        obtain ⟨⟨a1, a2, a3⟩, -⟩ := hmem _ _ h0
        exact hno _ a1 a2 a3 trivial
      rw [e]
      simp)
end

-- lemma module TwoCands
section
theorem twoCands_false {S : Type} (grant : S → S → Prop) (s1 s2 x : S) (hne : s1 ≠ s2)
    (h1 : x = s1 ∨ grant x s1) (h2 : x = s2 ∨ grant x s2)
    (huniq : ∀ y c1 c2, grant y c1 → grant y c2 → c1 = c2)
    (hself1 : ∀ c, grant s1 c → s1 = c) (hself2 : ∀ c, grant s2 c → s2 = c) : False := by
  rcases h1 with e1 | g1
  · rcases h2 with e2 | g2
    · exact hne (e1.symm.trans e2)
    · rw [e1] at g2
      exact hne (hself1 s2 g2)
  · rcases h2 with e2 | g2
    · rw [e2] at g1
      exact hne (hself2 s1 g1).symm
    · exact hne (huniq x s1 s2 g1 g2)
end

-- lemma module SeqPrefix
section
theorem sp_ext {α : Type} [Inhabited α] (a b : List α) (hlen : (a.length : ℤ) = (b.length : ℤ))
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ (a.length : ℤ) → TLA.listNth a i = TLA.listNth b i) : a = b :=
  TLA.LawfulTSeq.ext (σ := List α) a b hlen h

theorem sp_sub_agree {α : Type} [Inhabited α] (a b : List α) (k : ℤ)
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ k → TLA.listNth a i = TLA.listNth b i) :
    TLA.listSubSeq a 1 k = TLA.listSubSeq b 1 k := by
  unfold TLA.listSubSeq
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have e0 : ((k - 1 + 1).toNat : ℤ) = k := by
    have : (0 : ℤ) ≤ k - 1 + 1 := by omega
    rw [Int.toNat_of_nonneg this]; omega
  exact h _ (by omega) (by omega)

theorem sp_prefix {α : Type} [Inhabited α] (a b : List α) (hlen : a.length ≤ b.length)
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ (a.length : ℤ) → TLA.listNth a i = TLA.listNth b i) :
    a.length ≤ b.length ∧ a = TLA.listSubSeq b 1 (a.length : ℤ) := by
  refine ⟨hlen, sp_ext _ _ ?_ ?_⟩
  · rw [mf_len_sub]; omega
  · intro i h1 h2
    rw [mf_nth_sub _ _ _ i h1 (by omega), show (1 : ℤ) + i - 1 = i by omega]
    exact h i h1 h2

theorem sp_prefix_cmp {α : Type} [Inhabited α] (a c L : List α)
    (hal : ∀ i : ℤ, 1 ≤ i → i ≤ (a.length : ℤ) → TLA.listNth a i = TLA.listNth L i)
    (hcl : ∀ i : ℤ, 1 ≤ i → i ≤ (c.length : ℤ) → TLA.listNth c i = TLA.listNth L i) :
    (a.length ≤ c.length ∧ a = TLA.listSubSeq c 1 (a.length : ℤ)) ∨
    (c.length ≤ a.length ∧ c = TLA.listSubSeq a 1 (c.length : ℤ)) := by
  rcases le_total a.length c.length with h | h
  · left
    exact sp_prefix a c h (fun i h1 h2 => by rw [hal i h1 h2, hcl i h1 (by omega)])
  · right
    exact sp_prefix c a h (fun i h1 h2 => by rw [hcl i h1 h2, hal i h1 (by omega)])

theorem sp_lack_iff {α : Type} [Inhabited α] (L M : List α) (k : ℤ) :
    ¬ (k ≤ (L.length : ℤ) ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → TLA.listNth L j = TLA.listNth M j) ↔
    (k ≤ (L.length : ℤ) → ∃ x : ℤ, 1 ≤ x ∧ x ≤ k ∧ ¬ TLA.listNth L x = TLA.listNth M x) := by
  constructor
  · intro h hk
    by_contra hc
    apply h
    refine ⟨hk, fun j h1 h2 => ?_⟩
    by_contra hne
    exact hc ⟨j, h1, h2, hne⟩
  · rintro h ⟨hk, hall⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := h hk
    exact hx3 (hall x hx1 hx2)

theorem sp_min_above (Q : ℤ → Prop) (t T : ℤ) (hT : t < T) (hQ : Q T) :
    ∃ T1 : ℤ, t < T1 ∧ Q T1 ∧ ∀ T2 : ℤ, t < T2 → T2 < T1 → ¬ Q T2 := by
  classical
  have e0 : ((T - t - 1).toNat : ℤ) = T - t - 1 := Int.toNat_of_nonneg (by omega)
  have hex : ∃ n : ℕ, Q (t + 1 + (n : ℤ)) := ⟨(T - t - 1).toNat, by
    have e : t + 1 + ((T - t - 1).toNat : ℤ) = T := by omega
    rw [e]; exact hQ⟩
  refine ⟨t + 1 + (Nat.find hex : ℤ), by omega, Nat.find_spec hex, fun T2 h1 h2 hq => ?_⟩
  have e1 : ((T2 - t - 1).toNat : ℤ) = T2 - t - 1 := Int.toNat_of_nonneg (by omega)
  have e : t + 1 + ((T2 - t - 1).toNat : ℤ) = T2 := by omega
  have hlt : (T2 - t - 1).toNat < Nat.find hex := by omega
  exact Nat.find_min hex hlt (by rw [e]; exact hq)

theorem sp_lex_min (P H : ℤ → ℤ → Prop) (hpos : ∀ t k : ℤ, P t k → 1 ≤ t ∧ 1 ≤ k)
    (T t k : ℤ) (hP : P t k) (ht : t < T) (hn : ¬ H t k) :
    ∃ t1 k1 : ℤ, P t1 k1 ∧ t1 < T ∧ ¬ H t1 k1 ∧
      ∀ t2 k2 : ℤ, P t2 k2 → t2 < t1 ∨ t2 = t1 ∧ k2 < k1 → H t2 k2 := by
  have hp := hpos t k hP
  obtain ⟨t1, ht1, ⟨k0, hk0P, hk0H⟩, hmin1⟩ :=
    sp_min_above (fun t => ∃ k, P t k ∧ ¬ H t k) 0 t (by omega) ⟨k, hP, hn⟩
  have hp0 := hpos t1 k0 hk0P
  obtain ⟨k1, hk1, ⟨hP1, hH1⟩, hmin2⟩ :=
    sp_min_above (fun k => P t1 k ∧ ¬ H t1 k) 0 k0 (by omega) ⟨hk0P, hk0H⟩
  have htle : t1 ≤ t := by
    by_contra hc
    exact hmin1 t (by omega) (by omega) ⟨k, hP, hn⟩
  refine ⟨t1, k1, hP1, by omega, hH1, fun t2 k2 hP2 hlt => ?_⟩
  by_contra hH2
  have hp2 := hpos t2 k2 hP2
  rcases hlt with h | ⟨h, h'⟩
  · exact hmin1 t2 (by omega) h ⟨k2, hP2, hH2⟩
  · subst h
    exact hmin2 k2 (by omega) h' ⟨hP2, hH2⟩
end

-- The build's draft invariant
-- Draft invariant of the chain head (HashicorpRaft_v11).
-- mkGrant t v c  :=  makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v c
-- (the only vote-granting response shape: GrantSameTerm and CompletePersistVote).

-- ===== Configuration bookkeeping (local; ConfigurationSafety derives from CCIge) =====
invariant [LatestIdxEq] ∀ s, latestConfigIndex s = lastConfigIndex (logs s)
invariant [LatestCfgEq] ∀ s, latestConfig s = configAt allServers (logs s) (latestConfigIndex s)
invariant [CCIge] ∀ s, previousConfigIndex (logs s) ≤ committedConfigIndex s
invariant [CCIle] ∀ s, committedConfigIndex s ≤ latestConfigIndex s
-- minI/maxI are opaque to the solver: their laws, proved once.
invariant [MaxLaw] ∀ (a b : Int), a ≤ maxI a b ∧ b ≤ maxI a b ∧ (maxI a b = a ∨ maxI a b = b)
invariant [MinLaw] ∀ (a b : Int), minI a b ≤ a ∧ minI a b ≤ b ∧ (minI a b = a ∨ minI a b = b)
derive [MaxLaw] from []
derive [MinLaw] from []
derive [ConfigurationSafety] from [CCIge, MaxLaw]

-- ===== NumericDomains, by parts =====
invariant [NDServer] ∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧ 0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s
invariant [NDIndex] ∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t
invariant [NDMsg] ∀ m, sent m → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)
invariant [NDElec] ∀ e, electionHistory e → 0 ≤ (eterm e)
invariant [NDCommit] ∀ c, commitHistory c → 0 ≤ (cterm c)
invariant [CommitLeLen] ∀ s, commitIndex s ≤ TSeq.len (logs s)

-- ===== Votes: one granted vote per voter and term =====
invariant [VFNil] ∀ s, ¬ votedForDef s → votedFor s = nilServer
invariant [PendCur] ∀ s, pendingVoteDef s → pendingVoteTerm s = currentTerm s →
  votedForDef s ∧ votedFor s = pendingVoteCand s
invariant [PendOld] ∀ s, pendingVoteDef s → pendingVoteTerm s ≠ currentTerm s → ¬ votedForDef s
invariant [PendLe] ∀ s, pendingVoteDef s → pendingVoteTerm s ≤ currentTerm s
invariant [PendFollower] ∀ s, pendingVoteDef s → pcRole s = Follower
invariant [SelfVote] ∀ s, pcRole s ≠ Follower → votedForDef s ∧ votedFor s = s
invariant [GrantLe] ∀ (v c : server) (t : Int),
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v c) →
  t ≤ currentTerm v
invariant [GrantCur] ∀ (v c : server),
  sent (makeMessage .RequestVoteResponse .NoSub (currentTerm v) 0 0 true 0 0 TSeq.empty 0 false 0 v c) →
  votedForDef v ∧ votedFor v = c
invariant [PendNoGrant] ∀ (v c : server), pendingVoteDef v →
  ¬ sent (makeMessage .RequestVoteResponse .NoSub (pendingVoteTerm v) 0 0 true 0 0 TSeq.empty 0 false 0 v c)
invariant [GrantUniq] ∀ (v c1 c2 : server) (t : Int),
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v c1) →
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v c2) → c1 = c2

invariant [GrantCandTerm] ∀ (v c : server) (t : Int),
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v c) →
  t ≤ currentTerm c
invariant [PendCandTerm] ∀ s, pendingVoteDef s → pendingVoteTerm s ≤ currentTerm (pendingVoteCand s)

-- ===== Elections =====
invariant [CandVotes] ∀ s v, pcRole s = Candidate → FinSet.mem v (votesGranted s) →
  v = s ∨ sent (makeMessage .RequestVoteResponse .NoSub (currentTerm s) 0 0 true 0 0 TSeq.empty 0 false 0 v s)
invariant [LeaderElected] ∀ s, pcRole s = Leader →
  termElected (currentTerm s) ∧ termLeader (currentTerm s) = s
invariant [ElecNotCand] ∀ (T : Int), termElected T → currentTerm (termLeader T) = T →
  pcRole (termLeader T) ≠ .Candidate
invariant [ElecVotesOk] ∀ (t : Int) v, termElected t → FinSet.mem v (elecVotes (termLeader t) t) →
  v = termLeader t ∨
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 v (termLeader t))
invariant [ElecQuorum] ∀ (t : Int), termElected t →
  FinSet.card (FinSet.inter (elecVotes (termLeader t) t) (elecCfg (termLeader t) t)) * 2 >
    FinSet.card (elecCfg (termLeader t) t)
invariant [RVRespShape] ∀ m, sent m → mtype m = .RequestVoteResponse → mvoteGranted m →
  m = makeMessage .RequestVoteResponse .NoSub (mterm m) 0 0 true 0 0 TSeq.empty 0 false 0 (msource m) (mdest m)
invariant [LeaderTermPos] ∀ s, pcRole s ≠ Follower → 1 ≤ currentTerm s
invariant [ElecTermLe] ∀ (t : Int), termElected t → 1 ≤ t ∧ t ≤ currentTerm (termLeader t)
invariant [LLEmpty] ∀ (t : Int), ¬ termElected t → TSeq.len (leaderLog t) = 0
invariant [LeaderVotedSelf] ∀ (t : Int), termElected t → currentTerm (termLeader t) = t →
  votedForDef (termLeader t) ∧ votedFor (termLeader t) = termLeader t
invariant [PendNotLeader] ∀ s, pendingVoteDef s →
  ¬ (termElected (pendingVoteTerm s) ∧ termLeader (pendingVoteTerm s) = s)
invariant [LeaderNoGrant] ∀ (t : Int) c, termElected t →
  sent (makeMessage .RequestVoteResponse .NoSub t 0 0 true 0 0 TSeq.empty 0 false 0 (termLeader t) c) →
  c = termLeader t
invariant [ElecRec] ∀ e, electionHistory e →
  termElected (eterm e) ∧ eserver e = termLeader (eterm e) ∧ eentries e = candLog (eserver e) (eterm e)
derive [ElectionSafety] from [ElecRec]

-- Quorum laws (derive from []): two majorities of one configuration, or of configurations
-- one server apart, share a member.  Proved once on Finset.
invariant [QuorumSame] ∀ (c a b : serverSet),
  FinSet.card (FinSet.inter a c) * 2 > FinSet.card c →
  FinSet.card (FinSet.inter b c) * 2 > FinSet.card c →
  ∃ x, FinSet.mem x a ∧ FinSet.mem x b ∧ FinSet.mem x c
invariant [QuorumAdd] ∀ (c a b : serverSet) (y : server), ¬ FinSet.mem y c →
  FinSet.card (FinSet.inter a c) * 2 > FinSet.card c →
  FinSet.card (FinSet.inter b (FinSet.insert y c)) * 2 > FinSet.card (FinSet.insert y c) →
  ∃ x, FinSet.mem x a ∧ FinSet.mem x b ∧ FinSet.mem x c
invariant [QuorumRemove] ∀ (c a b : serverSet) (y : server), FinSet.mem y c →
  FinSet.card (FinSet.inter a c) * 2 > FinSet.card c →
  FinSet.card (FinSet.inter b (FinSet.remove y c)) * 2 > FinSet.card (FinSet.remove y c) →
  ∃ x, FinSet.mem x a ∧ FinSet.mem x b ∧ FinSet.mem x (FinSet.remove y c)
derive [QuorumSame] from []
derive [QuorumAdd] from []
derive [QuorumRemove] from []

-- ===== Logs: every entry of term t, with its prefix, is the term-t leader's =====
invariant [LeaderLogEq] ∀ s, pcRole s = Leader → leaderLog (currentTerm s) = logs s
invariant [CandLogEq] ∀ s, pcRole s = Candidate → candLog s (currentTerm s) = logs s
invariant [TermPos] ∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 1 ≤ entryTerm (TSeq.nth (logs s) k)
invariant [TermLeCur] ∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) →
  entryTerm (TSeq.nth (logs s) k) ≤ currentTerm s
invariant [LLTermLe] ∀ (t k : Int), 1 ≤ k → k ≤ TSeq.len (leaderLog t) →
  1 ≤ entryTerm (TSeq.nth (leaderLog t) k) ∧ entryTerm (TSeq.nth (leaderLog t) k) ≤ t
invariant [OriginLogs] ∀ s (k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len (logs s) →
  k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth (logs s) k))) ∧
  TSeq.nth (logs s) j = TSeq.nth (leaderLog (entryTerm (TSeq.nth (logs s) k))) j
invariant [OriginLL] ∀ (t k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len (leaderLog t) →
  k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth (leaderLog t) k))) ∧
  TSeq.nth (leaderLog t) j = TSeq.nth (leaderLog (entryTerm (TSeq.nth (leaderLog t) k))) j
derive [NumericDomains] from [NDServer, NDIndex, NDMsg, TermPos, NDElec, NDCommit]

-- ===== Append-entries messages and acceptance =====
invariant [AEEntries] ∀ m (j : Int), sent m → mtype m = .AppendEntriesRequest → 0 ≤ mprevLogIndex m →
  1 ≤ j → j ≤ TSeq.len (mentries m) →
  mprevLogIndex m + j ≤ TSeq.len (leaderLog (mterm m)) ∧
  TSeq.nth (mentries m) j = TSeq.nth (leaderLog (mterm m)) (mprevLogIndex m + j)
invariant [AEPrev] ∀ m, sent m → mtype m = .AppendEntriesRequest →
  mprevLogTerm m = 0 ∨ (1 ≤ mprevLogIndex m ∧ mprevLogIndex m ≤ TSeq.len (leaderLog (mterm m)) ∧
    mprevLogTerm m = entryTerm (TSeq.nth (leaderLog (mterm m)) (mprevLogIndex m)))
invariant [AECommit] ∀ m, sent m → mtype m = .AppendEntriesRequest →
  mcommitIndex m ≤ mprevLogIndex m + TSeq.len (mentries m) ∨ (1 ≤ mprevLogIndex m ∧ mprevLogTerm m = 0)
invariant [AETerm] ∀ m, sent m → mtype m = .AppendEntriesRequest →
  termElected (mterm m) ∧ msource m = termLeader (mterm m)
invariant [AEResp] ∀ m, sent m → mtype m = .AppendEntriesResponse → msuccess m →
  mmatchIndex m ≤ acc (msource m) (mterm m)
invariant [AccLe] ∀ x (t : Int), acc x t ≤ TSeq.len (leaderLog t)
invariant [AccNonneg] ∀ x (t : Int), 0 ≤ acc x t
invariant [AccTermLe] ∀ x (t : Int), 0 < acc x t → t ≤ currentTerm x
invariant [MatchLe] ∀ i s, pcRole i = Leader → matchIndex i s ≤ acc s (currentTerm i)

-- ===== Logs: candidate logs, election logs, monotone terms =====
invariant [RVReqShape] ∀ m, sent m → mtype m = .RequestVoteRequest →
  mlastLogTerm m = lastLogTermOf (candLog (msource m) (mterm m)) ∧
  mlastLogIndex m = TSeq.len (candLog (msource m) (mterm m)) ∧ mterm m ≤ currentTerm (msource m)
invariant [OriginCL] ∀ s (T k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len (candLog s T) →
  k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth (candLog s T) k))) ∧
  TSeq.nth (candLog s T) j = TSeq.nth (leaderLog (entryTerm (TSeq.nth (candLog s T) k))) j
invariant [CLTermLt] ∀ s (T k : Int), 1 ≤ k → k ≤ TSeq.len (candLog s T) →
  1 ≤ entryTerm (TSeq.nth (candLog s T) k) ∧ entryTerm (TSeq.nth (candLog s T) k) < T
invariant [ELinLL] ∀ (T j : Int), termElected T →
  TSeq.len (candLog (termLeader T) T) ≤ TSeq.len (leaderLog T) ∧
  (1 ≤ j → j ≤ TSeq.len (candLog (termLeader T) T) → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog T) j)
invariant [LLBeyond] ∀ (T j : Int), termElected T → TSeq.len (candLog (termLeader T) T) < j → j ≤ TSeq.len (leaderLog T) →
  entryTerm (TSeq.nth (leaderLog T) j) = T
invariant [TermMonoLL] ∀ (t j k : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len (leaderLog t) →
  entryTerm (TSeq.nth (leaderLog t) j) ≤ entryTerm (TSeq.nth (leaderLog t) k)

-- ===== Leader commits (qc t k: commitQ t k is a majority of commitCfg t k) =====
invariant [QCProps] ∀ (t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) →
  termElected t ∧ 1 ≤ k ∧ k ≤ TSeq.len (leaderLog t) ∧ entryTerm (TSeq.nth (leaderLog t) k) = t
invariant [QCMembers] ∀ (t k : Int) x, (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → FinSet.mem x (commitQ t k) →
  x = termLeader t ∨ k ≤ acc x t
invariant [LeaderFix] ∀ i, pcRole i = Leader → 1 ≤ commitIndex i →
  logTermAt (logs i) (commitIndex i) = currentTerm i → (FinSet.card (FinSet.inter (commitQ (currentTerm i) (commitIndex i)) (commitCfg (currentTerm i) (commitIndex i))) * 2 > FinSet.card (commitCfg (currentTerm i) (commitIndex i)))
invariant [LeaderFixCover] ∀ i, pcRole i = Leader → committedConfigIndex i = latestConfigIndex i →
  1 ≤ commitIndex i → logTermAt (logs i) (commitIndex i) = currentTerm i →
  latestConfigIndex i ≤ commitIndex i
invariant [LeaderOwnCfg] ∀ i, pcRole i = Leader → committedConfigIndex i = latestConfigIndex i →
  TSeq.len (candLog i (currentTerm i)) < latestConfigIndex i → latestConfigIndex i ≤ commitIndex i

-- Each configuration entry a leader created: the fix commit below it, its parent, one server apart.
invariant [CfgEntry] ∀ (t p : Int), 1 ≤ p → p ≤ TSeq.len (leaderLog t) →
  entryKind (TSeq.nth (leaderLog t) p) = .ConfigEntry → entryTerm (TSeq.nth (leaderLog t) p) = t →
  latestConfigIdxIn (leaderLog t) (p - 1) ≤ fixIdx t p ∧ fixIdx t p < p ∧ 1 ≤ fixIdx t p ∧
  entryTerm (TSeq.nth (leaderLog t) (fixIdx t p)) = t ∧ (FinSet.card (FinSet.inter (commitQ t (fixIdx t p)) (commitCfg t (fixIdx t p))) * 2 > FinSet.card (commitCfg t (fixIdx t p))) ∧
  ((∃ y, ¬ FinSet.mem y (configAt allServers (leaderLog t) (latestConfigIdxIn (leaderLog t) (p - 1))) ∧
      entryConfig (TSeq.nth (leaderLog t) p) =
        FinSet.insert y (configAt allServers (leaderLog t) (latestConfigIdxIn (leaderLog t) (p - 1)))) ∨
   (∃ y, FinSet.mem y (configAt allServers (leaderLog t) (latestConfigIdxIn (leaderLog t) (p - 1))) ∧
      entryConfig (TSeq.nth (leaderLog t) p) =
        FinSet.remove y (configAt allServers (leaderLog t) (latestConfigIdxIn (leaderLog t) (p - 1)))))

-- The configuration a leader commit used: that of its last configuration entry made before it.
invariant [QCCfgLast] ∀ (t k p : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → 1 ≤ p → p ≤ TSeq.len (leaderLog t) →
  entryKind (TSeq.nth (leaderLog t) p) = .ConfigEntry →
  (entryTerm (TSeq.nth (leaderLog t) p) < t ∨ fixIdx t p < k) →
  (∀ (p2 : Int), p < p2 → p2 ≤ TSeq.len (leaderLog t) → entryKind (TSeq.nth (leaderLog t) p2) = .ConfigEntry →
     entryTerm (TSeq.nth (leaderLog t) p2) = t ∧ k ≤ fixIdx t p2) →
  commitCfg t k = entryConfig (TSeq.nth (leaderLog t) p)
invariant [QCCfgNone] ∀ (t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) →
  (∀ (p : Int), 1 ≤ p → p ≤ TSeq.len (leaderLog t) → entryKind (TSeq.nth (leaderLog t) p) = .ConfigEntry →
     entryTerm (TSeq.nth (leaderLog t) p) = t ∧ k ≤ fixIdx t p) →
  commitCfg t k = allServers
invariant [QCCfgOrder] ∀ (t k p p2 : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → 1 ≤ p → p < p2 → p2 ≤ TSeq.len (leaderLog t) →
  entryKind (TSeq.nth (leaderLog t) p) = .ConfigEntry → entryKind (TSeq.nth (leaderLog t) p2) = .ConfigEntry →
  (entryTerm (TSeq.nth (leaderLog t) p2) < t ∨ fixIdx t p2 < k) →
  (entryTerm (TSeq.nth (leaderLog t) p) < t ∨ fixIdx t p < k)

-- ===== Leader completeness machinery =====
-- KEEP: a prefix a server accepted stays in its log while every leader since contains it.
invariant [Keep] ∀ x (t k : Int), 1 ≤ k → (k ≤ acc x t ∨ (x = termLeader t ∧ termElected t ∧ k ≤ TSeq.len (leaderLog t))) →
  (∀ (T : Int), termElected T → t < T → (T < currentTerm x ∨ (T = currentTerm x ∧ pcRole x ≠ .Candidate)) →
     (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j)) →
  (k ≤ TSeq.len (logs x) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (logs x) j = TSeq.nth (leaderLog t) j)
-- VOTEOK: a candidate's granted votes from acceptors of a term-t prefix ending in a term-t entry.
invariant [VoteOk] ∀ c x (t k : Int), pcRole c = .Candidate → 1 ≤ k → t < currentTerm c →
  entryTerm (TSeq.nth (leaderLog t) k) = t →
  sent (makeMessage .RequestVoteResponse .NoSub (currentTerm c) 0 0 true 0 0 TSeq.empty 0 false 0 x c) → (k ≤ acc x t ∨ (x = termLeader t ∧ termElected t ∧ k ≤ TSeq.len (leaderLog t))) →
  (∀ (T : Int), termElected T → t < T → T ≤ currentTerm c → (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j)) →
  (k ≤ TSeq.len (logs c) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (logs c) j = TSeq.nth (leaderLog t) j)
-- PENDOK: the same for a pending (unpersisted) vote.
invariant [PendOk] ∀ x (t k : Int), pendingVoteDef x → 1 ≤ k → t < pendingVoteTerm x →
  entryTerm (TSeq.nth (leaderLog t) k) = t → (k ≤ acc x t ∨ (x = termLeader t ∧ termElected t ∧ k ≤ TSeq.len (leaderLog t))) →
  (∀ (T : Int), termElected T → t < T → T ≤ pendingVoteTerm x → (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j)) →
  (k ≤ TSeq.len (candLog (pendingVoteCand x) (pendingVoteTerm x)) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (pendingVoteCand x) (pendingVoteTerm x)) j = TSeq.nth (leaderLog t) j)
-- ELECOK: frozen at an election, for its recorded voters.
invariant [ElecOk] ∀ x (T t k : Int), termElected T → FinSet.mem x (elecVotes (termLeader T) T) → 1 ≤ k → t < T →
  entryTerm (TSeq.nth (leaderLog t) k) = t → (k ≤ acc x t ∨ (x = termLeader t ∧ termElected t ∧ k ≤ TSeq.len (leaderLog t))) →
  (∀ (T2 : Int), termElected T2 → t < T2 → T2 < T → (k ≤ TSeq.len (candLog (termLeader T2) T2) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T2) T2) j = TSeq.nth (leaderLog t) j)) →
  (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j)
invariant [ElecVoterTerm] ∀ x (T : Int), termElected T → FinSet.mem x (elecVotes (termLeader T) T) →
  T ≤ currentTerm x
-- LCq: every leader commit is in the election log of every later term.
invariant [LCq] ∀ (t k T : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → termElected T → t < T → (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j)
-- A candidate with a quorum is in a term with no leader yet.
invariant [CandNoQuorum] ∀ s, pcRole s = .Candidate → termElected (currentTerm s) →
  ¬ (FinSet.card (FinSet.inter (votesGranted s) (latestConfig s)) * 2 > FinSet.card (latestConfig s))

invariant [LeaderFixLe] ∀ i (p : Int), pcRole i = .Leader → 1 ≤ p → p ≤ TSeq.len (logs i) →
  entryKind (TSeq.nth (logs i) p) = .ConfigEntry → entryTerm (TSeq.nth (logs i) p) = currentTerm i →
  fixIdx (currentTerm i) p ≤ commitIndex i
invariant [LeaderQCLe] ∀ i (k : Int), pcRole i = .Leader → (FinSet.card (FinSet.inter (commitQ (currentTerm i) k) (commitCfg (currentTerm i) k)) * 2 > FinSet.card (commitCfg (currentTerm i) k)) → k ≤ commitIndex i

-- ===== Commit records, commit indices and the committed prefix of each server =====
invariant [CommitRed] ∀ c, commitHistory c → ∃ (t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) ∧ t ≤ cterm c ∧
  TSeq.len (centries c) ≤ k ∧
  ∀ (j : Int), 1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (leaderLog t) j
invariant [CommitInLL] ∀ c (j : Int), commitHistory c →
  TSeq.len (centries c) ≤ TSeq.len (leaderLog (cterm c)) ∧
  (1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (leaderLog (cterm c)) j)
invariant [CommitTermLe] ∀ c, commitHistory c → termElected (cterm c) ∧ cterm c ≤ currentTerm (cserver c)
invariant [CEPpt] ∀ c (j : Int), commitHistory c →
  TSeq.len (centries c) ≤ TSeq.len (logs (cserver c)) ∧
  (1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (logs (cserver c)) j)
invariant [CIRed] ∀ s, 1 ≤ commitIndex s → ∃ (t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) ∧ t ≤ currentTerm s ∧
  commitIndex s ≤ k ∧
  ∀ (j : Int), 1 ≤ j → j ≤ commitIndex s → TSeq.nth (logs s) j = TSeq.nth (leaderLog t) j
invariant [AECommitRed] ∀ m, sent m → mtype m = .AppendEntriesRequest → 1 ≤ mcommitIndex m →
  ∃ (t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) ∧ t ≤ mterm m ∧ mcommitIndex m ≤ k ∧
  ∀ (j : Int), 1 ≤ j → j ≤ mcommitIndex m →
    TSeq.nth (leaderLog (mterm m)) j = TSeq.nth (leaderLog t) j

-- ===== Reconfiguration (D5): single-state lemmas, each proved once (derive) =====
-- Majorities of two configurations at most one server apart share a member.
invariant [QuorumClose] ∀ (A B Q1 Q2 : serverSet), (A = B ∨ (∃ y, ¬ FinSet.mem y A ∧ B = FinSet.insert y A) ∨ (∃ y, FinSet.mem y A ∧ B = FinSet.remove y A) ∨ (∃ y, ¬ FinSet.mem y B ∧ A = FinSet.insert y B) ∨ (∃ y, FinSet.mem y B ∧ A = FinSet.remove y B)) →
  FinSet.card (FinSet.inter Q1 A) * 2 > FinSet.card A →
  FinSet.card (FinSet.inter Q2 B) * 2 > FinSet.card B →
  ∃ x, FinSet.mem x Q1 ∧ FinSet.mem x Q2 ∧ FinSet.mem x A ∧ FinSet.mem x B
derive [QuorumClose] from [QuorumSame, QuorumAdd, QuorumRemove]
-- An election's configuration is its log's.
invariant [ElecCfgEq] ∀ (T : Int), termElected T → elecCfg (termLeader T) T = (configAt allServers (candLog (termLeader T) T) (lastConfigIndex (candLog (termLeader T) T)))
-- Two logs of candidates of one term T that hold every leader commit of an earlier term have
-- configurations at most one server apart.
invariant [CfgCloseActive] ∀ (L1 L2 : logSeq) (T : Int), (∀ (k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len L1 → k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth L1 k))) ∧ TSeq.nth L1 j = TSeq.nth (leaderLog (entryTerm (TSeq.nth L1 k))) j) → (∀ (k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len L2 → k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth L2 k))) ∧ TSeq.nth L2 j = TSeq.nth (leaderLog (entryTerm (TSeq.nth L2 k))) j) →
  (∀ (k : Int), 1 ≤ k → k ≤ TSeq.len L1 → 1 ≤ entryTerm (TSeq.nth L1 k) ∧ entryTerm (TSeq.nth L1 k) < T) → (∀ (k : Int), 1 ≤ k → k ≤ TSeq.len L2 → 1 ≤ entryTerm (TSeq.nth L2 k) ∧ entryTerm (TSeq.nth L2 k) < T) → (∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → t2 < T → (k2 ≤ TSeq.len L1 ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth L1 j2 = TSeq.nth (leaderLog t2) j2)) → (∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → t2 < T → (k2 ≤ TSeq.len L2 ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth L2 j2 = TSeq.nth (leaderLog t2) j2)) →
  ((configAt allServers L1 (lastConfigIndex L1)) = (configAt allServers L2 (lastConfigIndex L2)) ∨ (∃ y, ¬ FinSet.mem y (configAt allServers L1 (lastConfigIndex L1)) ∧ (configAt allServers L2 (lastConfigIndex L2)) = FinSet.insert y (configAt allServers L1 (lastConfigIndex L1))) ∨ (∃ y, FinSet.mem y (configAt allServers L1 (lastConfigIndex L1)) ∧ (configAt allServers L2 (lastConfigIndex L2)) = FinSet.remove y (configAt allServers L1 (lastConfigIndex L1))) ∨ (∃ y, ¬ FinSet.mem y (configAt allServers L2 (lastConfigIndex L2)) ∧ (configAt allServers L1 (lastConfigIndex L1)) = FinSet.insert y (configAt allServers L2 (lastConfigIndex L2))) ∨ (∃ y, FinSet.mem y (configAt allServers L2 (lastConfigIndex L2)) ∧ (configAt allServers L1 (lastConfigIndex L1)) = FinSet.remove y (configAt allServers L2 (lastConfigIndex L2))))
derive [CfgCloseActive] from [OriginLL, CfgEntry, QCProps, TermMonoLL, LLTermLe]
-- A log missing some leader commit of an earlier term misses a least one (by term, then index).
invariant [LackMin] ∀ (L : logSeq) (T t k : Int), (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → t < T → ¬ (k ≤ TSeq.len L ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth L j = TSeq.nth (leaderLog t) j) →
  ∃ (t1 k1 : Int), (FinSet.card (FinSet.inter (commitQ t1 k1) (commitCfg t1 k1)) * 2 > FinSet.card (commitCfg t1 k1)) ∧ t1 < T ∧ ¬ (k1 ≤ TSeq.len L ∧ ∀ (j : Int), 1 ≤ j → j ≤ k1 → TSeq.nth L j = TSeq.nth (leaderLog t1) j) ∧
    (∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → (t2 < t1 ∨ (t2 = t1 ∧ k2 < k1)) → (k2 ≤ TSeq.len L ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth L j2 = TSeq.nth (leaderLog t2) j2))
derive [LackMin] from [QCProps, ElecTermLe]
-- If some election after term t misses the term-t prefix up to k, a least such election does.
invariant [LackMinElec] ∀ (t k T : Int), termElected T → t < T → ¬ (k ≤ TSeq.len (candLog (termLeader T) T) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T) T) j = TSeq.nth (leaderLog t) j) →
  ∃ (T1 : Int), termElected T1 ∧ t < T1 ∧ ¬ (k ≤ TSeq.len (candLog (termLeader T1) T1) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T1) T1) j = TSeq.nth (leaderLog t) j) ∧
    (∀ (T2 : Int), termElected T2 → t < T2 → T2 < T1 → (k ≤ TSeq.len (candLog (termLeader T2) T2) ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k → TSeq.nth (candLog (termLeader T2) T2) j2 = TSeq.nth (leaderLog t) j2))
derive [LackMinElec] from []
-- A candidate-term log missing a least leader commit (t,k) has a configuration at most one
-- server from the one that commit used.
invariant [CfgCloseLack] ∀ (L : logSeq) (T t k : Int), (∀ (k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len L → k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth L k))) ∧ TSeq.nth L j = TSeq.nth (leaderLog (entryTerm (TSeq.nth L k))) j) → (∀ (k : Int), 1 ≤ k → k ≤ TSeq.len L → 1 ≤ entryTerm (TSeq.nth L k) ∧ entryTerm (TSeq.nth L k) < T) →
  (FinSet.card (FinSet.inter (commitQ t k) (commitCfg t k)) * 2 > FinSet.card (commitCfg t k)) → t < T → ¬ (k ≤ TSeq.len L ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth L j = TSeq.nth (leaderLog t) j) →
  (∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → (t2 < t ∨ (t2 = t ∧ k2 < k)) → (k2 ≤ TSeq.len L ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth L j2 = TSeq.nth (leaderLog t2) j2)) →
  (∀ (T2 : Int), termElected T2 → t < T2 → T2 < T → (k ≤ TSeq.len (candLog (termLeader T2) T2) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T2) T2) j = TSeq.nth (leaderLog t) j)) →
  ((configAt allServers L (lastConfigIndex L)) = (commitCfg t k) ∨ (∃ y, ¬ FinSet.mem y (configAt allServers L (lastConfigIndex L)) ∧ (commitCfg t k) = FinSet.insert y (configAt allServers L (lastConfigIndex L))) ∨ (∃ y, FinSet.mem y (configAt allServers L (lastConfigIndex L)) ∧ (commitCfg t k) = FinSet.remove y (configAt allServers L (lastConfigIndex L))) ∨ (∃ y, ¬ FinSet.mem y (commitCfg t k) ∧ (configAt allServers L (lastConfigIndex L)) = FinSet.insert y (commitCfg t k)) ∨ (∃ y, FinSet.mem y (commitCfg t k) ∧ (configAt allServers L (lastConfigIndex L)) = FinSet.remove y (commitCfg t k)))
derive [CfgCloseLack] from [OriginLL, CfgEntry, QCProps, QCCfgLast, QCCfgNone, QCCfgOrder, TermMonoLL, LLTermLe, LCq, ELinLL, LLBeyond, CLTermLt, LLEmpty]
-- The same for the commit a leader is about to make: a log holding every leader commit of a
-- term before T but missing the leader's own term-t prefix up to an entry of term t.
invariant [CfgCloseLeader] ∀ (L : logSeq) (T k : Int) i, (∀ (k j : Int), 1 ≤ j → j ≤ k → k ≤ TSeq.len L → k ≤ TSeq.len (leaderLog (entryTerm (TSeq.nth L k))) ∧ TSeq.nth L j = TSeq.nth (leaderLog (entryTerm (TSeq.nth L k))) j) → (∀ (k : Int), 1 ≤ k → k ≤ TSeq.len L → 1 ≤ entryTerm (TSeq.nth L k) ∧ entryTerm (TSeq.nth L k) < T) →
  pcRole i = .Leader → currentTerm i < T → 1 ≤ k → k ≤ TSeq.len (logs i) →
  entryTerm (TSeq.nth (logs i) k) = currentTerm i → ¬ (k ≤ TSeq.len L ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth L j = TSeq.nth (leaderLog (currentTerm i)) j) →
  (∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → t2 < T → (k2 ≤ TSeq.len L ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth L j2 = TSeq.nth (leaderLog t2) j2)) →
  (∀ (T2 : Int), termElected T2 → currentTerm i < T2 → T2 < T → (k ≤ TSeq.len (candLog (termLeader T2) T2) ∧ ∀ (j : Int), 1 ≤ j → j ≤ k → TSeq.nth (candLog (termLeader T2) T2) j = TSeq.nth (leaderLog (currentTerm i)) j)) →
  ((configAt allServers L (lastConfigIndex L)) = (latestConfig i) ∨ (∃ y, ¬ FinSet.mem y (configAt allServers L (lastConfigIndex L)) ∧ (latestConfig i) = FinSet.insert y (configAt allServers L (lastConfigIndex L))) ∨ (∃ y, FinSet.mem y (configAt allServers L (lastConfigIndex L)) ∧ (latestConfig i) = FinSet.remove y (configAt allServers L (lastConfigIndex L))) ∨ (∃ y, ¬ FinSet.mem y (latestConfig i) ∧ (configAt allServers L (lastConfigIndex L)) = FinSet.insert y (latestConfig i)) ∨ (∃ y, FinSet.mem y (latestConfig i) ∧ (configAt allServers L (lastConfigIndex L)) = FinSet.remove y (latestConfig i)))
derive [CfgCloseLeader] from [OriginLL, CfgEntry, QCProps, TermMonoLL, LLTermLe, LCq, ELinLL, LLBeyond, CLTermLt, LeaderLogEq, LatestCfgEq, LatestIdxEq, LLEmpty]

-- A would-be candidate for term T whose quorum Q consists of itself and voters that granted it
-- term T holds every leader commit of a term before T.
invariant [CandActiveQ] ∀ s (T : Int) (Q : serverSet),
  (∀ (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → entryTerm (TSeq.nth (logs s) k) < T) →
  FinSet.card (FinSet.inter Q (latestConfig s)) * 2 > FinSet.card (latestConfig s) →
  (∀ x, FinSet.mem x Q → x = s ∨
     (pcRole s = .Candidate ∧ currentTerm s = T ∧ sent (makeMessage .RequestVoteResponse .NoSub T 0 0 true 0 0 TSeq.empty 0 false 0 x s))) →
  (currentTerm s < T ∨ (currentTerm s = T ∧ pcRole s = .Candidate)) →
  ∀ (t2 k2 : Int), (FinSet.card (FinSet.inter (commitQ t2 k2) (commitCfg t2 k2)) * 2 > FinSet.card (commitCfg t2 k2)) → t2 < T → (k2 ≤ TSeq.len (logs s) ∧ ∀ (j2 : Int), 1 ≤ j2 → j2 ≤ k2 → TSeq.nth (logs s) j2 = TSeq.nth (leaderLog t2) j2)
derive [CandActiveQ] from [LackMin, CfgCloseLack, QuorumClose, QCMembers, QCProps, Keep, VoteOk, LCq, OriginLogs, TermPos, LatestCfgEq, LatestIdxEq]

-- ===== The checked properties, from the clauses above =====
derive [LogMatching] from [OriginLogs, MinLaw]
derive [CommittedEntriesPreserved] from [CEPpt]
derive [LeaderCompleteness] from [CommitRed, LCq, ElecRec, QCProps]
derive [StateMachineSafety] from [CommitRed, CommitInLL, LCq, ELinLL, QCProps, ElecTermLe]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem QuorumAdd_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@QuorumAdd ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro a b h
  exact quorum_add _ _ _ _ a b h

@[veil]
theorem QuorumSame_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@QuorumSame ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro a b
  exact quorum_same _ _ _ a b

@[veil]
theorem QuorumRemove_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@QuorumRemove ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro a b h
  exact quorum_remove _ _ _ _ a b h

@[veil]
theorem MaxLaw_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@MaxLaw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  clear has
  unfold maxI
  split <;> omega

@[veil]
theorem MinLaw_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@MinLaw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  clear has
  unfold minI
  split <;> omega

@[veil]
theorem AdvanceCommitIndex_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v11.AdvanceCommitIndex._veil_dec_type_0 server χ (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq) value logEntry (List logEntry) message
          electionRec commitRec commitSet electionSet χ_rep] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro hL nc h1 h2 h3 h4 h5
  split_ifs
  all_goals
    first
    | exact h_Keep
    | (intro x t k hk hacc hT
       apply h_Keep x t k hk hacc
       intro T hE ht hb
       apply hT T hE ht
       rcases hb with hb | ⟨hb1, hb2⟩
       · exact Or.inl hb
       · right
         refine ⟨hb1, ?_⟩
         by_cases hix : i = x
         · simp [hix]
         · simp [hix]; exact hb2)

@[veil]
theorem Crash_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Crash.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro hk hacc hT
  apply h_Keep x t k hk hacc
  intro T hE ht hb
  apply hT T hE ht
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact Or.inl hb
  · right
    refine ⟨hb1, ?_⟩
    by_cases hix : i = x
    · simp [hix]
    · simp [hix]; exact hb2

@[veil]
theorem Timeout_VoteOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [VoteOk, GrantCandTerm, ElecTermLe]
  have h7 := has.2.2.2.2.2.2.1
  have hne : ∀ (a2 a2' a3' a4' : ℤ) (x c y d : server), th.makeMessage .RequestVoteResponse .NoSub a2 0 0 true 0 0 [] 0 false 0 x c = th.makeMessage .RequestVoteRequest .NoSub a2' a3' a4' false 0 0 [] 0 false 0 y d → False := by
    intro a2 a2' a3' a4' x c y d h
    have e1 := congrArg th.mvoteGranted h
    have e2 := (((h7 .RequestVoteResponse .NoSub a2 0 0).2 0 0 [] 0).1 0 x c).2.2.2.2.2.1
    have e3 := (((h7 .RequestVoteRequest .NoSub a2' a3' a4').1 0 0 [] 0).1 0 y d).2.2.2.2.2.1
    rw [e2, e3] at e1
    exact absurd e1 (by decide)
  intro hr hc hpend c x t k hcand hk ht hte hsent hacc hT
  by_cases hic : i = c
  · subst hic
    exfalso
    simp only [if_true] at hsent ht
    rcases hsent with h | ⟨_, _, heq⟩
    · have := h_GrantCandTerm x i _ h
      omega
    · exact hne _ _ _ _ _ _ _ _ heq
  · have hcand := hcand hic
    rw [if_neg hic] at ht hT hsent
    rcases hsent with h | ⟨_, _, heq⟩
    · refine h_VoteOk c x t k hcand hk ht hte h hacc ?_
      intro T hT1 hT2 hT3
      have hh := hT T hT1 hT2 hT3
      have hn : ¬ (i = st.termLeader T ∧ st.currentTerm i + 1 = T) := by
        rintro ⟨h1, h2⟩
        have h0 := (h_ElecTermLe T hT1).2
        rw [← h1] at h0
        have h3 : st.currentTerm i + 1 ≤ st.currentTerm i := by rw [h2]; exact h0
        exact Int.lt_irrefl _ (Int.lt_iff_add_one_le.mpr h3)
      rwa [if_neg hn] at hh
    · exact (hne _ _ _ _ _ _ _ _ heq).elim

@[veil]
theorem Timeout_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep, ElecTermLe]
  intro hr hm hp x t k hk hacc hT
  apply h_Keep x t k hk hacc
  intro T hE ht hb
  have hle := h_ElecTermLe T hE
  have hcond : ¬ (i = st.termLeader T ∧ st.currentTerm i + 1 = T) := by
    rintro ⟨h1, h2⟩
    obtain ⟨_, h3⟩ := hle
    rw [← h1] at h3
    rw [← h2] at h3
    exact absurd h3 (by omega)
  have := hT T hE ht (by
    by_cases hix : i = x
    · subst hix
      rw [if_pos rfl]
      left
      rcases hb with hb | ⟨hb, _⟩ <;> omega
    · rw [if_neg hix]
      rcases hb with hb | ⟨hb1, hb2⟩
      · exact Or.inl hb
      · exact Or.inr ⟨hb1, hix, hb2⟩)
  simpa [hcond] using this

@[veil]
theorem Timeout_PendOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@PendOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [PendOk, PendCandTerm, ElecTermLe]
  have hnot : ∀ T : ℤ, st.termElected T = true → ¬ (i = st.termLeader T ∧ st.currentTerm i + 1 = T) := by
    intro T hT1 ⟨h1, h2⟩
    have h0 := (h_ElecTermLe T hT1).2
    rw [← h1] at h0
    have h3 : st.currentTerm i + 1 ≤ st.currentTerm i := by rw [h2]; exact h0
    exact Int.lt_irrefl _ (Int.lt_iff_add_one_le.mpr h3)
  intro hr hc hpend x t k hx hk ht hte hacc hT
  have hP := h_PendCandTerm x hx
  have hn : ¬ (i = st.pendingVoteCand x ∧ st.currentTerm i + 1 = st.pendingVoteTerm x) := by
    rintro ⟨h1, h2⟩
    rw [← h1, ← h2] at hP
    exact Int.lt_irrefl _ (Int.lt_iff_add_one_le.mpr hP)
  rw [if_neg hn]
  refine h_PendOk x t k hx hk ht hte hacc ?_
  intro T hT1 hT2 hT3
  have hh := hT T hT1 hT2 hT3
  rwa [if_neg (hnot T hT1)] at hh

@[veil]
theorem Timeout_ElecOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ElecOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ElecOk, ElecTermLe]
  have hnot : ∀ T : ℤ, st.termElected T = true → ¬ (i = st.termLeader T ∧ st.currentTerm i + 1 = T) := by
    intro T hT1 ⟨h1, h2⟩
    have h0 := (h_ElecTermLe T hT1).2
    rw [← h1] at h0
    have h3 : st.currentTerm i + 1 ≤ st.currentTerm i := by rw [h2]; exact h0
    exact Int.lt_irrefl _ (Int.lt_iff_add_one_le.mpr h3)
  intro hr hc hpend x T t k hT1 hT2 hk ht hte hacc hT
  rw [if_neg (hnot T hT1)]
  refine h_ElecOk x T t k hT1 hT2 hk ht hte hacc ?_
  intro T2 hT3 hT4 hT5
  have hh := hT T2 hT3 hT4 hT5
  rwa [if_neg (hnot T2 hT3)] at hh

@[veil]
theorem CfgCloseActive_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@OriginLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CfgEntry ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@TermMonoLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@LLTermLe ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@CfgCloseActive ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                    (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [CfgEntry, TermMonoLL]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, hgr, _, _, _⟩ := has
  intro hc1 hc2 hb1 hb2 ha1 ha2
  exact rc_cfg_close_active hmem hgr h_TermMonoLL h_CfgEntry L1 L2 T hc1 hc2 hb1 hb2 ha1 ha2

@[veil]
theorem CheckLeaderLease_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckLeaderLease.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro g1
  split_ifs
  all_goals
    first
    | exact h_Keep
    | (intro x t k hk hacc hT
       apply h_Keep x t k hk hacc
       intro T hE ht hb
       apply hT T hE ht
       rcases hb with hb | ⟨hb1, hb2⟩
       · exact Or.inl hb
       · right
         refine ⟨hb1, ?_⟩
         by_cases hix : i = x
         · simp [hix, g1]
         · simp [hix]; exact hb2)

@[veil]
theorem ProposeConfigChange_ElecOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ElecOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ElecOk, LeaderLogEq, LeaderElected, ElecVoterTerm, AccLe]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,happ,_⟩ := has
  intro hr hc hpend hd hcc x T t k hT1 hT2 hk ht hte hacc hT
  by_cases hct : st.currentTerm i = t
  · rw [if_pos hct] at hte hacc hT ⊢
    have hLL : st.leaderLog t = st.logs i := hct ▸ h_LeaderLogEq i hr
    rcases hacc with hacc | ⟨hx, _, _⟩
    · have hk1 : k ≤ ↑(st.logs i).length := by
        have h0 := h_AccLe x t
        rw [hLL] at h0
        exact Int.le_trans hacc h0
      have hconv : ∀ (e : logEntry) (j : ℤ), 1 ≤ j → j ≤ k → listNth (st.logs i ++ [e]) j = listNth (st.leaderLog t) j := fun e j h1 h2 => by
        rw [happ (st.logs i) e j h1 (Int.le_trans h2 hk1), hLL]
      rw [happ _ _ k hk hk1] at hte
      have hpre := h_ElecOk x T t k hT1 hT2 hk ht (by rw [hLL]; exact hte) (Or.inl hacc) (fun T2 a b cc => by
        have hh := hT T2 a b cc
        exact ⟨hh.1, fun j h1 h2 => (hh.2 j h1 h2).trans (hconv _ j h1 h2)⟩)
      exact ⟨hpre.1, fun j h1 h2 => (hpre.2 j h1 h2).trans (hconv _ j h1 h2).symm⟩
    · exfalso
      rw [← hct, (h_LeaderElected i hr).2] at hx
      have hv := h_ElecVoterTerm x T hT1 hT2
      rw [hx, hct] at hv
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le ht hv)
  · rw [if_neg hct] at hte hacc hT ⊢
    exact h_ElecOk x T t k hT1 hT2 hk ht hte hacc hT

@[veil]
theorem ProposeConfigChange_VoteOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [VoteOk, LeaderLogEq, LeaderElected, GrantLe, AccLe]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,happ,_⟩ := has
  intro hr hc hpend hd hcc c x t k hcand hk ht hte hsent hacc hT
  by_cases hic : i = c
  · subst hic
    rw [hr] at hcand
    cases hcand
  · rw [if_neg hic]
    by_cases hct : st.currentTerm i = t
    · rw [if_pos hct] at hte hacc hT ⊢
      have hLL : st.leaderLog t = st.logs i := hct ▸ h_LeaderLogEq i hr
      rcases hacc with hacc | ⟨hx, _, _⟩
      · have hk1 : k ≤ ↑(st.logs i).length := by
          have h0 := h_AccLe x t
          rw [hLL] at h0
          exact Int.le_trans hacc h0
        have hconv : ∀ (e : logEntry) (j : ℤ), 1 ≤ j → j ≤ k → listNth (st.logs i ++ [e]) j = listNth (st.leaderLog t) j := fun e j h1 h2 => by
          rw [happ (st.logs i) e j h1 (Int.le_trans h2 hk1), hLL]
        rw [happ _ _ k hk hk1] at hte
        have hpre := h_VoteOk c x t k hcand hk ht (by rw [hLL]; exact hte) hsent (Or.inl hacc) (fun T a b cc => by
          have hh := hT T a b cc
          exact ⟨hh.1, fun j h1 h2 => (hh.2 j h1 h2).trans (hconv _ j h1 h2)⟩)
        exact ⟨hpre.1, fun j h1 h2 => (hpre.2 j h1 h2).trans (hconv _ j h1 h2).symm⟩
      · exfalso
        rw [← hct, (h_LeaderElected i hr).2] at hx
        have hg := h_GrantLe x c _ hsent
        rw [hx, hct] at hg
        exact Int.lt_irrefl _ (Int.lt_of_lt_of_le ht hg)
    · rw [if_neg hct] at hte hacc hT ⊢
      exact h_VoteOk c x t k hcand hk ht hte hsent hacc hT

@[veil]
theorem HandleRequestVoteResponse_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro g0 g1 g2
  split_ifs with hlt
  · intro x t k hk hacc hT
    apply h_Keep x t k hk hacc
    intro T hE ht hb
    apply hT T hE ht
    by_cases hix : th.mdest ‹message› = x
    · subst hix
      rw [if_pos rfl, if_pos rfl]
      left
      rcases hb with hb | ⟨hb, _⟩ <;> omega
    · rw [if_neg hix, if_neg hix]
      exact hb
  · exact h_Keep

@[veil]
theorem HandleReplicateResponse_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleReplicateResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro g0 g1 g2 g3
  split_ifs with hlt
  · intro x t k hk hacc hT
    apply h_Keep x t k hk hacc
    intro T hE ht hb
    apply hT T hE ht
    by_cases hix : th.mdest ‹message› = x
    · subst hix
      rw [if_pos rfl, if_pos rfl]
      left
      rcases hb with hb | ⟨hb, _⟩ <;> omega
    · rw [if_neg hix, if_neg hix]
      exact hb
  · exact h_Keep

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_Keep (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro g0 g1 g2 g3 g4 g5
  intro x t k hk hacc hT
  apply h_Keep x t k hk hacc
  intro T hE ht hb
  apply hT T hE ht
  by_cases hix : th.mdest m = x
  · subst hix
    rw [if_pos rfl, if_pos rfl]
    left
    rcases hb with hb | ⟨hb, _⟩ <;> omega
  · rw [if_neg hix, if_neg hix]
    exact hb

@[veil]
theorem HandleRequestVoteRequest_Reject_Keep (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_Reject.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [Keep]
  intro g0 g1 g2 g3 g4
  split_ifs with hlt
  · intro x t k hk hacc hT
    apply h_Keep x t k hk hacc
    intro T hE ht hb
    apply hT T hE ht
    by_cases hix : th.mdest m = x
    · subst hix
      rw [if_pos rfl, if_pos rfl]
      left
      rcases hb with hb | ⟨hb, _⟩ <;> omega
    · rw [if_neg hix, if_neg hix]
      exact hb
  · exact h_Keep

@[veil]
theorem BecomeLeader_VoteOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [VoteOk, CandNoQuorum, GrantLe, LLEmpty, AccLe]
  intro hr hc c x t k hcand hk ht hte hsent hacc hT
  have hne : ¬ st.termElected (st.currentTerm i) = true := fun h => (Int.not_lt.mpr (h_CandNoQuorum i hr h)) hc
  by_cases hic : i = c
  · rw [if_pos hic] at hcand
    cases hcand
  · rw [if_neg hic] at hcand
    by_cases hct : st.currentTerm i = t
    · exfalso
      rw [if_pos hct] at hacc
      rcases hacc with hacc | ⟨hx, _, _⟩
      · have hne' : st.termElected t = false := Bool.eq_false_iff.mpr (by rw [← hct]; exact hne)
        have h1 := h_AccLe x t
        rw [h_LLEmpty t hne'] at h1
        have h2 := Int.le_trans hacc h1
        exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int.lt_of_lt_of_le Int.zero_lt_one hk) h2)
      · have hg := h_GrantLe x c _ hsent
        rw [hx, hct] at hg
        exact Int.lt_irrefl _ (Int.lt_of_lt_of_le ht hg)
    · simp only [if_neg hct] at hte hacc hT ⊢
      have hacc' : k ≤ st.acc x t ∨ x = st.termLeader t ∧ st.termElected t = true ∧ k ≤ ↑(st.leaderLog t).length := by
        rcases hacc with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2 hct, h3⟩
      refine h_VoteOk c x t k hcand hk ht hte hsent hacc' ?_
      intro T hel hlt hle
      have hh := hT T (fun _ => hel) hlt hle
      have hne2 : ¬ st.currentTerm i = T := fun h => hne (by rw [h]; exact hel)
      rw [if_neg hne2] at hh
      exact hh

@[veil]
theorem BecomeLeader_PendOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@PendOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [PendOk, CandNoQuorum, LLEmpty, AccLe, PendLe]
  intro hr hc x t k hx hk ht hte hacc hT
  have hne : ¬ st.termElected (st.currentTerm i) = true := fun h => (Int.not_lt.mpr (h_CandNoQuorum i hr h)) hc
  by_cases hct : st.currentTerm i = t
  · exfalso
    rw [if_pos hct] at hacc
    rcases hacc with hacc | ⟨hx', _, _⟩
    · have hne' : st.termElected t = false := Bool.eq_false_iff.mpr (by rw [← hct]; exact hne)
      have h1 := h_AccLe x t
      rw [h_LLEmpty t hne'] at h1
      have h2 := Int.le_trans hacc h1
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int.lt_of_lt_of_le Int.zero_lt_one hk) h2)
    · have hp := h_PendLe x hx
      have e : st.currentTerm x = t := by rw [hx']; exact hct
      rw [e] at hp
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le ht hp)
  · simp only [if_neg hct] at hte hacc hT ⊢
    have hacc' : k ≤ st.acc x t ∨ x = st.termLeader t ∧ st.termElected t = true ∧ k ≤ ↑(st.leaderLog t).length := by
      rcases hacc with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2 hct, h3⟩
    refine h_PendOk x t k hx hk ht hte hacc' ?_
    intro T hel hlt hle
    have hh := hT T (fun _ => hel) hlt hle
    have hne2 : ¬ st.currentTerm i = T := fun h => hne (by rw [h]; exact hel)
    rw [if_neg hne2] at hh
    exact hh

@[veil]
theorem HandleAppendEntriesRequest_VoteOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [VoteOk, GrantLe]
  have h7 := has.2.2.2.2.2.2.1
  have hne1 : ∀ (a1 : SubKind) (a2 a11 : ℤ) (s d : server) (a2' : ℤ) (x c : server), th.makeMessage .AppendEntriesResponse a1 a2 0 0 false 0 0 [] 0 false a11 s d ≠ th.makeMessage .RequestVoteResponse .NoSub a2' 0 0 true 0 0 [] 0 false 0 x c := by
    intro a1 a2 a11 s d a2' x c h
    have e1 := congrArg th.mvoteGranted h
    have e2 := (((h7 .AppendEntriesResponse a1 a2 0 0).1 0 0 [] 0).1 a11 s d).2.2.2.2.2.1
    have e3 := (((h7 .RequestVoteResponse .NoSub a2' 0 0).2 0 0 [] 0).1 0 x c).2.2.2.2.2.1
    rw [e2, e3] at e1
    exact absurd e1 (by decide)
  have hne2 : ∀ (a1 : SubKind) (a2 a11 : ℤ) (s d : server) (a2' : ℤ) (x c : server), th.makeMessage .AppendEntriesResponse a1 a2 0 0 false 0 0 [] 0 true a11 s d ≠ th.makeMessage .RequestVoteResponse .NoSub a2' 0 0 true 0 0 [] 0 false 0 x c := by
    intro a1 a2 a11 s d a2' x c h
    have e1 := congrArg th.mvoteGranted h
    have e2 := (((h7 .AppendEntriesResponse a1 a2 0 0).1 0 0 [] 0).2 a11 s d).2.2.2.2.2.1
    have e3 := (((h7 .RequestVoteResponse .NoSub a2' 0 0).2 0 0 [] 0).1 0 x c).2.2.2.2.2.1
    rw [e2, e3] at e1
    exact absurd e1 (by decide)
  intro hm hty hpend
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]
    intro c x t k hcand hk ht hte hsent hacc hT
    exact h_VoteOk c x t k hcand hk ht hte (hsent (hne1 _ _ _ _ _ _ _ _)) hacc hT
  · rw [if_neg h1]
    split
    all_goals split
    all_goals
      intro c x t k hcand hk ht hte hsent hacc hT
      by_cases hdc : th.mdest m = c
      · rw [if_pos hdc] at hcand
        cases hcand
      · rw [if_neg hdc] at hcand ht hsent hT
        first
        | exact h_VoteOk c x t k hcand hk ht hte (hsent (hne1 _ _ _ _ _ _ _ _)) hacc hT
        | (rw [if_neg hdc]
           have hs := hsent (hne2 _ _ _ _ _ _ _ _)
           have hn : ¬ (th.mdest m = x ∧ th.mterm m = t) := by
             rintro ⟨e1, e2⟩
             have hg := h_GrantLe x c _ hs
             rw [← e1] at hg
             rw [← e2] at ht
             exact h1 (Int.lt_of_lt_of_le ht hg)
           rcases hacc with hacc | hacc
           · rw [if_neg hn] at hacc
             exact h_VoteOk c x t k hcand hk ht hte hs (Or.inl hacc) hT
           · exact h_VoteOk c x t k hcand hk ht hte hs (Or.inr hacc) hT)

@[veil]
theorem ClientRequest_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i v)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep, AccLe, LeaderElected, LeaderLogEq]
  have hAB : ∀ (s : List logEntry) (e : logEntry) (k : ℤ), 1 ≤ k → k ≤ ↑s.length → listNth (s ++ [e]) k = listNth s k := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := has
    exact h
  clear has
  intro hv hL x t k hk hacc hT
  have hLL := h_LeaderLogEq i hL
  have hLE := h_LeaderElected i hL
  have hAcc := h_AccLe x t
  by_cases hct : st.currentTerm i = t
  · subst hct
    simp only [↓reduceIte] at hacc hT ⊢
    rw [hLL] at hAcc
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte]
      refine ⟨?_, by intros; first | rfl | trivial⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hacc ⊢
      rcases hacc with h | ⟨_, _, h⟩ <;> omega
    · simp only [if_neg hix]
      have hacc1 : k ≤ st.acc x (st.currentTerm i) := by
        rcases hacc with h | ⟨h1, _, _⟩
        · exact h
        · exact absurd (h1.trans hLE.2).symm hix
      have hk' : k ≤ ↑(st.logs i).length := by omega
      have hpre := h_Keep x (st.currentTerm i) k hk (Or.inl hacc1) (by
        intro T hE ht hb
        obtain ⟨h1, h2⟩ := hT T hE ht hb
        refine ⟨by simpa using h1, fun j hj1 hj2 => ?_⟩
        rw [h2 j hj1 hj2, hAB _ _ j hj1 (by omega), hLL])
      refine ⟨hpre.1, fun j hj1 hj2 => ?_⟩
      rw [hpre.2 j hj1 hj2, hLL, hAB _ _ j hj1 (by omega)]
  · simp only [if_neg hct] at hacc hT ⊢
    have hpre := h_Keep x t k hk hacc hT
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte]
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hAB _ _ j hj1 (by omega)]
      exact hpre.2 j hj1 hj2
    · simp only [if_neg hix]
      exact hpre

@[veil]
theorem ProposeConfigChange_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server) (s : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ProposeConfigChange.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i s)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep, AccLe, LeaderElected, LeaderLogEq]
  have hAB : ∀ (s : List logEntry) (e : logEntry) (k : ℤ), 1 ≤ k → k ≤ ↑s.length → listNth (s ++ [e]) k = listNth s k := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ := has
    exact h
  clear has
  intro hL g2 g3 g4 g5 x t k hk hacc hT
  have hLL := h_LeaderLogEq i hL
  have hLE := h_LeaderElected i hL
  have hAcc := h_AccLe x t
  by_cases hct : st.currentTerm i = t
  · subst hct
    simp only [↓reduceIte] at hacc hT ⊢
    rw [hLL] at hAcc
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte]
      refine ⟨?_, by intros; first | rfl | trivial⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hacc ⊢
      rcases hacc with h | ⟨_, _, h⟩ <;> omega
    · simp only [if_neg hix]
      have hacc1 : k ≤ st.acc x (st.currentTerm i) := by
        rcases hacc with h | ⟨h1, _, _⟩
        · exact h
        · exact absurd (h1.trans hLE.2).symm hix
      have hk' : k ≤ ↑(st.logs i).length := by omega
      have hpre := h_Keep x (st.currentTerm i) k hk (Or.inl hacc1) (by
        intro T hE ht hb
        obtain ⟨h1, h2⟩ := hT T hE ht hb
        refine ⟨by simpa using h1, fun j hj1 hj2 => ?_⟩
        rw [h2 j hj1 hj2, hAB _ _ j hj1 (by omega), hLL])
      refine ⟨hpre.1, fun j hj1 hj2 => ?_⟩
      rw [hpre.2 j hj1 hj2, hLL, hAB _ _ j hj1 (by omega)]
  · simp only [if_neg hct] at hacc hT ⊢
    have hpre := h_Keep x t k hk hacc hT
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte]
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hAB _ _ j hj1 (by omega)]
      exact hpre.2 j hj1 hj2
    · simp only [if_neg hix]
      exact hpre

@[veil]
theorem BecomeLeader_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Keep, AccLe, LLEmpty, CandNoQuorum]
  clear has
  intro hc hq x t k hk hacc hT
  have hNE : st.termElected (st.currentTerm i) = false := by
    by_contra h
    have h' : st.termElected (st.currentTerm i) = true := by simpa using h
    have := h_CandNoQuorum i hc h'
    omega
  have hLL0 := h_LLEmpty _ hNE
  by_cases hct : st.currentTerm i = t
  · subst hct
    simp only [↓reduceIte] at hacc hT ⊢
    obtain ⟨hx, h3⟩ : x = i ∧ k ≤ ↑(st.logs i).length := by
      rcases hacc with h | ⟨h1, _, h3⟩
      · have := h_AccLe x (st.currentTerm i)
        rw [hLL0] at this
        simp at this
        omega
      · exact ⟨h1, h3⟩
    subst hx
    exact ⟨h3, fun j _ _ => by first | rfl | trivial⟩
  · have hacc' : k ≤ st.acc x t ∨ x = st.termLeader t ∧ st.termElected t = true ∧ k ≤ ↑(List.length (st.leaderLog t)) := by
      rcases hacc with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simpa [hct] using h1, h2 hct, by simpa [hct] using h3⟩
    simp only [if_neg hct]
    refine h_Keep x t k hk hacc' ?_
    intro T hE ht hb
    have hTc : ¬ st.currentTerm i = T := by
      intro h
      rw [← h] at hE
      rw [hNE] at hE
      exact absurd hE (by simp)
    have := hT T (fun _ => hE) ht (by
      by_cases hix : i = x
      · subst hix
        rw [if_pos rfl]
        rcases hb with hb | ⟨hb1, hb2⟩
        · exact Or.inl hb
        · exact absurd hc hb2
      · rw [if_neg hix]
        exact hb)
    simpa [hTc, hct] using this

@[veil]
theorem HandleRequestVoteRequest_GrantSameTerm_VoteOk (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantSameTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [VoteOk, Keep, RVReqShape, CandLogEq, OriginLogs, TermMonoLL, OriginCL, CLTermLt, LLEmpty, ELinLL, AccLe, LLTermLe]
  have h7 := has.2.2.2.2.2.2.1
  have hproj : ∀ (a2 : ℤ) (s d : server), th.mterm (th.makeMessage .RequestVoteResponse .NoSub a2 0 0 true 0 0 [] 0 false 0 s d) = a2 ∧ th.msource (th.makeMessage .RequestVoteResponse .NoSub a2 0 0 true 0 0 [] 0 false 0 s d) = s ∧ th.mdest (th.makeMessage .RequestVoteResponse .NoSub a2 0 0 true 0 0 [] 0 false 0 s d) = d := by
    intro a2 s d
    obtain ⟨_, _, e3, _, _, _, _, _, _, _, _, _, e13, e14⟩ := ((h7 .RequestVoteResponse .NoSub a2 0 0).2 0 0 [] 0).1 0 s d
    exact ⟨e3, e13, e14⟩
  intro hm hty hpend hcfg hterm hok hvote c x t k hcand hk ht hte hsent hacc hT
  by_cases hh : x = th.mdest m ∧ c = th.msource m ∧ st.currentTerm c = st.currentTerm (th.mdest m)
  · obtain ⟨rfl, rfl, hct⟩ := hh
    have hshape := h_RVReqShape m hm hty
    have hmt : th.mterm m = st.currentTerm (th.msource m) := hterm.trans hct.symm
    rw [hmt] at hshape
    rw [hshape.1, hshape.2.1] at hok
    have hlen : k ≤ ↑(st.leaderLog t).length := by
      rcases hacc with h | ⟨_, _, h⟩
      · exact Int.le_trans h (h_AccLe _ t)
      · exact h
    have ht1 : 1 ≤ t := by
      have := (h_LLTermLe t k hk hlen).1
      rw [hte] at this
      exact this
    have hKeep := h_Keep (th.mdest m) t k hk hacc (fun T' hel hlt hcase => hT T' hel hlt (by
      rcases hcase with h | ⟨h, _⟩
      · rw [hct]; exact Int.le_of_lt h
      · rw [hct]; exact Int.le_of_eq h))
    have key := upToDate_core (E := logEntry) (L := List logEntry) th.entryTerm listNth (fun l => (l.length : ℤ))
      (fun l => if 1 ≤ (l.length : ℤ) then th.entryTerm (listNth l l.length) else 0)
      st.leaderLog (fun T => st.candLog (st.termLeader T) T) (fun T => st.termElected T = true)
      (st.logs (th.mdest m)) (st.candLog (th.msource m) (st.currentTerm (th.msource m))) (st.currentTerm (th.msource m)) t k
      hk ht1 hte hKeep
      (by intro l h; rw [if_pos h])
      (by intro l h; rw [if_neg (by omega)])
      hok (h_OriginLogs (th.mdest m)) h_TermMonoLL (h_OriginCL _ _)
      (h_CLTermLt _ _)
      (fun t h => by rw [h_LLEmpty t (Bool.eq_false_iff.mpr h)]; rfl)
      (fun T j hel => ⟨Int.ofNat_le.mpr (h_ELinLL T j hel).1, (h_ELinLL T j hel).2⟩)
      (fun T hel k h1 h2 => (h_CLTermLt (st.termLeader T) T k h1 h2).2)
      hT
    rw [← h_CandLogEq (th.msource m) hcand]
    exact key
  · have hs := hsent (by
      intro heq
      apply hh
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg th.msource heq
        rw [(hproj _ _ _).2.1, (hproj _ _ _).2.1] at this
        exact this.symm
      · have := congrArg th.mdest heq
        rw [(hproj _ _ _).2.2, (hproj _ _ _).2.2] at this
        exact this.symm
      · have := congrArg th.mterm heq
        rw [(hproj _ _ _).1, (hproj _ _ _).1] at this
        exact this.symm)
    exact h_VoteOk c x t k hcand hk ht hte hs hacc hT

@[veil]
theorem HandleRequestVoteRequest_GrantHigherTerm_PendOk (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteRequest_GrantHigherTerm.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq
        value_inhabited (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@PendOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [PendOk, Keep, RVReqShape, OriginLogs, TermMonoLL, OriginCL, CLTermLt, LLEmpty, ELinLL, AccLe, LLTermLe]
  intro hm hty hpend hcfg hterm hok x t k hpx hk ht hte hacc hT
  by_cases hx : th.mdest m = x
  · subst hx
    simp only [if_pos (rfl : th.mdest m = th.mdest m)] at ht hT ⊢
    have hshape := h_RVReqShape m hm hty
    rw [hshape.1, hshape.2.1] at hok
    have hlen : k ≤ ↑(st.leaderLog t).length := by
      rcases hacc with h | ⟨_, _, h⟩
      · exact Int.le_trans h (h_AccLe _ t)
      · exact h
    have ht1 : 1 ≤ t := by
      have := (h_LLTermLe t k hk hlen).1
      rw [hte] at this
      exact this
    have hKeep := h_Keep (th.mdest m) t k hk hacc (fun T' hel hlt hcase => hT T' hel hlt (by
      rcases hcase with h | ⟨h, _⟩
      · exact Int.le_trans (Int.le_of_lt h) (Int.le_of_lt hterm)
      · rw [h]; exact Int.le_of_lt hterm))
    exact upToDate_core (E := logEntry) (L := List logEntry) th.entryTerm listNth (fun l => (l.length : ℤ))
      (fun l => if 1 ≤ (l.length : ℤ) then th.entryTerm (listNth l l.length) else 0)
      st.leaderLog (fun T => st.candLog (st.termLeader T) T) (fun T => st.termElected T = true)
      (st.logs (th.mdest m)) (st.candLog (th.msource m) (th.mterm m)) (th.mterm m) t k
      hk ht1 hte hKeep
      (by intro l h; rw [if_pos h])
      (by intro l h; rw [if_neg (by omega)])
      hok (h_OriginLogs (th.mdest m)) h_TermMonoLL (h_OriginCL _ _)
      (h_CLTermLt _ _)
      (fun t h => by rw [h_LLEmpty t (Bool.eq_false_iff.mpr h)]; rfl)
      (fun T j hel => ⟨Int.ofNat_le.mpr (h_ELinLL T j hel).1, (h_ELinLL T j hel).2⟩)
      (fun T hel k h1 h2 => (h_CLTermLt (st.termLeader T) T k h1 h2).2)
      hT
  · simp only [if_neg hx] at ht hT ⊢
    exact h_PendOk x t k (hpx hx) hk ht hte hacc hT

@[veil]
theorem CfgCloseLeader_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@OriginLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CfgEntry ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@TermMonoLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@LLTermLe ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                      message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                      commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@ELinLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                        message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                        commitRec_dec_eq commitRec_inhabited
                        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@LLBeyond ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                          message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                          commitRec_dec_eq commitRec_inhabited
                          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                          committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@CLTermLt ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                            (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                            message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                            commitRec_dec_eq commitRec_inhabited
                            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                            commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                            committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@LeaderLogEq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                              (Finset server)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                              message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                              commitRec_dec_eq commitRec_inhabited
                              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                              commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                              committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@LatestCfgEq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                (Finset server)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                logEntry_dec_eq logEntry_inhabited (List logEntry)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                                commitRec_dec_eq commitRec_inhabited
                                (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@LatestIdxEq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                  (Finset server)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                  logEntry_dec_eq logEntry_inhabited (List logEntry)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                  message_dec_eq message_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                  commitRec commitRec_dec_eq commitRec_inhabited
                                  (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                  commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                  electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@LLEmpty ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                    (Finset server)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                    message_dec_eq message_inhabited electionRec electionRec_dec_eq
                                    electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                                    (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                    commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                    electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@CfgCloseLeader ρ σ server server_dec_eq server_inhabited value value_dec_eq
                                    value_inhabited (Finset server)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                    message_dec_eq message_inhabited electionRec electionRec_dec_eq
                                    electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                                    (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                    commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                    electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [OriginLL, CfgEntry, TermMonoLL, LLTermLe, LCq, ELinLL, CLTermLt, LeaderLogEq, LatestCfgEq, LatestIdxEq, LLEmpty]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, hgr, _, _, _⟩ := has
  intro hcons hb hlead htT hk1 hkP hterm hlack hact helect
  have e := h_LeaderLogEq i hlead
  rw [h_LatestCfgEq i, h_LatestIdxEq i, ← e]
  rw [← e] at hkP
  exact rc_cfg_close_leader hmem hgr h_TermMonoLL h_CfgEntry h_OriginLL h_LLTermLe h_LCq h_ELinLL h_CLTermLt h_LLEmpty L T _ k hcons hb htT hk1 hkP hlack hact helect

@[veil]
theorem CfgCloseLack_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@OriginLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CfgEntry ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@QCCfgLast ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@QCCfgNone ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@QCCfgOrder ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                      (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                      message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                      commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@TermMonoLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                        message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                        commitRec_dec_eq commitRec_inhabited
                        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@LLTermLe ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                          message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                          commitRec_dec_eq commitRec_inhabited
                          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                          committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                            (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                            message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                            commitRec_dec_eq commitRec_inhabited
                            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                            commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                            committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@ELinLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                              (Finset server)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                              message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                              commitRec_dec_eq commitRec_inhabited
                              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                              commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                              committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@LLBeyond ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                (Finset server)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                logEntry_dec_eq logEntry_inhabited (List logEntry)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                                commitRec_dec_eq commitRec_inhabited
                                (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@CLTermLt ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                  (Finset server)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                  logEntry_dec_eq logEntry_inhabited (List logEntry)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                  message_dec_eq message_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                  commitRec commitRec_dec_eq commitRec_inhabited
                                  (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                  commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                  electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@LLEmpty ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                    (Finset server)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                    message_dec_eq message_inhabited electionRec electionRec_dec_eq
                                    electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                                    (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                    commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                    electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@CfgCloseLack ρ σ server server_dec_eq server_inhabited value value_dec_eq
                                    value_inhabited (Finset server)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                    message_dec_eq message_inhabited electionRec electionRec_dec_eq
                                    electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                                    (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                    commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                    electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [OriginLL, CfgEntry, QCProps, QCCfgLast, QCCfgNone, TermMonoLL, LLTermLe, LCq, ELinLL, CLTermLt, LLEmpty]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, hgr, _, _, _⟩ := has
  intro hcons hb hqc htT hlack hmin helect
  exact rc_cfg_close_lack hmem hgr h_TermMonoLL h_CfgEntry h_OriginLL h_LLTermLe h_QCProps h_QCCfgLast h_QCCfgNone h_LCq h_ELinLL h_CLTermLt h_LLEmpty L T t k hcons hb hqc htT hlack hmin helect

@[veil]
theorem BecomeLeader_ElecOk (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ElecOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ElecOk, Keep, VoteOk, CandVotes, CandNoQuorum, CandLogEq, ElecVoterTerm, AccLe, LLEmpty]
  intro hr hc x T t k hT1 hmem hk ht hte hacc hT
  have hne : ¬ st.termElected (st.currentTerm i) = true := fun h => (Int.not_lt.mpr (h_CandNoQuorum i hr h)) hc
  by_cases hcT : st.currentTerm i = T
  · subst hcT
    have hct : ¬ st.currentTerm i = t := fun h => Int.lt_irrefl _ (h ▸ ht)
    have c1 : ((¬ st.currentTerm i = st.currentTerm i → i = st.termLeader (st.currentTerm i)) ∧ st.currentTerm i = st.currentTerm i) := ⟨fun h => absurd rfl h, rfl⟩
    rw [if_pos c1] at hmem
    simp only [if_pos (rfl : st.currentTerm i = st.currentTerm i), ↓reduceIte] at ⊢
    simp only [if_neg hct] at hte hacc hT ⊢
    have hacc' : k ≤ st.acc x t ∨ x = st.termLeader t ∧ st.termElected t = true ∧ k ≤ ↑(st.leaderLog t).length := by
      rcases hacc with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2 hct, h3⟩
    have hT' : ∀ T2 : ℤ, st.termElected T2 = true → t < T2 → T2 < st.currentTerm i →
        k ≤ ↑(List.length (st.candLog (st.termLeader T2) T2)) ∧ ∀ (j : ℤ), 1 ≤ j → j ≤ k → listNth (st.candLog (st.termLeader T2) T2) j = listNth (st.leaderLog t) j := by
      intro T2 hel2 hlt hlt2
      have hh := hT T2 (fun _ => hel2) hlt hlt2
      have hne2 : ¬ st.currentTerm i = T2 := fun h => by rw [h] at hlt2; exact Int.lt_irrefl _ hlt2
      rw [if_neg hne2] at hh
      exact hh
    rw [h_CandLogEq i hr]
    rcases h_CandVotes i x hr hmem with hxi | hsent
    · rw [hxi] at hacc'
      exact h_Keep i t k hk hacc' (fun T' hel hlt hcase => by
        rcases hcase with h | ⟨_, h⟩
        · exact hT' T' hel hlt h
        · exact absurd hr h)
    · exact h_VoteOk i x t k hr hk ht hte hsent hacc' (fun T' hel hlt hle => by
        by_cases h : T' = st.currentTerm i
        · exact absurd (by rw [← h]; exact hel) hne
        · exact hT' T' hel hlt (Int.lt_of_le_of_ne hle h))
  · have hel : st.termElected T = true := hT1 hcT
    have c1 : ¬ ((¬ st.currentTerm i = T → i = st.termLeader T) ∧ st.currentTerm i = T) := fun h => hcT h.2
    rw [if_neg c1] at hmem
    simp only [if_neg hcT] at hmem ⊢
    by_cases hct : st.currentTerm i = t
    · exfalso
      simp only [if_pos hct] at hacc
      rcases hacc with hacc | ⟨hx, _, _⟩
      · have hne' : st.termElected t = false := Bool.eq_false_iff.mpr (by rw [← hct]; exact hne)
        have h1 := h_AccLe x t
        rw [h_LLEmpty t hne'] at h1
        have h2 := Int.le_trans hacc h1
        exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int.lt_of_lt_of_le Int.zero_lt_one hk) h2)
      · have hv := h_ElecVoterTerm x T hel hmem
        rw [hx, hct] at hv
        exact Int.lt_irrefl _ (Int.lt_of_lt_of_le ht hv)
    · simp only [if_neg hct] at hte hacc hT ⊢
      have hacc' : k ≤ st.acc x t ∨ x = st.termLeader t ∧ st.termElected t = true ∧ k ≤ ↑(st.leaderLog t).length := by
        rcases hacc with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2 hct, h3⟩
      refine h_ElecOk x T t k hel hmem hk ht hte hacc' ?_
      intro T2 hel2 hlt hlt2
      have hh := hT T2 (fun _ => hel2) hlt hlt2
      have hne2 : ¬ st.currentTerm i = T2 := fun h => hne (by rw [h]; exact hel2)
      rw [if_neg hne2] at hh
      exact hh

@[veil]
theorem HandleAppendEntriesRequest_OriginLogs (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@OriginLogs ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [OriginLogs, OriginLL, AEEntries, AEPrev, TermPos]
  intro hsent htype _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]; exact h_OriginLogs
  rw [if_neg h1]
  by_cases h2 : (¬th.mprevLogIndex m = 0 ∧ (0 < th.mprevLogIndex m → th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) → ¬(@ite ℤ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m)))) (Classical.propDecidable _) (th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m))) 0) = th.mprevLogTerm m))
  · rw [if_pos h2]; exact h_OriginLogs
  rw [if_neg h2]
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      rwa [if_pos ⟨by omega, hb⟩] at heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have key : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → ∀ k j : ℤ, 1 ≤ j → j ≤ k → k ≤ ↑NL.length → k ≤ ↑(List.length (st.leaderLog (th.entryTerm (listNth NL k)))) ∧ listNth NL j = listNth (st.leaderLog (th.entryTerm (listNth NL k))) j := by
    intro NL hN
    obtain ⟨MF0, MF1, MF2, MF3, MF4⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    intro k j hj1 hj2 hk
    by_cases hkE : k ≤ th.mprevLogIndex m + ↑(th.mentries m).length
    · rw [MF2 k (by omega) hkE, MF2 j hj1 (by omega)]
      exact h_OriginLL (th.mterm m) k j hj1 hj2 (by omega)
    · rcases MF3 with h | h
      · subst h
        exact h_OriginLogs (th.mdest m) k j hj1 hj2 hk
      · omega
  intro s k j hj1 hj2 hk
  by_cases hs : th.mdest m = s
  · rw [if_pos hs] at hk ⊢
    exact key _ (by first | rfl | (split_ifs <;> rfl)) k j hj1 hj2 hk
  · rw [if_neg hs] at hk ⊢
    exact h_OriginLogs s k j hj1 hj2 hk

@[veil]
theorem BecomeLeader_LCq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [LCq, CandNoQuorum, CandActiveQ, CandVotes, CandLogEq, CLTermLt, QCProps]
  intro hr hc t k T hqc hT hlt
  have hne : ¬ st.termElected (st.currentTerm i) = true := fun h => (Int.not_lt.mpr (h_CandNoQuorum i hr h)) hc
  by_cases hcT : st.currentTerm i = T
  · subst hcT
    have hct : ¬ st.currentTerm i = t := fun h => Int.lt_irrefl _ (h ▸ hlt)
    simp only [if_pos (rfl : st.currentTerm i = st.currentTerm i), ↓reduceIte, if_neg hct]
    rw [h_CandLogEq i hr]
    have hA : ∀ k : ℤ, 1 ≤ k → k ≤ ↑(List.length (st.logs i)) → th.entryTerm (listNth (st.logs i) k) < st.currentTerm i := by
      rw [← h_CandLogEq i hr]
      exact fun k h1 h2 => (h_CLTermLt i (st.currentTerm i) k h1 h2).2
    have hC : ∀ x, x ∈ st.votesGranted i → x = i ∨ (st.pcRole i = Candidate ∧ st.currentTerm i = st.currentTerm i ∧ st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm i) 0 0 true 0 0 [] 0 false 0 x i) = true) := by
      intro x hx
      rcases h_CandVotes i x hr hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hr, rfl, h⟩
    exact h_CandActiveQ (st.votesGranted i) i (st.currentTerm i) hA hc hC (Or.inr ⟨rfl, hr⟩) t k hqc hlt
  · have hel := hT hcT
    simp only [if_neg hcT]
    by_cases hct : st.currentTerm i = t
    · exfalso
      have := (h_QCProps t k hqc).1
      rw [← hct] at this
      exact hne this
    · simp only [if_neg hct]
      exact h_LCq t k T hqc hel hlt

@[veil]
theorem AdvanceCommitIndex_LCq (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ]
    [AdvanceCommitIndex_dec_0 :
      veil_delta%
        @HashicorpRaft_v11.AdvanceCommitIndex._veil_dec_type_0 server χ (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq) value logEntry (List logEntry) message
          electionRec commitRec commitSet electionSet χ_rep] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AdvanceCommitIndex.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
          (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub AdvanceCommitIndex_dec_0 i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [LCq, LackMinElec, CfgCloseLeader, OriginCL, CLTermLt, ElecCfgEq, QuorumClose, ElecQuorum, ElecVoterTerm, MatchLe, ElecOk, LeaderLogEq]
  intro hlead n hn1 hn2 hterm hcq hq t k T hqc hel htT
  by_cases hnew : st.currentTerm i = t ∧ n = k
  · obtain ⟨ht, hk⟩ := hnew
    subst ht
    rw [← hk]
    by_cases hn0 : 1 ≤ n
    · rw [if_pos ⟨hn0, hn2⟩] at hterm
      by_contra hc
      have hlack : n ≤ ↑(List.length (st.candLog (st.termLeader T) T)) →
          ∃ x, 1 ≤ x ∧ x ≤ n ∧ ¬listNth (st.candLog (st.termLeader T) T) x = listNth (st.leaderLog (st.currentTerm i)) x := by
        intro h
        by_contra h'
        push_neg at h'
        exact hc ⟨h, h'⟩
      obtain ⟨T1, hel1, hlt1, hlack1, hmin1⟩ := h_LackMinElec _ _ _ hel htT hlack
      have hclose := h_CfgCloseLeader (st.candLog (st.termLeader T1) T1) T1 n i
        (fun k j a b c => h_OriginCL (st.termLeader T1) T1 k j a b c)
        (fun k a b => h_CLTermLt _ T1 k a b) hlead hlt1 hn0 hn2 hterm hlack1
        (fun t2 k2 h h' => h_LCq t2 k2 T1 h hel1 h') hmin1
      have hq1 := h_ElecQuorum T1 hel1
      rw [h_ElecCfgEq T1 hel1] at hq1
      have key : ∃ x, x ∈ st.elecVotes (st.termLeader T1) T1 ∧ x ∈ cq := by
        by_cases h0 : th.latestConfigIdxIn (st.candLog (st.termLeader T1) T1) ↑(List.length (st.candLog (st.termLeader T1) T1)) = 0
        · simp only [h0, ↓reduceIte] at hclose hq1
          obtain ⟨x, hx1, hx2, -, -⟩ := h_QuorumClose _ _ _ _ hclose hq1 hq
          exact ⟨x, hx1, hx2⟩
        · simp only [h0, ↓reduceIte] at hclose hq1
          obtain ⟨x, hx1, hx2, -, -⟩ := h_QuorumClose _ _ _ _ hclose hq1 hq
          exact ⟨x, hx1, hx2⟩
      obtain ⟨x, hx1, hx2⟩ := key
      rcases hcq x hx2 with hxi | hxm
      · have := h_ElecVoterTerm x T1 hel1 hx1
        rw [hxi] at this
        omega
      · have hacc := h_MatchLe i x hlead
        have htm : th.entryTerm (listNth (st.leaderLog (st.currentTerm i)) n) = st.currentTerm i := by
          rw [h_LeaderLogEq i hlead]; exact hterm
        obtain ⟨hlen, hall⟩ := h_ElecOk x T1 (st.currentTerm i) n hel1 hx1 hn0 hlt1 htm
          (Or.inl (by omega)) hmin1
        obtain ⟨y, hy1, hy2, hy3⟩ := hlack1 hlen
        exact hy3 (hall y hy1 hy2)
    · refine ⟨by omega, fun j h1 h2 => by omega⟩
  · simp only [if_neg hnew] at hqc
    exact h_LCq t k T hqc hel htT

@[veil]
theorem Timeout_CandNoQuorum (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Timeout.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@CandNoQuorum ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CandNoQuorum, CandActiveQ, TermLeCur, TermPos, LCq, OriginLogs, OriginCL, CLTermLt, CfgCloseActive, LatestCfgEq, LatestIdxEq, ElecCfgEq, QuorumClose, ElecQuorum, ElecVoterTerm]
  intro hr hc hp s hs hel
  by_cases his : i = s
  · subst his
    simp only [if_pos (rfl : i = i), ↓reduceIte] at hel ⊢
    by_contra hq
    have hq' := Int.not_le.mp hq
    have hlt : st.currentTerm i < st.currentTerm i + 1 := Int.lt_add_of_pos_right _ Int.zero_lt_one
    have hactI := h_CandActiveQ {i} i (st.currentTerm i + 1)
      (fun k h1 h2 => Int.lt_add_one_iff.mpr (h_TermLeCur i k h1 h2)) hq'
      (fun x hx => Or.inl (Finset.mem_singleton.mp hx)) (Or.inl hlt)
    have hcl := h_CfgCloseActive (st.logs i) (st.candLog (st.termLeader (st.currentTerm i + 1)) (st.currentTerm i + 1)) (st.currentTerm i + 1)
      (h_OriginLogs i) (h_OriginCL _ _)
      (fun k h1 h2 => ⟨h_TermPos i k h1 h2, Int.lt_add_one_iff.mpr (h_TermLeCur i k h1 h2)⟩)
      (h_CLTermLt _ _)
      hactI (fun t2 k2 hq h => h_LCq t2 k2 _ hq hel h)
    obtain ⟨x, hx1, hx2, _, _⟩ := h_QuorumClose (st.latestConfig i) (st.elecCfg (st.termLeader (st.currentTerm i + 1)) (st.currentTerm i + 1)) {i} (st.elecVotes (st.termLeader (st.currentTerm i + 1)) (st.currentTerm i + 1))
      (by rw [h_LatestCfgEq i, h_LatestIdxEq i, h_ElecCfgEq (st.currentTerm i + 1) hel]; convert hcl) hq' (h_ElecQuorum _ hel)
    have hxi := Finset.mem_singleton.mp hx1
    have hv := h_ElecVoterTerm x _ hel hx2
    rw [hxi] at hv
    exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt hv)
  · rw [if_neg his] at hel ⊢
    exact h_CandNoQuorum s (hs his) hel

@[veil]
theorem CandActiveQ_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@LackMin ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CfgCloseLack ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@QuorumClose ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@QCMembers ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                      message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                      commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@VoteOk ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                        message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                        commitRec_dec_eq commitRec_inhabited
                        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                          message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                          commitRec_dec_eq commitRec_inhabited
                          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                          committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@OriginLogs ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                            (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                            message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                            commitRec_dec_eq commitRec_inhabited
                            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                            commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                            committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@TermPos ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                              (Finset server)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                              message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                              commitRec_dec_eq commitRec_inhabited
                              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                              commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                              committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@LatestCfgEq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                (Finset server)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                logEntry_dec_eq logEntry_inhabited (List logEntry)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec
                                commitRec_dec_eq commitRec_inhabited
                                (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@LatestIdxEq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                                  (Finset server)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                  logEntry_dec_eq logEntry_inhabited (List logEntry)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                  message_dec_eq message_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                  commitRec commitRec_dec_eq commitRec_inhabited
                                  (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                  commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                  electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@CandActiveQ ρ σ server server_dec_eq server_inhabited value value_dec_eq
                                  value_inhabited (Finset server)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry
                                  logEntry_dec_eq logEntry_inhabited (List logEntry)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message
                                  message_dec_eq message_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                  commitRec commitRec_dec_eq commitRec_inhabited
                                  (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet
                                  commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                                  electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [LackMin, CfgCloseLack, QuorumClose, QCMembers, QCProps, Keep, VoteOk, LCq, OriginLogs, TermPos, LatestCfgEq, LatestIdxEq]
  intro hbelowT hQq hQmem _ t2 k2 hqc ht2
  by_contra hc
  have hlack : k2 ≤ ↑(st.logs s).length →
      ∃ x, 1 ≤ x ∧ x ≤ k2 ∧ ¬listNth (st.logs s) x = listNth (st.leaderLog t2) x := by
    intro h
    by_contra h'
    push_neg at h'
    exact hc ⟨h, h'⟩
  obtain ⟨t1, k1, hqc1, ht1, hlack1, hmin1⟩ := h_LackMin _ _ _ _ hqc ht2 hlack
  have hclose := h_CfgCloseLack (st.logs s) T t1 k1
    (fun k j a b c => h_OriginLogs s k j a b c)
    (fun k a b => ⟨h_TermPos s k a b, hbelowT k a b⟩) hqc1 ht1 hlack1 hmin1
    (fun T2 h1 h2 _ => h_LCq t1 k1 T2 hqc1 h1 h2)
  rw [h_LatestCfgEq s, h_LatestIdxEq s] at hQq
  have key : ∃ x, x ∈ Q ∧ x ∈ st.commitQ t1 k1 := by
    by_cases h0 : th.latestConfigIdxIn (st.logs s) ↑(st.logs s).length = 0
    · simp only [h0, ↓reduceIte] at hclose hQq
      obtain ⟨x, hx1, hx2, -, -⟩ := h_QuorumClose _ _ _ _ hclose hQq hqc1
      exact ⟨x, hx1, hx2⟩
    · simp only [h0, ↓reduceIte] at hclose hQq
      obtain ⟨x, hx1, hx2, -, -⟩ := h_QuorumClose _ _ _ _ hclose hQq hqc1
      exact ⟨x, hx1, hx2⟩
  obtain ⟨x, hxQ, hxC⟩ := key
  obtain ⟨hel1, hk1, hkl1, htm1⟩ := h_QCProps t1 k1 hqc1
  have hante : k1 ≤ st.acc x t1 ∨ x = st.termLeader t1 ∧ st.termElected t1 = true ∧ k1 ≤ ↑(st.leaderLog t1).length := by
    rcases h_QCMembers t1 k1 x hqc1 hxC with h | h
    · exact Or.inr ⟨h, hel1, hkl1⟩
    · exact Or.inl h
  rcases hQmem x hxQ with hxs | ⟨hcand, hT, hsent⟩
  · rw [hxs] at hante
    obtain ⟨hlen, hall⟩ := h_Keep s t1 k1 hk1 hante (fun T' h1 h2 _ => h_LCq t1 k1 T' hqc1 h1 h2)
    obtain ⟨y, hy1, hy2, hy3⟩ := hlack1 hlen
    exact hy3 (hall y hy1 hy2)
  · rw [← hT] at hsent
    obtain ⟨hlen, hall⟩ := h_VoteOk s x t1 k1 hcand hk1 (by omega) htm1 hsent hante
      (fun T' h1 h2 _ => h_LCq t1 k1 T' hqc1 h1 h2)
    obtain ⟨y, hy1, hy2, hy3⟩ := hlack1 hlen
    exact hy3 (hall y hy1 hy2)

@[veil]
theorem BecomeLeader_CandNoQuorum (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BecomeLeader.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@CandNoQuorum ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CandNoQuorum, CandActiveQ, CandVotes, CandLogEq, CLTermLt, OriginLogs, CfgCloseActive, LatestCfgEq, LatestIdxEq, QuorumClose, GrantUniq, GrantCur, SelfVote]
  intro hr hc s hs hel
  by_cases hjs : i = s
  · rw [if_pos hjs] at hs
    cases hs
  · rw [if_neg hjs] at hs
    by_cases hcT : st.currentTerm i = st.currentTerm s
    · by_contra hq
      have hq' := Int.not_le.mp hq
      have hA : ∀ s' : server, st.pcRole s' = Candidate → ∀ k : ℤ, 1 ≤ k → k ≤ ↑(List.length (st.logs s')) → th.entryTerm (listNth (st.logs s') k) < st.currentTerm s' := by
        intro s' hr'
        rw [← h_CandLogEq s' hr']
        exact fun k h1 h2 => (h_CLTermLt s' (st.currentTerm s') k h1 h2).2
      have hB : ∀ s' : server, st.pcRole s' = Candidate → ∀ k : ℤ, 1 ≤ k → k ≤ ↑(List.length (st.logs s')) → 1 ≤ th.entryTerm (listNth (st.logs s') k) ∧ th.entryTerm (listNth (st.logs s') k) < st.currentTerm s' := by
        intro s' hr'
        rw [← h_CandLogEq s' hr']
        exact fun k h1 h2 => h_CLTermLt s' (st.currentTerm s') k h1 h2
      have hC : ∀ s' : server, st.pcRole s' = Candidate → ∀ x, x ∈ st.votesGranted s' → x = s' ∨ (st.pcRole s' = Candidate ∧ st.currentTerm s' = st.currentTerm s' ∧ st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm s') 0 0 true 0 0 [] 0 false 0 x s') = true) := by
        intro s' hr' x hx
        rcases h_CandVotes s' x hr' hx with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hr', rfl, h⟩
      have actS := h_CandActiveQ (st.votesGranted s) s (st.currentTerm s) (hA s hs) hq' (hC s hs) (Or.inr ⟨rfl, hs⟩)
      have actI := h_CandActiveQ (st.votesGranted i) i (st.currentTerm i) (hA i hr) hc (hC i hr) (Or.inr ⟨rfl, hr⟩)
      have hcl := h_CfgCloseActive (st.logs s) (st.logs i) (st.currentTerm s)
        (h_OriginLogs s) (h_OriginLogs i) (hB s hs)
        (fun k h1 h2 => by
          have := hB i hr k h1 h2
          rw [hcT] at this
          exact this)
        actS (fun t2 k2 hq0 h => actI t2 k2 hq0 (by rw [hcT]; exact h))
      obtain ⟨x, hx1, hx2, _, _⟩ := h_QuorumClose (st.latestConfig s) (st.latestConfig i) (st.votesGranted s) (st.votesGranted i)
        (by rw [h_LatestCfgEq s, h_LatestCfgEq i, h_LatestIdxEq s, h_LatestIdxEq i]; convert hcl) hq' hc
      have hnfs : st.pcRole s ≠ Follower := fun h => by rw [hs] at h; cases h
      have hnfi : st.pcRole i ≠ Follower := fun h => by rw [hr] at h; cases h
      exact twoCands_false (fun y c => st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm s) 0 0 true 0 0 [] 0 false 0 y c) = true)
        s i x (fun h => hjs h.symm)
        (by
          rcases h_CandVotes s x hs hx1 with h | h
          · exact Or.inl h
          · exact Or.inr h)
        (by
          rcases h_CandVotes i x hr hx2 with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [← hcT]; exact h))
        (fun y c1 c2 g1 g2 => h_GrantUniq y c1 c2 (st.currentTerm s) g1 g2)
        (fun c g => ((h_SelfVote s hnfs).2).symm.trans (h_GrantCur s c g).2)
        (fun c g => by
          have g' : st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm i) 0 0 true 0 0 [] 0 false 0 i c) = true := by
            rw [hcT]; exact g
          exact ((h_SelfVote i hnfi).2).symm.trans (h_GrantCur i c g').2)
    · exact h_CandNoQuorum s hs (hel hcT)

@[veil]
theorem HandleRequestVoteResponse_CandNoQuorum (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleRequestVoteResponse.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CandNoQuorum ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CandNoQuorum, CandActiveQ, CandVotes, CandLogEq, CLTermLt, LCq, OriginLogs, OriginCL, CfgCloseActive, LatestCfgEq, LatestIdxEq, ElecCfgEq, QuorumClose, ElecQuorum, ElecVotesOk, ElecNotCand, GrantUniq, LeaderNoGrant, SelfVote, GrantCur, RVRespShape]
  intro hm hty hr
  by_cases h1 : st.currentTerm (th.mdest m) < th.mterm m
  · rw [if_pos h1]
    intro s hs hel
    by_cases hds : th.mdest m = s
    · rw [if_pos hds] at hs
      cases hs
    · rw [if_neg hds] at hs hel
      exact h_CandNoQuorum s hs hel
  · rw [if_neg h1]
    by_cases h2 : th.mterm m = st.currentTerm (th.mdest m) ∧ th.mvoteGranted m = true
    · rw [if_pos h2]
      intro s hs hel
      by_cases hds : th.mdest m = s
      · subst hds
        simp only [if_pos (rfl : th.mdest m = th.mdest m)]
        by_contra hq
        have hq' := Int.not_le.mp hq
        have hdne : st.termLeader (st.currentTerm (th.mdest m)) ≠ th.mdest m := fun h =>
          h_ElecNotCand _ hel (by rw [h]) (by rw [h]; exact hs)
        have hshape := h_RVRespShape m hm hty h2.2
        have hgrant : st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm (th.mdest m)) 0 0 true 0 0 [] 0 false 0 (th.msource m) (th.mdest m)) = true := by
          rw [← h2.1, ← hshape]
          exact hm
        have hA : ∀ k : ℤ, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) < st.currentTerm (th.mdest m) := by
          rw [← h_CandLogEq _ hs]
          exact fun k h1 h2 => (h_CLTermLt _ (st.currentTerm (th.mdest m)) k h1 h2).2
        have hB : ∀ k : ℤ, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → 1 ≤ th.entryTerm (listNth (st.logs (th.mdest m)) k) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) k) < st.currentTerm (th.mdest m) := by
          rw [← h_CandLogEq _ hs]
          exact fun k h1 h2 => h_CLTermLt _ (st.currentTerm (th.mdest m)) k h1 h2
        have hC : ∀ x, x ∈ insert (th.msource m) (st.votesGranted (th.mdest m)) → x = th.mdest m ∨ (st.pcRole (th.mdest m) = Candidate ∧ st.currentTerm (th.mdest m) = st.currentTerm (th.mdest m) ∧ st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm (th.mdest m)) 0 0 true 0 0 [] 0 false 0 x (th.mdest m)) = true) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with h | h
          · rw [h]
            exact Or.inr ⟨hs, rfl, hgrant⟩
          · rcases h_CandVotes _ x hs h with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨hs, rfl, h'⟩
        have actI := h_CandActiveQ (insert (th.msource m) (st.votesGranted (th.mdest m))) (th.mdest m) (st.currentTerm (th.mdest m)) hA hq' hC (Or.inr ⟨rfl, hs⟩)
        have hcl := h_CfgCloseActive (st.logs (th.mdest m)) (st.candLog (st.termLeader (st.currentTerm (th.mdest m))) (st.currentTerm (th.mdest m))) (st.currentTerm (th.mdest m))
          (h_OriginLogs _) (h_OriginCL _ _) hB (h_CLTermLt _ _)
          actI (fun t2 k2 hq0 h => h_LCq t2 k2 _ hq0 hel h)
        obtain ⟨x, hx1, hx2, _, _⟩ := h_QuorumClose (st.latestConfig (th.mdest m)) (st.elecCfg (st.termLeader (st.currentTerm (th.mdest m))) (st.currentTerm (th.mdest m))) (insert (th.msource m) (st.votesGranted (th.mdest m))) (st.elecVotes (st.termLeader (st.currentTerm (th.mdest m))) (st.currentTerm (th.mdest m)))
          (by rw [h_LatestCfgEq _, h_LatestIdxEq _, h_ElecCfgEq (st.currentTerm (th.mdest m)) hel]; convert hcl) hq' (h_ElecQuorum _ hel)
        have hnf : st.pcRole (th.mdest m) ≠ Follower := fun h => by rw [hs] at h; cases h
        exact twoCands_false (fun y c => st.sent (th.makeMessage RequestVoteResponse NoSub (st.currentTerm (th.mdest m)) 0 0 true 0 0 [] 0 false 0 y c) = true)
          (th.mdest m) (st.termLeader (st.currentTerm (th.mdest m))) x (fun h => hdne h.symm)
          (by
            rcases hC x hx1 with h | h
            · exact Or.inl h
            · exact Or.inr h.2.2)
          (h_ElecVotesOk _ x hel hx2)
          (fun y c1 c2 g1 g2 => h_GrantUniq y c1 c2 (st.currentTerm (th.mdest m)) g1 g2)
          (fun c g => ((h_SelfVote _ hnf).2).symm.trans (h_GrantCur _ c g).2)
          (fun c g => (h_LeaderNoGrant _ c hel g).symm)
      · rw [if_neg hds]
        exact h_CandNoQuorum s hs hel
    · rw [if_neg h2]
      exact h_CandNoQuorum

@[veil]
theorem HandleAppendEntriesRequest_CommitLeLen (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CommitLeLen ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CommitLeLen, CIRed, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, AETerm, LCq, ELinLL, QCProps, MinLaw, NDServer]
  intro hsent htype _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]; exact h_CommitLeLen
  rw [if_neg h1]
  by_cases h2 : (¬th.mprevLogIndex m = 0 ∧ (0 < th.mprevLogIndex m → th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) → ¬(@ite ℤ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m)))) (Classical.propDecidable _) (th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m))) 0) = th.mprevLogTerm m))
  · rw [if_pos h2]; exact h_CommitLeLen
  rw [if_neg h2]
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      rwa [if_pos ⟨by omega, hb⟩] at heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have hel : st.termElected (th.mterm m) = true := (h_AETerm m hsent htype).1
  have inLT : ∀ (t k c : ℤ) (L : List logEntry), (↑(Finset.card (st.commitCfg t k)) : ℤ) < ↑(st.commitQ t k ∩ st.commitCfg t k).card * 2 → t ≤ th.mterm m → c ≤ k → (∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog t) j) → c ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ ∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog (th.mterm m)) j := by
    intro t k c L hq htT hck hL
    have hqp := h_QCProps t k hq
    rcases lt_or_eq_of_le htT with hlt | heq
    · have hlc := h_LCq t k (th.mterm m) hq hel hlt
      have hel2 := (h_ELinLL (th.mterm m) 1 hel).1
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hL j hj1 hj2, ← (hlc.2 j hj1 (by omega)), (h_ELinLL (th.mterm m) j hel).2 hj1 (by omega)]
    · subst heq
      exact ⟨by omega, hL⟩
  have key : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → st.commitIndex (th.mdest m) ≤ (↑NL.length : ℤ) := by
    intro NL hN
    obtain ⟨MF0, MF1, MF2, MF3, MF4⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    by_cases hc1 : (1 : ℤ) ≤ st.commitIndex (th.mdest m)
    · obtain ⟨t, k, hq, htc, hck, hL⟩ := h_CIRed (th.mdest m) hc1
      have hin := inLT t k _ _ hq (by omega) hck hL
      exact (MF4 _ (h_CommitLeLen _) hin.1 hin.2).1
    · exact le_trans (Int.lt_add_one_iff.mp (Int.not_le.mp hc1)) (Int.natCast_nonneg _)
  intro s
  by_cases hs : th.mdest m = s
  · rw [if_pos hs, if_pos hs]
    by_cases hc : st.commitIndex (th.mdest m) < th.mcommitIndex m
    · rw [if_pos hc]
      exact (h_MinLaw _ _).2.1
    · rw [if_neg hc]
      exact key _ (by first | rfl | (split_ifs <;> rfl))
  · rw [if_neg hs, if_neg hs]
    exact h_CommitLeLen s

@[veil]
theorem CommittedEntriesPreserved_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@CEPpt ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CommittedEntriesPreserved ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
            (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [CEPpt]
  intro hc
  exact sp_prefix _ _ (h_CEPpt c 0 hc).1 (fun j h1 h2 => (h_CEPpt c j hc).2 h1 h2)

@[veil]
theorem LackMin_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@ElecTermLe ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@LackMin ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [QCProps, ElecTermLe]
  intro hqc htT hlack
  obtain ⟨t1, k1, h1, h2, h3, h4⟩ := sp_lex_min
    (fun t k => ((st.commitCfg t k).card : ℤ) < ((st.commitQ t k ∩ st.commitCfg t k).card : ℤ) * 2)
    (fun t k => k ≤ (L.length : ℤ) ∧ ∀ j2 : ℤ, 1 ≤ j2 → j2 ≤ k → listNth L j2 = listNth (st.leaderLog t) j2)
    (fun t k h => ⟨(h_ElecTermLe t (h_QCProps t k h).1).1, (h_QCProps t k h).2.1⟩)
    T t k hqc htT ((sp_lack_iff _ _ _).2 hlack)
  exact ⟨t1, k1, h1, h2, (sp_lack_iff _ _ _).1 h3, h4⟩

@[veil]
theorem LogMatching_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@OriginLogs ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@MinLaw ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@LogMatching ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [OriginLogs, MinLaw]
  intro hk1 hkm hterm
  obtain ⟨m1, m2, -⟩ := h_MinLaw ((st.logs a).length : ℤ) ((st.logs b).length : ℤ)
  have ha : k ≤ ((st.logs a).length : ℤ) := by omega
  have hb : k ≤ ((st.logs b).length : ℤ) := by omega
  rw [if_pos (And.intro hk1 ha), if_pos (And.intro hk1 hb)] at hterm
  apply sp_sub_agree
  intro j hj1 hj2
  rw [(h_OriginLogs a k j hj1 hj2 ha).2, (h_OriginLogs b k j hj1 hj2 hb).2, hterm]

@[veil]
theorem LackMinElec_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@LackMinElec ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hel htT hlack
  obtain ⟨T1, h1, ⟨hel1, hH1⟩, hmin⟩ := sp_min_above
    (fun T => st.termElected T = true ∧ ¬ (k ≤ ((st.candLog (st.termLeader T) T).length : ℤ) ∧ ∀ j2 : ℤ, 1 ≤ j2 → j2 ≤ k → listNth (st.candLog (st.termLeader T) T) j2 = listNth (st.leaderLog t) j2))
    t T htT ⟨hel, (sp_lack_iff _ _ _).2 hlack⟩
  refine ⟨T1, hel1, h1, (sp_lack_iff _ _ _).1 hH1, fun T2 he2 h2 h3 => ?_⟩
  by_contra hc
  exact hmin T2 h2 h3 ⟨he2, hc⟩

@[veil]
theorem LeaderCompleteness_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@CommitRed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@ElecRec ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@LeaderCompleteness ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                  (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [CommitRed, LCq, ElecRec]
  intro hc e he hlt
  obtain ⟨t, k, hqc, htc, hlen, hag⟩ := h_CommitRed c hc
  obtain ⟨hel, hsrv, hent⟩ := h_ElecRec e he
  obtain ⟨hk, hpre⟩ := h_LCq t k (th.eterm e) hqc hel (by omega)
  rw [hent, hsrv]
  apply sp_prefix
  · omega
  · intro j h1 h2
    rw [hag j h1 h2, hpre j h1 (by omega)]

@[veil]
theorem StateMachineSafety_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
          electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
          (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
          (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
          commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub th) →
        (@CommitRed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
            logEntry_inhabited (List logEntry)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
            electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
            (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
            (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
            commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@CommitInLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
              logEntry_inhabited (List logEntry)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
              electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
              (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
              (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
              commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@LCq ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                logEntry_inhabited (List logEntry)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@ELinLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                  message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                  commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                  (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                  commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@QCProps ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                    message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                    commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                    (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                    commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ElecTermLe ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                      (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                      message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                      commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@StateMachineSafety ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
                      (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq
                      message_inhabited electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq
                      commitRec_inhabited (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
                      (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [CommitRed, LCq, ELinLL, QCProps]
  intro ha b hb
  obtain ⟨t1, k1, hq1, -, hl1, hg1⟩ := h_CommitRed a ha
  obtain ⟨t2, k2, hq2, -, hl2, hg2⟩ := h_CommitRed b hb
  rcases lt_trichotomy t1 t2 with h | h | h
  · obtain ⟨hel2, -⟩ := h_QCProps t2 k2 hq2
    obtain ⟨hk, hpre⟩ := h_LCq t1 k1 t2 hq1 hel2 h
    apply sp_prefix_cmp _ _ (st.leaderLog t2)
    · intro j h1 h2
      rw [hg1 j h1 h2, ← hpre j h1 (by omega), (h_ELinLL t2 j hel2).2 h1 (by omega)]
    · exact hg2
  · subst h
    exact sp_prefix_cmp _ _ _ hg1 hg2
  · obtain ⟨hel1, -⟩ := h_QCProps t1 k1 hq1
    obtain ⟨hk, hpre⟩ := h_LCq t2 k2 t1 hq2 hel1 h
    apply sp_prefix_cmp _ _ (st.leaderLog t1)
    · exact hg1
    · intro j h1 h2
      rw [hg2 j h1 h2, ← hpre j h1 (by omega), (h_ELinLL t1 j hel1).2 h1 (by omega)]

@[veil]
theorem HandleAppendEntriesRequest_CIRed (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CIRed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CIRed, CommitLeLen, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, AETerm, LCq, ELinLL, QCProps, MinLaw, AECommit, AECommitRed]
  intro hsent htype _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]; exact h_CIRed
  rw [if_neg h1]
  by_cases h2 : (¬th.mprevLogIndex m = 0 ∧ (0 < th.mprevLogIndex m → th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) → ¬(@ite ℤ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m)))) (Classical.propDecidable _) (th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m))) 0) = th.mprevLogTerm m))
  · rw [if_pos h2]
    intro s hs
    obtain ⟨t, k, hq, htc, hck, hL⟩ := h_CIRed s hs
    refine ⟨t, k, hq, ?_, hck, hL⟩
    by_cases hd : th.mdest m = s
    · rw [if_pos hd]; subst hd; omega
    · rw [if_neg hd]; exact htc
  rw [if_neg h2]
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      rwa [if_pos ⟨by omega, hb⟩] at heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have hel : st.termElected (th.mterm m) = true := (h_AETerm m hsent htype).1
  have inLT : ∀ (t k c : ℤ) (L : List logEntry), (↑(Finset.card (st.commitCfg t k)) : ℤ) < ↑(st.commitQ t k ∩ st.commitCfg t k).card * 2 → t ≤ th.mterm m → c ≤ k → (∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog t) j) → c ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ ∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog (th.mterm m)) j := by
    intro t k c L hq htT hck hL
    have hqp := h_QCProps t k hq
    rcases lt_or_eq_of_le htT with hlt | heq
    · have hlc := h_LCq t k (th.mterm m) hq hel hlt
      have hel2 := (h_ELinLL (th.mterm m) 1 hel).1
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hL j hj1 hj2, ← (hlc.2 j hj1 (by omega)), (h_ELinLL (th.mterm m) j hel).2 hj1 (by omega)]
    · subst heq
      exact ⟨by omega, hL⟩
  have keyA : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → ∀ j : ℤ, 1 ≤ j → j ≤ st.commitIndex (th.mdest m) → listNth NL j = listNth (st.logs (th.mdest m)) j := by
    intro NL hN j hj1 hj2
    obtain ⟨MF0, MF1, MF2, MF3, MF4⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    have hc1 : (1 : ℤ) ≤ st.commitIndex (th.mdest m) := le_trans hj1 hj2
    obtain ⟨t, k, hq, htc, hck, hL⟩ := h_CIRed (th.mdest m) hc1
    have hin := inLT t k _ _ hq (by omega) hck hL
    have h4 := MF4 _ (h_CommitLeLen _) hin.1 hin.2
    rw [h4.2 j hj1 hj2, hin.2 j hj1 hj2]
  have keyB : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → ∀ j : ℤ, 1 ≤ j → j ≤ th.mprevLogIndex m + ↑(th.mentries m).length → listNth NL j = listNth (st.leaderLog (th.mterm m)) j := by
    intro NL hN
    exact (merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN).2.2.1
  have hAEC : th.mcommitIndex m ≤ th.mprevLogIndex m + ↑(th.mentries m).length := by
    rcases h_AECommit m hsent htype with h | ⟨ha, hb⟩
    · exact h
    · exfalso
      rcases hlog with h' | ⟨_, hb', hc'⟩
      · omega
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb'
        omega
  intro s hci
  by_cases hs : th.mdest m = s
  · simp only [if_pos hs] at hci ⊢
    by_cases hc : st.commitIndex (th.mdest m) < th.mcommitIndex m
    · simp only [if_pos hc] at hci ⊢
      have hmci : 1 ≤ th.mcommitIndex m := le_trans hci (h_MinLaw _ _).1
      obtain ⟨t, k, hq, htT, hmk, hLL⟩ := h_AECommitRed m hsent htype hmci
      refine ⟨t, k, hq, htT, le_trans (h_MinLaw _ _).1 hmk, fun j hj1 hj2 => ?_⟩
      have hj3 : j ≤ th.mcommitIndex m := le_trans hj2 (h_MinLaw _ _).1
      refine (keyB _ ?_ j hj1 (by omega)).trans ?_
      · first | rfl | (split_ifs <;> rfl)
      · exact hLL j hj1 hj3
    · simp only [if_neg hc] at hci ⊢
      obtain ⟨t, k, hq, htc, hck, hL⟩ := h_CIRed _ hci
      refine ⟨t, k, hq, by omega, hck, fun j hj1 hj2 => ?_⟩
      refine (keyA _ ?_ j hj1 hj2).trans ?_
      · first | rfl | (split_ifs <;> rfl)
      · exact hL j hj1 hj2
  · simp only [if_neg hs] at hci ⊢
    exact h_CIRed s hci

@[veil]
theorem HandleAppendEntriesRequest_Keep (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Keep ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [Keep, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, AETerm, ELinLL, MaxLaw, AccLe, AccTermLe, ElecTermLe]
  intro hsent htype hpend
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]; exact h_Keep
  rw [if_neg h1]
  have hmap : ∀ T : ℤ, (T < st.currentTerm (th.mdest m) ∨ T = st.currentTerm (th.mdest m) ∧ ¬st.pcRole (th.mdest m) = Candidate) → (T < th.mterm m ∨ T = th.mterm m ∧ ¬Follower = Candidate) := by
    intro T hcase
    have hle : T ≤ th.mterm m := by
      rcases hcase with h | ⟨h, _⟩
      · exact Int.le_trans (Int.le_of_lt h) (Int.not_lt.mp h1)
      · exact Int.le_trans (Int.le_of_eq h) (Int.not_lt.mp h1)
    rcases Int.lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, fun e => by cases e⟩
  by_cases h2 : (¬th.mprevLogIndex m = 0 ∧ (0 < th.mprevLogIndex m → th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) → ¬(@ite ℤ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m)))) (Classical.propDecidable _) (th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m))) 0) = th.mprevLogTerm m))
  · rw [if_pos h2]
    intro x t k hk hacc hT
    by_cases hx : th.mdest m = x
    · subst hx
      simp only [if_pos (rfl : th.mdest m = th.mdest m), ↓reduceIte] at hT
      exact h_Keep _ t k hk hacc (fun T hel hlt hcase => hT T hel hlt (hmap T hcase))
    · simp only [if_neg hx] at hT
      exact h_Keep x t k hk hacc hT
  rw [if_neg h2]
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      rwa [if_pos ⟨by omega, hb⟩] at heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have hel : st.termElected (th.mterm m) = true := (h_AETerm m hsent htype).1
  intro x t k hk hacc hT
  by_cases hx : th.mdest m = x
  · subst hx
    simp only [if_pos (rfl : th.mdest m = th.mdest m), ↓reduceIte] at hT ⊢
    have hT' : ∀ T : ℤ, st.termElected T = true → t < T → (T < st.currentTerm (th.mdest m) ∨ T = st.currentTerm (th.mdest m) ∧ ¬st.pcRole (th.mdest m) = Candidate) → k ≤ ↑(List.length (st.candLog (st.termLeader T) T)) ∧ ∀ (j : ℤ), 1 ≤ j → j ≤ k → listNth (st.candLog (st.termLeader T) T) j = listNth (st.leaderLog t) j := fun T hel hlt hcase => hT T hel hlt (hmap T hcase)
    have key : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → k ≤ ↑NL.length ∧ ∀ j : ℤ, 1 ≤ j → j ≤ k → listNth NL j = listNth (st.leaderLog t) j := by
      intro NL hN
      obtain ⟨MF0, MF1, MF2, MF3, MF4⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
      by_cases htT : th.mterm m = t
      · rw [if_pos (⟨rfl, htT⟩ : th.mdest m = th.mdest m ∧ th.mterm m = t)] at hacc
        subst htT
        by_cases hnew : k ≤ th.mprevLogIndex m + ↑(th.mentries m).length
        · exact ⟨Int.le_trans hnew MF1, fun j h1 h2 => MF2 j h1 (Int.le_trans h2 hnew)⟩
        · have hacc' : k ≤ st.acc (th.mdest m) (th.mterm m) ∨ th.mdest m = st.termLeader (th.mterm m) ∧ st.termElected (th.mterm m) = true ∧ k ≤ ↑(List.length (st.leaderLog (th.mterm m))) := by
            rcases hacc with h | h
            · rcases (h_MaxLaw (st.acc (th.mdest m) (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length)).2.2 with e | e
              · rw [e] at h; exact Or.inl h
              · rw [e] at h; exact absurd h hnew
            · exact Or.inr h
          have hkLT : k ≤ ↑(List.length (st.leaderLog (th.mterm m))) := by
            rcases hacc' with h | ⟨_, _, h⟩
            · exact Int.le_trans h (h_AccLe _ _)
            · exact h
          have hold := h_Keep (th.mdest m) (th.mterm m) k hk hacc' hT'
          exact MF4 k hold.1 hkLT hold.2
      · rw [if_neg (fun h => htT h.2)] at hacc
        rcases Int.lt_trichotomy t (th.mterm m) with hlt | heq | hgt
        · have hEL := hT (th.mterm m) hel hlt (Or.inr ⟨rfl, fun e => by cases e⟩)
          have hELL := h_ELinLL (th.mterm m) 1 hel
          have hkLT : k ≤ ↑(List.length (st.leaderLog (th.mterm m))) := Int.le_trans hEL.1 (Int.ofNat_le.mpr hELL.1)
          have hag : ∀ j : ℤ, 1 ≤ j → j ≤ k → listNth (st.leaderLog t) j = listNth (st.leaderLog (th.mterm m)) j := fun j h1 h2 =>
            (hEL.2 j h1 h2).symm.trans ((h_ELinLL (th.mterm m) j hel).2 h1 (Int.le_trans h2 hEL.1))
          have hold := h_Keep (th.mdest m) t k hk hacc hT'
          have r := MF4 k hold.1 hkLT (fun j h1 h2 => (hold.2 j h1 h2).trans (hag j h1 h2))
          exact ⟨r.1, fun j h1 h2 => (r.2 j h1 h2).trans (hag j h1 h2).symm⟩
        · exact absurd heq.symm htT
        · exfalso
          have hle : st.currentTerm (th.mdest m) ≤ th.mterm m := Int.not_lt.mp h1
          rcases hacc with h | ⟨hx', hel', _⟩
          · have hpos : 0 < st.acc (th.mdest m) t := Int.lt_of_lt_of_le (Int.lt_of_lt_of_le Int.zero_lt_one hk) h
            have h3 := h_AccTermLe _ t hpos
            exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hgt (Int.le_trans h3 hle))
          · have h3 := (h_ElecTermLe t hel').2
            rw [← hx'] at h3
            exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hgt (Int.le_trans h3 hle))
    exact key _ (by first | rfl | (split_ifs <;> rfl))
  · have hn : ¬ (th.mdest m = x ∧ th.mterm m = t) := fun h => hx h.1
    simp only [if_neg hx, if_neg hn] at hacc hT ⊢
    exact h_Keep x t k hk hacc hT

@[veil]
theorem HandleAppendEntriesRequest_CEPpt (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry]
    [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CEPpt ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CEPpt, CommitRed, CommitTermLe, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, AETerm, LCq, ELinLL, QCProps, MinLaw]
  intro hsent htype _
  obtain ⟨-, hcins, -, -, -, -, -, -, -, -, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  by_cases h1 : th.mterm m < st.currentTerm (th.mdest m)
  · rw [if_pos h1]; exact h_CEPpt
  rw [if_neg h1]
  by_cases h2 : (¬th.mprevLogIndex m = 0 ∧ (0 < th.mprevLogIndex m → th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) → ¬(@ite ℤ (1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m)))) (Classical.propDecidable _) (th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m))) 0) = th.mprevLogTerm m))
  · rw [if_pos h2]; exact h_CEPpt
  rw [if_neg h2]
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      rwa [if_pos ⟨by omega, hb⟩] at heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have hel : st.termElected (th.mterm m) = true := (h_AETerm m hsent htype).1
  have inLT : ∀ (t k c : ℤ) (L : List logEntry), (↑(Finset.card (st.commitCfg t k)) : ℤ) < ↑(st.commitQ t k ∩ st.commitCfg t k).card * 2 → t ≤ th.mterm m → c ≤ k → (∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog t) j) → c ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ ∀ j : ℤ, 1 ≤ j → j ≤ c → listNth L j = listNth (st.leaderLog (th.mterm m)) j := by
    intro t k c L hq htT hck hL
    have hqp := h_QCProps t k hq
    rcases lt_or_eq_of_le htT with hlt | heq
    · have hlc := h_LCq t k (th.mterm m) hq hel hlt
      have hel2 := (h_ELinLL (th.mterm m) 1 hel).1
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      rw [hL j hj1 hj2, ← (hlc.2 j hj1 (by omega)), (h_ELinLL (th.mterm m) j hel).2 hj1 (by omega)]
    · subst heq
      exact ⟨by omega, hL⟩
  have keyOld : ∀ NL : List logEntry, NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) → ∀ (c : commitRec) (j : ℤ), FinSet.mem c st.commits = true → th.cserver c = th.mdest m → (th.centries c).length ≤ NL.length ∧ (1 ≤ j → j ≤ ↑(th.centries c).length → listNth (th.centries c) j = listNth NL j) := by
    intro NL hN c j hmem hsc
    obtain ⟨MF0, MF1, MF2, MF3, MF4⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    have hce := (h_CEPpt c 1 hmem).1
    obtain ⟨t, k, hq, htc, hlk, hL⟩ := h_CommitRed c hmem
    have hct := (h_CommitTermLe c hmem).2
    rw [hsc] at hce hct
    have hin := inLT t k _ _ hq (by omega) hlk hL
    have hagr : ∀ j : ℤ, 1 ≤ j → j ≤ ↑(th.centries c).length → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
      intro j hj1 hj2
      have := (h_CEPpt c j hmem).2 hj1 hj2
      rw [hsc] at this
      rw [← this]
      exact hin.2 j hj1 hj2
    have h4 := MF4 _ (by omega) hin.1 hagr
    refine ⟨by omega, fun hj1 hj2 => ?_⟩
    rw [hin.2 j hj1 hj2, h4.2 j hj1 hj2]
  have newC : ∀ (L : List logEntry) (nc j : ℤ), nc ≤ ↑L.length → (listSubSeq L 1 nc).length ≤ L.length ∧ (1 ≤ j → j ≤ ↑(listSubSeq L 1 nc).length → listNth (listSubSeq L 1 nc) j = listNth L j) := by
    intro L nc j hnc
    have hl := mf_len_sub L 1 nc
    refine ⟨by omega, fun hj1 hj2 => ?_⟩
    rw [mf_nth_sub L 1 nc j hj1 (by omega)]
    congr 1
    omega
  have iteI : ∀ {C A B : Prop} [Decidable C], (C → A) → (¬C → B) → (if C then A else B) := by
    intro C A B _ ha hb
    by_cases h : C
    · rw [if_pos h]; exact ha h
    · rw [if_neg h]; exact hb h
  by_cases hc : st.commitIndex (th.mdest m) < th.mcommitIndex m
  · simp only [if_pos hc]
    apply iteI
    · intro _ c j hmem
      rcases (hcins _ _ _).mp hmem with heq | hold
      · subst heq
        rw [(hcr _ _ _).1, (hcr _ _ _).2.2, if_pos (rfl : th.mdest m = th.mdest m)]
        exact newC _ _ j (h_MinLaw _ _).2.1
      · by_cases hd : th.mdest m = th.cserver c
        · simp only [if_pos hd]
          exact keyOld _ (by first | rfl | (split_ifs <;> rfl)) c j hold hd.symm
        · simp only [if_neg hd]
          exact h_CEPpt c j hold
    · intro _ c j hmem
      by_cases hd : th.mdest m = th.cserver c
      · simp only [if_pos hd]
        exact keyOld _ (by first | rfl | (split_ifs <;> rfl)) c j hmem hd.symm
      · simp only [if_neg hd]
        exact h_CEPpt c j hmem
  · simp only [if_neg hc]
    rw [if_neg (lt_irrefl _)]
    intro c j hmem
    by_cases hd : th.mdest m = th.cserver c
    · simp only [if_pos hd]
      exact keyOld _ (by first | rfl | (split_ifs <;> rfl)) c j hmem hd.symm
    · simp only [if_neg hd]
      exact h_CEPpt c j hmem

@[veil]
theorem HandleAppendEntriesRequest_CommitInLL (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CommitInLL ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CommitInLL, AECommit, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, MinLaw, NDServer]
  intro hsent htype _
  obtain ⟨-, hins, -, -, -, -, -, -, -, -, hmc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  have sp_ite : ∀ {c : Prop} [Decidable c] {A B : Prop}, (c → A) → (¬c → B) → (if c then A else B) := by
    intro c _ A B ha hb
    by_cases h : c
    · rw [if_pos h]; exact ha h
    · rw [if_neg h]; exact hb h
  apply sp_ite
  · intro _; exact h_CommitInLL
  intro h1
  apply sp_ite
  · intro _; exact h_CommitInLL
  intro h2
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      have hcond : 1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) := ⟨by omega, hb⟩
      simpa [hcond] using heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have key : ∀ (ci : ℤ), 0 ≤ ci → ∀ (NL : List logEntry) (nc : ℤ) (S : List logEntry), S = listSubSeq NL 1 nc →
      NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) →
      nc = (if ci < th.mcommitIndex m then minI (th.mcommitIndex m) (↑NL.length : ℤ) else ci) →
      ci < nc →
      (↑S.length : ℤ) = nc ∧ (1 : ℤ) ≤ nc ∧ nc ≤ th.mcommitIndex m ∧ nc ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧
      ∀ j : ℤ, 1 ≤ j → j ≤ nc → listNth S j = listNth (st.leaderLog (th.mterm m)) j := by
    intro ci hci NL nc S hS hN hnc h3
    obtain ⟨MF0, MF1, MF2, -, -⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    by_cases hcm : ci < th.mcommitIndex m
    · rw [if_pos hcm] at hnc
      obtain ⟨mn1, mn2, -⟩ := h_MinLaw (th.mcommitIndex m) (↑NL.length : ℤ)
      have hAE : th.mcommitIndex m ≤ th.mprevLogIndex m + ↑(th.mentries m).length := by
        rcases h_AECommit m hsent htype with h | ⟨ha, hb⟩
        · exact h
        · exfalso
          rcases hlog with h0 | ⟨_, hb2, hc2⟩
          · omega
          · have : 1 ≤ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) :=
              h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb2
            omega
      have hlen : (↑S.length : ℤ) = nc := by rw [hS, mf_len_sub]; omega
      refine ⟨hlen, by omega, by omega, by omega, fun j h1 h2 => ?_⟩
      rw [hS, mf_nth_sub _ _ _ j h1 (by omega), show (1 : ℤ) + j - 1 = j by omega]
      exact MF2 j h1 (by omega)
    · rw [if_neg hcm] at hnc; omega
  apply sp_ite
  · intro h3 c j hc
    rw [hins] at hc
    rcases hc with hceq | hc
    · have hce := congrArg th.centries hceq
      rw [(hmc _ _ _).2.2] at hce
      have hct : th.cterm c = th.mterm m := by rw [hceq]; exact (hmc _ _ _).2.1
      obtain ⟨e1, e2, e3, e4, e5⟩ := key _ (h_NDServer (th.mdest m)).2.1 _ _ _ hce (by first | rfl | (split_ifs <;> rfl)) (by first | rfl | (split_ifs <;> rfl)) h3
      rw [hct]
      refine ⟨?_, fun h1 h2 => e5 j h1 (by omega)⟩
      have h' : (th.centries c).length ≤ List.length (st.leaderLog (th.mterm m)) := by omega
      exact h'
    · exact h_CommitInLL c j hc
  · intro _; exact h_CommitInLL

@[veil]
theorem HandleAppendEntriesRequest_CommitRed (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (logEntry : Type)
    [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server value (Finset server) logEntry (List logEntry) message electionRec commitRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server value (Finset server) logEntry (List logEntry) message electionRec commitRec commitSet
          electionSet)
        ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@HandleAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited
        (Finset server) (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@CommitRed ρ σ server server_dec_eq server_inhabited value value_dec_eq value_inhabited (Finset server)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.serverSet_inhabited server) logEntry logEntry_dec_eq logEntry_inhabited
        (List logEntry) (@_root_.HashicorpRaft_v11.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.logSeq_inhabited logEntry) message message_dec_eq message_inhabited
        electionRec electionRec_dec_eq electionRec_inhabited commitRec commitRec_dec_eq commitRec_inhabited
        (@_root_.HashicorpRaft_v11.proof_inst.ss server server_dec_eq)
        (@_root_.HashicorpRaft_v11.proof_inst.lq logEntry logEntry_inhabited) commitSet commitSet_dec_eq
        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [CommitRed, AECommitRed, AECommit, OriginLogs, OriginLL, AEEntries, AEPrev, TermPos, MinLaw, NDServer]
  intro hsent htype _
  obtain ⟨-, hins, -, -, -, -, -, -, -, -, hmc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hfb, hfm, -⟩ := has
  have sp_ite : ∀ {c : Prop} [Decidable c] {A B : Prop}, (c → A) → (¬c → B) → (if c then A else B) := by
    intro c _ A B ha hb
    by_cases h : c
    · rw [if_pos h]; exact ha h
    · rw [if_neg h]; exact hb h
  apply sp_ite
  · intro _; exact h_CommitRed
  intro h1
  apply sp_ite
  · intro _; exact h_CommitRed
  intro h2
  have hlog : th.mprevLogIndex m = 0 ∨ (0 < th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.mprevLogTerm m) := by
    by_cases hz : th.mprevLogIndex m = 0
    · exact Or.inl hz
    · right
      by_contra hc
      apply h2
      refine ⟨hz, fun ha hb heq => hc ⟨ha, hb, ?_⟩⟩
      have hcond : 1 ≤ th.mprevLogIndex m ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) := ⟨by omega, hb⟩
      simpa [hcond] using heq
  have hP0 : 0 ≤ th.mprevLogIndex m := by omega
  have hAgree : ∀ k : Int, 1 ≤ k → k ≤ ↑(List.length (st.logs (th.mdest m))) → k ≤ ↑(List.length (st.leaderLog (th.mterm m))) → th.entryTerm (listNth (st.logs (th.mdest m)) k) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) k) → ∀ j : Int, 1 ≤ j → j ≤ k → listNth (st.logs (th.mdest m)) j = listNth (st.leaderLog (th.mterm m)) j := by
    intro k hk1 hk2 hk3 heq j hj1 hj2
    have a := h_OriginLogs (th.mdest m) k j hj1 hj2 hk2
    have b := h_OriginLL (th.mterm m) k j hj1 hj2 hk3
    rw [a.2, b.2, heq]
  have hPrev : th.mprevLogIndex m = 0 ∨ (th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) = th.entryTerm (listNth (st.leaderLog (th.mterm m)) (th.mprevLogIndex m))) := by
    rcases hlog with h | ⟨ha, hb, hc⟩
    · exact Or.inl h
    · right
      rcases h_AEPrev m hsent htype with h0 | ⟨_, hle, heq⟩
      · have := h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb
        omega
      · exact ⟨hb, hle, by rw [hc, heq]⟩
  have key : ∀ (ci : ℤ), 0 ≤ ci → ∀ (NL : List logEntry) (nc : ℤ) (S : List logEntry), S = listSubSeq NL 1 nc →
      NL = (if th.mentries m = [] then st.logs (th.mdest m) else if th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) = ↑(th.mentries m).length + 1 then st.logs (th.mdest m) else listSubSeq (st.logs (th.mdest m)) 1 (th.mprevLogIndex m + th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m) - 1) ++ listSubSeq (th.mentries m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) ↑(th.mentries m).length) →
      nc = (if ci < th.mcommitIndex m then minI (th.mcommitIndex m) (↑NL.length : ℤ) else ci) →
      ci < nc →
      (↑S.length : ℤ) = nc ∧ (1 : ℤ) ≤ nc ∧ nc ≤ th.mcommitIndex m ∧ nc ≤ ↑(List.length (st.leaderLog (th.mterm m))) ∧
      ∀ j : ℤ, 1 ≤ j → j ≤ nc → listNth S j = listNth (st.leaderLog (th.mterm m)) j := by
    intro ci hci NL nc S hS hN hnc h3
    obtain ⟨MF0, MF1, MF2, -, -⟩ := merge_facts th.entryTerm (st.logs (th.mdest m)) (th.mentries m) (st.leaderLog (th.mterm m)) NL (th.mprevLogIndex m) (th.firstNew (st.logs (th.mdest m)) (th.mentries m) (th.mprevLogIndex m)) hP0 (fun j h1 h2 => h_AEEntries m j hsent htype hP0 h1 h2) hPrev hAgree (hfr _ _ _ hP0).1 (hfr _ _ _ hP0).2 (fun j h1 h2 => hfb _ _ _ j hP0 h1 h2) (hfm _ _ _ hP0) hN
    by_cases hcm : ci < th.mcommitIndex m
    · rw [if_pos hcm] at hnc
      obtain ⟨mn1, mn2, -⟩ := h_MinLaw (th.mcommitIndex m) (↑NL.length : ℤ)
      have hAE : th.mcommitIndex m ≤ th.mprevLogIndex m + ↑(th.mentries m).length := by
        rcases h_AECommit m hsent htype with h | ⟨ha, hb⟩
        · exact h
        · exfalso
          rcases hlog with h0 | ⟨_, hb2, hc2⟩
          · omega
          · have : 1 ≤ th.entryTerm (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m)) :=
              h_TermPos (th.mdest m) (th.mprevLogIndex m) (by omega) hb2
            omega
      have hlen : (↑S.length : ℤ) = nc := by rw [hS, mf_len_sub]; omega
      refine ⟨hlen, by omega, by omega, by omega, fun j h1 h2 => ?_⟩
      rw [hS, mf_nth_sub _ _ _ j h1 (by omega), show (1 : ℤ) + j - 1 = j by omega]
      exact MF2 j h1 (by omega)
    · rw [if_neg hcm] at hnc; omega
  apply sp_ite
  · intro h3 c hc
    rw [hins] at hc
    rcases hc with hceq | hc
    · have hce := congrArg th.centries hceq
      rw [(hmc _ _ _).2.2] at hce
      have hct : th.cterm c = th.mterm m := by rw [hceq]; exact (hmc _ _ _).2.1
      obtain ⟨e1, e2, e3, e4, e5⟩ := key _ (h_NDServer (th.mdest m)).2.1 _ _ _ hce (by first | rfl | (split_ifs <;> rfl)) (by first | rfl | (split_ifs <;> rfl)) h3
      obtain ⟨t, k, hq, htm, hmk, hag⟩ := h_AECommitRed m hsent htype (by omega)
      refine ⟨t, k, hq, by rw [hct]; exact htm, by omega, fun j h1 h2 => ?_⟩
      rw [e5 j h1 (by omega)]
      exact hag j h1 (by omega)
    · exact h_CommitRed c hc
  · intro _; exact h_CommitRed
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/hashicorp-raft-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end HashicorpRaft_v11
