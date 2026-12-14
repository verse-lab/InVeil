import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Original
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

veil module etcd_raft_v7

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

private def maxInt (a b : Int) : Int := if a ≤ b then b else a
private def minInt (a b : Int) : Int := if a ≤ b then a else b

type server
type serverSet
type logSeq

enum role = {Follower, Candidate, Leader}

export etcd_raft_v0 (EntryKind)
namespace EntryKind
export etcd_raft_v0.EntryKind (ValueEntry ConfigEntry)
end EntryKind

export etcd_raft_v0 (MsgKind)
namespace MsgKind
export etcd_raft_v0.MsgKind (RequestVoteRequest RequestVoteResponse AppendEntriesRequest AppendEntriesResponse)
end MsgKind

export etcd_raft_v0 (SubKind)
namespace SubKind
export etcd_raft_v0.SubKind (App Heartbeat Snapshot NoSub)
end SubKind

export etcd_raft_v0 (Entry)
namespace Entry
export etcd_raft_v0.Entry (mk term kind val)
end Entry

type message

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

-- A `commitHistory` record `[server |-> s, term |-> t, entries |-> e]`.
type commitRec

immutable function makeCommit : server → Int → logSeq → commitRec
immutable function cserver : commitRec → server
immutable function cterm : commitRec → Int
immutable function centries : commitRec → logSeq

-- An `electionHistory` record `[server |-> s, term |-> t, entries |-> e]`.
type electionRec

immutable function makeElection : server → Int → logSeq → electionRec
immutable function eserver : electionRec → server
immutable function eterm : electionRec → Int
immutable function eentries : electionRec → logSeq

/-! Finite server sets are `TLA.FinSet` (`VeilRefinement/TLA/FinSet.lean`):
the operations membership, `{}`, insertion, removal, intersection and
`Cardinality`; their laws are the `set_*` assumptions below. Hand proofs see
`serverSet` as `Finset server` (`prove_on_instantiation` below); SMT sees the
sort, the operations and the assumptions. `setIndex`
and `setAt` number a set's members. -/
instantiate ss : TLA.FinSet server serverSet
-- Majority quorums of the fixed configuration `initServer`, abstracted to their intersection law.
immutable relation quorum : serverSet → Bool
/-! Logs are TLA+ sequences, `TLA.TSeq` (`VeilRefinement/TLA/Sequences.lean`):
1-based, `SubSeq` of length max(0, hi-lo+1), reads outside a log's domain
unspecified. Hand proofs see `logSeq` as `List Entry` (`prove_on_instantiation`
below); SMT sees the sort and the sequence assumptions below. -/
instantiate lq : TLA.TSeq Entry logSeq
open TLA
immutable function termAt : logSeq → Int → Int
immutable function lastTermOf : logSeq → Int

immutable individual initServer : serverSet
-- The server `votedFor` / `durVotedFor` hold while their `…Def` bit is false
-- (`Nil`).
immutable individual nilServer : server

type commitSet
type electionSet
instantiate committed : TLA.FinSet commitRec commitSet
instantiate elected : TLA.FinSet electionRec electionSet

-- Ghost: every message ever delivered (monotone), and the pending set.
relation sentMsg : message → Bool
relation pendMsg : message → Bool

function currentTerm : server → Int
function pcRole : server → role
function votedFor : server → server
relation votedForDef : server → Bool

function logs : server → logSeq
function commitIndex : server → Int

function votesGranted : server → serverSet

function matchIndex : server → server → Int

function durTerm : server → Int
function durVotedFor : server → server
relation durVotedForDef : server → Bool
function durLogLen : server → Int
function durLogEntries : server → logSeq
function durCommitIndex : server → Int

-- `VARIABLE commitHistory, electionHistory`: sets of
-- `[server |-> s, term |-> t, entries |-> e]` records.
individual commits : commitSet
individual elections : electionSet

-- Proof ghosts (history).
-- `tlog t`: the log of term t's leader (set at election, extended by ClientRequest, then frozen).
function tlog : Int → logSeq
relation termLed : Int → Bool
function termLeader : Int → server
-- The votes the leader of term t was elected with, and its log length at election.
function elecV : Int → serverSet
function elogLen : Int → Int
individual maxElecTerm : Int
-- Highest index server k acked in term t: delivered acks, and acks still pending in its outbox.
function ackDel : server → Int → Int
function ackPend : server → Int → Int
-- Own-term pair (t, p) blocked: a quorum that never acked it and never will (terms past t).
relation isBlocked : Int → Int → Bool
function blockQ : Int → Int → serverSet
-- A vote of k in term t that a server i counted.
relation votedDel : server → Int → server → Bool
-- Own-term pairs (t, n) committed by term t's leader on a quorum of matchIndex.
relation cpOk : Int → Int → Bool

-- Lean's default instances do not reach this fourteen-argument field.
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

prove_on_instantiation { logSeq := List etcd_raft_v0.Entry, serverSet := Finset server }

ghost relation commitHistory (c : commitRec) := FinSet.mem c commits
ghost relation electionHistory (e : electionRec) := FinSet.mem e elections

attribute [local nextSimp, local smtSimp] commitHistory electionHistory

assumption [commits_empty] ∀ c : commitRec, ¬ FinSet.mem c (FinSet.empty : commitSet)
assumption [commits_insert] ∀ (h : commitSet) (c d : commitRec),
  FinSet.mem d (FinSet.insert c h) ↔ d = c ∨ FinSet.mem d h
assumption [elections_empty] ∀ e : electionRec, ¬ FinSet.mem e (FinSet.empty : electionSet)
assumption [elections_insert] ∀ (h : electionSet) (e f : electionRec),
  FinSet.mem f (FinSet.insert e h) ↔ f = e ∨ FinSet.mem f h

assumption [message_fields] ∀ tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest,
  mtype (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = tag ∧
  msubtype (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = subtype ∧
  mterm (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = term ∧
  mlastLogTerm (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = lastLogTerm ∧
  mlastLogIndex (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = lastLogIndex ∧
  mvoteGranted (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = voteGranted ∧
  mprevLogIndex (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = prevLogIndex ∧
  mprevLogTerm (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = prevLogTerm ∧
  mentries (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = entries ∧
  mcommitIndex (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = commitIndex ∧
  msuccess (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = success ∧
  mmatchIndex (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = matchIndex ∧
  msource (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = source ∧
  mdest (makeMessage tag subtype term lastLogTerm lastLogIndex voteGranted prevLogIndex prevLogTerm entries commitIndex success matchIndex source dest) = dest

assumption [commitRec_fields] ∀ cserverArg ctermArg centriesArg,
  cserver (makeCommit cserverArg ctermArg centriesArg) = cserverArg ∧
  cterm (makeCommit cserverArg ctermArg centriesArg) = ctermArg ∧
  centries (makeCommit cserverArg ctermArg centriesArg) = centriesArg

assumption [electionRec_fields] ∀ eserverArg etermArg eentriesArg,
  eserver (makeElection eserverArg etermArg eentriesArg) = eserverArg ∧
  eterm (makeElection eserverArg etermArg eentriesArg) = etermArg ∧
  eentries (makeElection eserverArg etermArg eentriesArg) = eentriesArg

assumption [quorum_intersect] ∀ (A B : serverSet), quorum A → quorum B →
  ∃ s : server, FinSet.mem s A ∧ FinSet.mem s B

assumption [set_empty] ∀ x : server, ¬ FinSet.mem x (FinSet.empty : serverSet)
assumption [set_insert] ∀ (x y : server) (s : serverSet), FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s

assumption [seq_length_nonneg] ∀ (s : logSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : logSeq) = 0
assumption [seq_append_length] ∀ (s : logSeq) e, TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : logSeq) e (k : Int), 1 ≤ k → k ≤ TSeq.len s →
  TSeq.nth (TSeq.append s e) k = TSeq.nth s k
assumption [seq_append_last] ∀ (s : logSeq) e, TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [seq_concat_length] ∀ (s t : logSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ (s t : logSeq) (k : Int), 1 ≤ k → k ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) k = TSeq.nth s k
assumption [seq_concat_right] ∀ (s t : logSeq) (k : Int), TSeq.len s < k → k ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) k = TSeq.nth t (k - TSeq.len s)
assumption [subseq_length] ∀ (s : logSeq) lo hi, 0 ≤ hi - lo + 1 → TSeq.len (TSeq.subSeq s lo hi) = hi - lo + 1
assumption [subseq_length_empty] ∀ (s : logSeq) lo hi, hi - lo + 1 < 0 → TSeq.len (TSeq.subSeq s lo hi) = 0

-- The totalized read also ties together repeated out-of-domain source reads.
assumption [subseq_entry_total] ∀ (s : logSeq) lo hi (k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)

-- Plain source application keeps its uninterpreted out-of-domain result.
assumption [term_at_def] ∀ l i, termAt l i = (TSeq.nth l i).term
-- The source explicitly specifies zero only for LastTerm(<<>>).
assumption [last_term_def] ∀ l, lastTermOf l = if TSeq.len l = 0 then 0 else termAt l (TSeq.len l)

theory ghost relation isPrefixSeq (a b : logSeq) :=
  TSeq.len a ≤ TSeq.len b ∧ ∀ k : Int, 1 ≤ k → k ≤ TSeq.len a → TSeq.nth a k = TSeq.nth b k
theory ghost relation hasNoConflict (l ents : logSeq) (index : Int) :=
  index ≤ TSeq.len l + 1 ∧ ∀ k : Int, 1 ≤ k → k ≤ TSeq.len ents →
    index + k - 1 ≤ TSeq.len l → (TSeq.nth l (index + k - 1)).term = (TSeq.nth ents k).term

after_init {
  sentMsg M := false
  pendMsg M := false
  currentTerm S := (0 : Int)
  pcRole S := Follower
  votedFor S := nilServer
  votedForDef S := false
  logs S := TSeq.empty
  commitIndex S := (0 : Int)
  votesGranted S := FinSet.empty
  matchIndex S T := (0 : Int)
  -- `InitDurableState` mirrors the state just established.
  durTerm S := (0 : Int)
  durVotedFor S := nilServer
  durVotedForDef S := false
  durLogLen S := (0 : Int)
  durLogEntries S := TSeq.empty
  durCommitIndex S := (0 : Int)
  -- `Init == ProtocolInit /\ commitHistory = {} /\ electionHistory = {}`
  commits := FinSet.empty
  elections := FinSet.empty
  tlog T := TSeq.empty
  termLed T := false
  termLeader T := nilServer
  elecV T := FinSet.empty
  elogLen T := (0 : Int)
  maxElecTerm := (0 : Int)
  ackDel K T := (0 : Int)
  ackPend K T := (0 : Int)
  isBlocked T P := false
  blockQ T P := FinSet.empty
  votedDel K T I := false
  cpOk T N := false
}

action Timeout (i : server) {
  require pcRole i = Follower ∨ pcRole i = Candidate
  require FinSet.mem i initServer
  pcRole i := Candidate
  currentTerm i := (currentTerm i + 1 : Int)
  votedFor i := i
  votedForDef i := true
  votesGranted i := FinSet.empty
}

action RequestVote (i : server) (j : server) {
  require pcRole i = Candidate
  require FinSet.mem j initServer
  if i ≠ j then
    let sent : message :=
      makeMessage (.RequestVoteRequest) (.NoSub) (currentTerm i) (lastTermOf (logs i)) (TSeq.len (logs i)) false 0 0 TSeq.empty 0 false 0 i j
    pendMsg sent := true
  else
    let sent : message :=
      makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0 0 true 0 0 TSeq.empty 0 false 0 i i
    pendMsg sent := true
}

-- `AppendEntries(i, j, <<b,e>>)` for `b, e ∈ matchIndex[i][j]+1 .. Len(log[i])+1`.
-- The two range endpoints are existentially chosen in `NextAsync`, so they are
-- `:|` bindings rather than action parameters.
action AppendEntries (i : server) (j : server) {
  let b : Int :| matchIndex i j + 1 ≤ b ∧ b ≤ TSeq.len (logs i) + 1
  let e : Int :| matchIndex i j + 1 ≤ e ∧ e ≤ TSeq.len (logs i) + 1
  require b ≤ e
  require i ≠ j
  require pcRole i = Leader
  require FinSet.mem j initServer
  let prevLogIndex : Int := b - 1
  let prevLogTerm : Int := if prevLogIndex > 0 ∧ prevLogIndex ≤ TSeq.len (logs i)
                     then termAt (logs i) prevLogIndex else 0
  let lastEntry : Int := if TSeq.len (logs i) ≤ e - 1 then TSeq.len (logs i) else e - 1
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.App) (currentTerm i) 0 0 false prevLogIndex prevLogTerm (TSeq.subSeq (logs i) b lastEntry) (if commitIndex i ≤ lastEntry then commitIndex i else lastEntry) false 0 i j
  pendMsg sent := true
}

-- `Heartbeat(i, j)` is the helper at range `<<1,1>>`: `prevLogIndex = 0`,
-- `lastEntry = 0`, no entries, and the heartbeat commit rule.
action Heartbeat (i : server) (j : server) {
  require i ≠ j
  require pcRole i = Leader
  require FinSet.mem j initServer
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0 0 false 0 0 TSeq.empty (if commitIndex i ≤ matchIndex i j then commitIndex i else matchIndex i j) false 0 i j
  pendMsg sent := true
}

-- `SendSnapshot(i, j, index)` is the helper at range `<<1, index+1>>`.
action SendSnapshot (i : server) (j : server) {
  let index : Int :| 1 ≤ index ∧ index ≤ commitIndex i
  require i ≠ j
  require pcRole i = Leader
  require FinSet.mem j initServer
  let lastEntry : Int := if TSeq.len (logs i) ≤ index then TSeq.len (logs i) else index
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.Snapshot) (currentTerm i) 0 0 false 0 0 (TSeq.subSeq (logs i) 1 lastEntry) (if commitIndex i ≤ lastEntry then commitIndex i else lastEntry) false 0 i j
  pendMsg sent := true
}

action AppendEntriesToSelf (i : server) {
  require pcRole i = Leader
  let sent : message :=
    makeMessage (.AppendEntriesResponse) (.App) (currentTerm i) 0 0 false 0 0 TSeq.empty 0 true (TSeq.len (logs i)) i i
  pendMsg sent := true
  ackPend i (currentTerm i) :=
    if ackPend i (currentTerm i) ≤ TSeq.len (logs i) then TSeq.len (logs i) else ackPend i (currentTerm i)
}

action BecomeLeader (i : server) {
  require pcRole i = Candidate
  -- `votesGranted[i] ∈ Quorum(GetConfig(i))`
  require quorum (votesGranted i)
  pcRole i := Leader
  matchIndex i J := (if J = i then TSeq.len (logs i) else 0 : Int)
  -- RecordEvents: `i` goes from `Candidate` (`# Leader`) to `Leader`, and no
  -- other server's `state` changes. `currentTerm` and `log` are unchanged,
  -- so their primed values are the current ones. No `commitIndex` changes.
  let event : electionRec :=
    makeElection i (currentTerm i) (logs i)
  elections := FinSet.insert event elections
  -- Ghosts: block every older own-term pair this leader lacks, with its voters as the blocker.
  blockQ T P := if ¬ isBlocked T P ∧ T < currentTerm i ∧ 1 ≤ P ∧ P ≤ TSeq.len (tlog T) ∧
      termAt (tlog T) P = T ∧ ¬ (P ≤ TSeq.len (logs i) ∧ termAt (logs i) P = T)
    then votesGranted i else blockQ T P
  isBlocked T P := isBlocked T P ∨ (T < currentTerm i ∧ 1 ≤ P ∧ P ≤ TSeq.len (tlog T) ∧
      termAt (tlog T) P = T ∧ ¬ (P ≤ TSeq.len (logs i) ∧ termAt (logs i) P = T))
  tlog (currentTerm i) := logs i
  termLed (currentTerm i) := true
  termLeader (currentTerm i) := i
  elecV (currentTerm i) := votesGranted i
  elogLen (currentTerm i) := TSeq.len (logs i)
  maxElecTerm := if maxElecTerm < currentTerm i then currentTerm i else maxElecTerm
  ackDel i (currentTerm i) := TSeq.len (logs i)
}

-- `NextAsync` instantiates `ClientRequest(i, 0)` only.
action ClientRequest (i : server) {
  require pcRole i = Leader
  logs i := TSeq.append (logs i) { term := currentTerm i, kind := .ValueEntry, val := 0 }
  tlog (currentTerm i) := logs i
  -- A later election already happened: its voters never ack this new entry.
  blockQ (currentTerm i) (TSeq.len (logs i)) :=
    if ¬ isBlocked (currentTerm i) (TSeq.len (logs i)) ∧ currentTerm i < maxElecTerm
    then elecV maxElecTerm else blockQ (currentTerm i) (TSeq.len (logs i))
  isBlocked (currentTerm i) (TSeq.len (logs i)) :=
    isBlocked (currentTerm i) (TSeq.len (logs i)) ∨ currentTerm i < maxElecTerm
}

action AdvanceCommitIndex (i : server) {
  require pcRole i = Leader
  -- Any quorum-matched index (the maximal one in the target).
  let n : Int :| 0 ≤ n ∧ n ≤ TSeq.len (logs i) ∧ (n = 0 ∨
    ∃ Q : serverSet, quorum Q ∧ ∀ k, FinSet.mem k Q → matchIndex i k ≥ n)
  let newCommitIndex : Int := if n ≠ 0 ∧ termAt (logs i) n = currentTerm i then n else commitIndex i
  let oldCommit : Int := commitIndex i
  commitIndex i := (if commitIndex i ≤ newCommitIndex then newCommitIndex else commitIndex i : Int)
  cpOk (currentTerm i) n := cpOk (currentTerm i) n ∨ (n ≠ 0 ∧ termAt (logs i) n = currentTerm i)
  if commitIndex i > oldCommit then
    let event : commitRec :=
      makeCommit i (currentTerm i) (TSeq.subSeq (logs i) 1 (commitIndex i))
    commits := FinSet.insert event commits
}

action Ready (i : server) {
  -- PersistState(i)
  durTerm i := currentTerm i
  durVotedFor i := votedFor i
  durVotedForDef i := votedForDef i
  durLogLen i := TSeq.len (logs i)
  durLogEntries i := logs i
  durCommitIndex i := commitIndex i
  -- SendPendingMessages(i) moves every pending copy from this source.
  sentMsg M := sentMsg M ∨ (pendMsg M ∧ msource M = i)
  pendMsg M := pendMsg M ∧ msource M ≠ i
  ackDel i T := if ackDel i T ≤ ackPend i T then ackPend i T else ackDel i T
  ackPend i T := (0 : Int)
}

-- `BecomeFollowerOfTerm(i, currentTerm[i])`: the term is unchanged, so
-- `votedFor` is too.
action StepDownToFollower (i : server) {
  require pcRole i = Leader ∨ pcRole i = Candidate
  pcRole i := Follower
}

action Restart (i : server) {
  let oldCommit : Int := commitIndex i
  pcRole i := Follower
  votesGranted i := FinSet.empty
  matchIndex i J := (0 : Int)
  pendMsg M := pendMsg M ∧ msource M ≠ i
  ackPend i T := (0 : Int)
  currentTerm i := durTerm i
  commitIndex i := durCommitIndex i
  votedFor i := durVotedFor i
  votedForDef i := durVotedForDef i
  logs i := durLogEntries i
  -- RecordEvents, read on the post-state: `commitIndex'[i]`,
  -- `currentTerm'[i]` and `log'[i]` are the durable copies just restored.
  -- `state'[i] = Follower`, so no election is recorded.
  if commitIndex i > oldCommit then
    let event : commitRec :=
      makeCommit i (currentTerm i) (TSeq.subSeq (logs i) 1 (commitIndex i))
    commits := FinSet.insert event commits
}

/-! `ReceiveDirect(m)`. `UpdateTerm` applies to every message type and is
disjoint from the handlers, which all require `(mterm m) ≤ currentTerm[i]`. The
handlers themselves are split into one action per source disjunct wherever the
disjuncts can overlap. -/

action Receive_UpdateTerm {
  let m : message :| sentMsg m
  let i := (mdest m)
  require (mterm m) > currentTerm i
  let oldTerm := currentTerm i
  currentTerm i := (mterm m)
  pcRole i := Follower
  if oldTerm ≠ (mterm m) then
    votedFor i := nilServer
    votedForDef i := false
  -- `messages` is unchanged, so `m` can still be processed.
}

action Receive_HandleRequestVoteRequest {
  let m : message :| sentMsg m
  require (mtype m) = .RequestVoteRequest
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) ≤ currentTerm i
  let logOk := if (mlastLogTerm m) > lastTermOf (logs i) ∨
    ((mlastLogTerm m) = lastTermOf (logs i) ∧ (mlastLogIndex m) ≥ TSeq.len (logs i)) then true else false
  let grant := if (mterm m) = currentTerm i ∧ logOk ∧
    (¬ votedForDef i ∨ votedFor i = j) then true else false
  let sent : message :=
    makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0 0 grant 0 0 TSeq.empty 0 false 0 i j
  pendMsg sent := true
  if grant then
    votedFor i := j
    votedForDef i := true
}

action Receive_HandleRequestVoteResponse {
  let m : message :| sentMsg m
  require (mtype m) = .RequestVoteResponse
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) = currentTerm i
  if (mvoteGranted m) then
    votesGranted i := FinSet.insert j (votesGranted i)
  votedDel j (mterm m) i := votedDel j (mterm m) i ∨ mvoteGranted m
}

action Receive_HandleAppendEntriesResponse {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesResponse
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) = currentTerm i
  if (msuccess m) then
    matchIndex i j := (if matchIndex i j ≤ mmatchIndex m then mmatchIndex m else matchIndex i j : Int)
}

action Receive_RejectAppendEntriesRequest {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) ≤ currentTerm i
  let logOk := if (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ TSeq.len (logs i) ∧
     (mprevLogTerm m) = termAt (logs i) (mprevLogIndex m)) then true else false
  require (mterm m) < currentTerm i ∨
    ((mterm m) = currentTerm i ∧ pcRole i = Follower ∧ ¬ logOk)
  let sent : message :=
    makeMessage (.AppendEntriesResponse) (.App) (currentTerm i) 0 0 false 0 0 TSeq.empty 0 false 0 i j
  pendMsg sent := true
}

-- `ReturnToFollowerState` leaves `messageVars` unchanged: the request stays in
-- the bag.
action Receive_ReturnToFollowerState {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  require (mterm m) ≤ currentTerm i
  require (mterm m) = currentTerm i
  require pcRole i = Candidate
  pcRole i := Follower
}

action Receive_AppendEntriesAlreadyDone {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) ≤ currentTerm i
  let logOk := if (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ TSeq.len (logs i) ∧
     (mprevLogTerm m) = termAt (logs i) (mprevLogIndex m)) then true else false
  require (mterm m) = currentTerm i
  require pcRole i = Follower
  require logOk
  let index : Int := (mprevLogIndex m) + 1
  let oldCommit : Int := commitIndex i
  require index ≤ oldCommit ∨
    (index > oldCommit ∧
      ((mentries m) = TSeq.empty ∨
        ((mentries m) ≠ TSeq.empty ∧
         (mprevLogIndex m) + TSeq.len (mentries m) ≤ TSeq.len (logs i) ∧
         hasNoConflict (logs i) (mentries m) index)))
  if index ≤ oldCommit then
    if (msubtype m) = .Heartbeat then
      commitIndex i := (if oldCommit ≤ mcommitIndex m then mcommitIndex m else oldCommit : Int)
  else
    let cand : Int := if mcommitIndex m ≤ (mprevLogIndex m) + TSeq.len (mentries m)
      then mcommitIndex m else (mprevLogIndex m) + TSeq.len (mentries m)
    commitIndex i := (if oldCommit ≤ cand then cand else oldCommit : Int)
  let sent : message :=
    makeMessage (.AppendEntriesResponse) ((msubtype m)) (currentTerm i) 0 0 false 0 0 TSeq.empty 0 true (if (msubtype m) = .Heartbeat ∨ index > oldCommit then (mprevLogIndex m) + TSeq.len (mentries m) else oldCommit) i j
  pendMsg sent := true
  ackPend i (currentTerm i) :=
    if ackPend i (currentTerm i) ≤ (if (msubtype m) = .Heartbeat ∨ index > oldCommit then (mprevLogIndex m) + TSeq.len (mentries m) else oldCommit)
    then (if (msubtype m) = .Heartbeat ∨ index > oldCommit then (mprevLogIndex m) + TSeq.len (mentries m) else oldCommit)
    else ackPend i (currentTerm i)
  -- RecordEvents, read on the post-state (`currentTerm` and `log` unchanged).
  if commitIndex i > oldCommit then
    let event : commitRec :=
      makeCommit i (currentTerm i) (TSeq.subSeq (logs i) 1 (commitIndex i))
    commits := FinSet.insert event commits
}

action Receive_ConflictAppendEntriesRequest {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  require (mterm m) ≤ currentTerm i
  let logOk := if (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ TSeq.len (logs i) ∧
     (mprevLogTerm m) = termAt (logs i) (mprevLogIndex m)) then true else false
  require (mterm m) = currentTerm i
  require pcRole i = Follower
  require logOk
  let index : Int := (mprevLogIndex m) + 1
  require (mentries m) ≠ TSeq.empty
  require index > commitIndex i
  -- Negation of HasNoConflict: the gap is too large or an entry term differs.
  require index > TSeq.len (logs i) + 1 ∨
    ∃ k : Int, 1 ≤ k ∧ k ≤ TSeq.len (mentries m) ∧
      (index + k - 1 ≤ TSeq.len (logs i) ∧
        (TSeq.nth (logs i) (index + k - 1)).term ≠ (TSeq.nth (mentries m) k).term)
  logs i := TSeq.subSeq (logs i) 1 (TSeq.len (logs i) - 1)
}

action Receive_NoConflictAppendEntriesRequest {
  let m : message :| sentMsg m
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  require (mterm m) ≤ currentTerm i
  let logOk := if (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ TSeq.len (logs i) ∧
     (mprevLogTerm m) = termAt (logs i) (mprevLogIndex m)) then true else false
  require (mterm m) = currentTerm i
  require pcRole i = Follower
  require logOk
  let index : Int := (mprevLogIndex m) + 1
  require (mentries m) ≠ TSeq.empty
  require index > commitIndex i
  require hasNoConflict (logs i) (mentries m) index
  -- Integer subtraction is the source arithmetic, without truncation.
  logs i := TSeq.concat (logs i)
    (TSeq.subSeq (mentries m) (TSeq.len (logs i) + 2 - index) (TSeq.len (mentries m)))
}

safety [LogInv]
  ∀ (i j : server) (k : Int), 1 ≤ k → k ≤ commitIndex i → k ≤ commitIndex j →
    TSeq.nth (logs i) k = TSeq.nth (logs j) k

safety [MoreThanOneLeaderInv]
  ∀ (i j : server),
    currentTerm i = currentTerm j ∧ pcRole i = Leader ∧ pcRole j = Leader → i = j

-- Maximum comparison expanded extensionally; empty index sets have max 0.
safety [ElectionSafetyInv]
  ∀ (i j : server) (n : Int), pcRole i = Leader → 1 ≤ n → n ≤ TSeq.len (logs j) →
    termAt (logs j) n = currentTerm i → n ≤ TSeq.len (logs i) ∧ termAt (logs i) n = currentTerm i

safety [LogMatchingInv]
  ∀ (i j : server) (n k : Int), 1 ≤ k → k ≤ n → n ≤ TSeq.len (logs i) → n ≤ TSeq.len (logs j) →
    termAt (logs i) n = termAt (logs j) n → TSeq.nth (logs i) k = TSeq.nth (logs j) k

safety [QuorumLogInv]
  ∀ (i : server) (S : serverSet), quorum S →
    ∃ j, FinSet.mem j S ∧ commitIndex i ≤ TSeq.len (logs j) ∧
      ∀ k : Int, 1 ≤ k → k ≤ commitIndex i → TSeq.nth (logs j) k = TSeq.nth (logs i) k

-- `\E Q \in Quorum(GetConfig(i)) : \A j \in Q : …` is expanded as in
-- `QuorumLogInv`.
safety [MoreUpToDateCorrectInv]
  ∀ (i : server) (Q : serverSet), quorum Q →
    (∀ j, FinSet.mem j Q →
      (lastTermOf (logs i) > lastTermOf (logs j) ∨
       (lastTermOf (logs i) = lastTermOf (logs j) ∧ TSeq.len (logs i) ≥ TSeq.len (logs j)))) →
    ∀ (j : server), commitIndex j ≤ TSeq.len (logs i) ∧
      ∀ k : Int, 1 ≤ k → k ≤ commitIndex j → TSeq.nth (logs i) k = TSeq.nth (logs j) k

-- `\A c \in commitHistory, e \in electionHistory :
--     c.term < e.term => IsPrefix(c.entries, e.entries)`
safety [LeaderCompletenessInv]
  ∀ (c : commitRec), commitHistory c →
    ∀ (e : electionRec), electionHistory e →
    (cterm c) < (eterm e) → isPrefixSeq (centries c) (eentries e)

safety [CommittedIsDurableInv]
  ∀ (i : server), pcRole i = Leader → commitIndex i ≤ durLogLen i

invariant [NumericDomains]
  (∀ i, 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧
    0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤ durCommitIndex i) ∧
  (∀ i j, 0 ≤ matchIndex i j) ∧
  (∀ i (k : Int), 1 ≤ k → k ≤ TSeq.len (logs i) → 0 ≤ (TSeq.nth (logs i) k).term)

-- Head (v7) invariant. own(t,p) := 1 ≤ p ∧ p ≤ len (tlog t) ∧ termAt (tlog t) p = t.

invariant [nonneg_basics] (∀ i, 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ durTerm i ∧
    0 ≤ durLogLen i ∧ 0 ≤ durCommitIndex i) ∧ (∀ i j, 0 ≤ matchIndex i j)
invariant [durTerm_le] ∀ i, durTerm i ≤ currentTerm i
invariant [durLogLen_eq] ∀ i, durLogLen i = TSeq.len (durLogEntries i)
invariant [commit_le_len] ∀ i, commitIndex i ≤ TSeq.len (logs i)
invariant [durCommit_le_len] ∀ i, durCommitIndex i ≤ TSeq.len (durLogEntries i)
invariant [durCommit_le_commit] ∀ i, durCommitIndex i ≤ commitIndex i
-- components: votes
invariant [vote_dur] ∀ i, durTerm i = currentTerm i → durVotedForDef i →
  votedForDef i ∧ votedFor i = durVotedFor i
-- components: votes
invariant [nonfollower_votes_self] ∀ i, pcRole i ≠ Follower → votedForDef i ∧ votedFor i = i
invariant [cand_term_pos] ∀ i, pcRole i = Candidate → 1 ≤ currentTerm i
invariant [cand_terms_lt] ∀ i (k : Int), pcRole i = Candidate → 1 ≤ k → k ≤ TSeq.len (logs i) →
  termAt (logs i) k < currentTerm i
invariant [terms_le_current] ∀ i (k : Int), 1 ≤ k → k ≤ TSeq.len (logs i) → termAt (logs i) k ≤ currentTerm i
invariant [dur_terms_le] ∀ i (k : Int), 1 ≤ k → k ≤ TSeq.len (durLogEntries i) →
  termAt (durLogEntries i) k ≤ durTerm i
-- components: logs
invariant [cand_dur_log] ∀ i, pcRole i = Candidate → durTerm i = currentTerm i → durLogEntries i = logs i
-- components: votes
invariant [cand_votes_durterm] ∀ i k, pcRole i = Candidate → FinSet.mem k (votesGranted i) →
  durTerm i = currentTerm i
-- components: votes
invariant [termLed_pos] ∀ (t : Int), termLed t → 1 ≤ t ∧ t ≤ maxElecTerm
-- components: votes
invariant [maxElec_led] 1 ≤ maxElecTerm → termLed maxElecTerm
-- components: votes
invariant [elecV_quorum] ∀ (t : Int), termLed t → quorum (elecV t)
-- components: votes
invariant [elecV_voted] ∀ (t : Int) k, termLed t → FinSet.mem k (elecV t) → votedDel k t (termLeader t)
-- components: votes
invariant [leader_led] ∀ i, pcRole i = Leader → termLed (currentTerm i) ∧ termLeader (currentTerm i) = i
-- components: logs, votes
invariant [leader_tlog] ∀ i, pcRole i = Leader → logs i = tlog (currentTerm i)
-- components: votes
invariant [led_leader_durterm] ∀ (t : Int), termLed t → t ≤ durTerm (termLeader t)
-- components: votes
invariant [led_not_cand] ∀ (t : Int), termLed t →
  ¬ (pcRole (termLeader t) = Candidate ∧ currentTerm (termLeader t) = t)
-- components: logs, votes
invariant [unled_tlog] ∀ (t : Int), ¬ termLed t → TSeq.len (tlog t) = 0
-- components: logs
invariant [elogLen_le] ∀ (t : Int), 0 ≤ elogLen t ∧ elogLen t ≤ TSeq.len (tlog t)
-- components: logs, votes
invariant [elections_tlog] ∀ e, electionHistory e →
  termLed (eterm e) ∧ TSeq.len (eentries e) = elogLen (eterm e) ∧
  ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (eentries e) → TSeq.nth (eentries e) k = TSeq.nth (tlog (eterm e)) k
-- components: votes
invariant [cand_votes_voted] ∀ c k, pcRole c = Candidate → FinSet.mem k (votesGranted c) →
  votedDel k (currentTerm c) c
-- components: votes
invariant [votedDel_unique] ∀ k (t : Int) i1 i2, votedDel k t i1 → votedDel k t i2 → i1 = i2
-- components: votes
invariant [votedDel_durterm] ∀ k (t : Int) i, votedDel k t i → t ≤ durTerm k
-- components: votes
invariant [votedDel_dur] ∀ k (t : Int) i, votedDel k t i → durTerm k = t →
  durVotedForDef k ∧ durVotedFor k = i
-- components: votes
invariant [votedDel_sent] ∀ k (t : Int) i m, votedDel k t i → sentMsg m →
  mtype m = .RequestVoteResponse → mvoteGranted m → msource m = k → mterm m = t → mdest m = i
-- components: logs
invariant [tlog_terms_le] ∀ (t k : Int), 1 ≤ k → k ≤ TSeq.len (tlog t) → termAt (tlog t) k ≤ t
-- components: logs
invariant [tlog_mono] ∀ (t k1 k2 : Int), 1 ≤ k1 → k1 ≤ k2 → k2 ≤ TSeq.len (tlog t) →
  termAt (tlog t) k1 ≤ termAt (tlog t) k2
-- components: logs
invariant [tl_tlog_led] ∀ (t n : Int), 1 ≤ n → n ≤ TSeq.len (tlog t) →
  termLed (termAt (tlog t) n) ∧ n ≤ TSeq.len (tlog (termAt (tlog t) n))
-- components: logs
invariant [tl_tlog_nth] ∀ (t n k : Int), 1 ≤ k → k ≤ n → n ≤ TSeq.len (tlog t) →
  TSeq.nth (tlog t) k = TSeq.nth (tlog (termAt (tlog t) n)) k
-- components: logs
invariant [tl_logs_led] ∀ j (n : Int), 1 ≤ n → n ≤ TSeq.len (logs j) →
  termLed (termAt (logs j) n) ∧ n ≤ TSeq.len (tlog (termAt (logs j) n))
-- components: logs
invariant [tl_logs_nth] ∀ j (n k : Int), 1 ≤ k → k ≤ n → n ≤ TSeq.len (logs j) →
  TSeq.nth (logs j) k = TSeq.nth (tlog (termAt (logs j) n)) k
-- components: logs
invariant [tl_dur_led] ∀ j (n : Int), 1 ≤ n → n ≤ TSeq.len (durLogEntries j) →
  termLed (termAt (durLogEntries j) n) ∧ n ≤ TSeq.len (tlog (termAt (durLogEntries j) n))
-- components: logs
invariant [tl_dur_nth] ∀ j (n k : Int), 1 ≤ k → k ≤ n → n ≤ TSeq.len (durLogEntries j) →
  TSeq.nth (durLogEntries j) k = TSeq.nth (tlog (termAt (durLogEntries j) n)) k
-- components: msgs
invariant [pend_src_term] ∀ m, pendMsg m → durTerm (msource m) ≤ mterm m ∧ mterm m ≤ currentTerm (msource m)
-- components: msgs
invariant [sent_src_term] ∀ m, sentMsg m → mterm m ≤ durTerm (msource m)
-- components: votes
invariant [rvreq_src_ne_dest] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .RequestVoteRequest →
  msource m ≠ mdest m
-- components: votes, logs
invariant [rvreq_log] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .RequestVoteRequest →
  pcRole (msource m) = Candidate → currentTerm (msource m) = mterm m →
  mlastLogTerm m = lastTermOf (logs (msource m)) ∧ mlastLogIndex m = TSeq.len (logs (msource m))
-- components: votes
invariant [rvresp_pend] ∀ m, pendMsg m → mtype m = .RequestVoteResponse → mvoteGranted m →
  (currentTerm (msource m) = mterm m → votedForDef (msource m) ∧ votedFor (msource m) = mdest m) ∧
  (durTerm (msource m) = mterm m → durVotedForDef (msource m) → durVotedFor (msource m) = mdest m)
-- components: votes
invariant [rvresp_sent] ∀ m, sentMsg m → mtype m = .RequestVoteResponse → mvoteGranted m →
  durTerm (msource m) = mterm m → durVotedForDef (msource m) ∧ durVotedFor (msource m) = mdest m
-- components: votes
invariant [rvresp_unique] ∀ m1 m2, sentMsg m1 → sentMsg m2 →
  mtype m1 = .RequestVoteResponse → mtype m2 = .RequestVoteResponse → mvoteGranted m1 → mvoteGranted m2 →
  msource m1 = msource m2 → mterm m1 = mterm m2 → mdest m1 = mdest m2
-- components: votes
invariant [rvresp_pend_unique] ∀ m1 m2, pendMsg m1 → pendMsg m2 →
  mtype m1 = .RequestVoteResponse → mtype m2 = .RequestVoteResponse → mvoteGranted m1 → mvoteGranted m2 →
  msource m1 = msource m2 → mterm m1 = mterm m2 → mdest m1 = mdest m2
-- components: votes
invariant [rvresp_dest_durterm] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .RequestVoteResponse →
  mvoteGranted m → msource m ≠ mdest m → mterm m ≤ durTerm (mdest m)
-- components: msgs, votes
invariant [ae_led] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  termLed (mterm m) ∧ msource m = termLeader (mterm m)
-- components: msgs
invariant [ae_prev_nonneg] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest → 0 ≤ mprevLogIndex m
-- components: msgs, logs
invariant [ae_len] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (tlog (mterm m))
-- components: msgs, logs
invariant [ae_entries] ∀ m (k : Int), (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  1 ≤ k → k ≤ TSeq.len (mentries m) → TSeq.nth (mentries m) k = TSeq.nth (tlog (mterm m)) (mprevLogIndex m + k)
-- components: msgs, logs
invariant [ae_prevterm] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  0 < mprevLogIndex m → mprevLogTerm m = termAt (tlog (mterm m)) (mprevLogIndex m)
-- components: msgs
invariant [hb_shape] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  msubtype m = .Heartbeat → mprevLogIndex m = 0 ∧ TSeq.len (mentries m) = 0
-- components: msgs, commit, logs
invariant [ae_commit] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest → 1 ≤ mcommitIndex m →
  mcommitIndex m ≤ TSeq.len (tlog (mterm m)) ∧
  ∃ (t0 n0 : Int), t0 ≤ mterm m ∧ cpOk t0 n0 ∧ mcommitIndex m ≤ n0 ∧
    termAt (tlog (mterm m)) (mcommitIndex m) = termAt (tlog t0) (mcommitIndex m)
-- components: msgs, acks
invariant [hb_acked] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  msubtype m = .Heartbeat → 1 ≤ mcommitIndex m → mcommitIndex m ≤ ackDel (mdest m) (mterm m)
-- components: msgs, logs, acks
invariant [hb_agree] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  msubtype m = .Heartbeat → currentTerm (mdest m) = mterm m → 1 ≤ mcommitIndex m →
  mcommitIndex m ≤ TSeq.len (logs (mdest m)) ∧
  termAt (logs (mdest m)) (mcommitIndex m) = termAt (tlog (mterm m)) (mcommitIndex m)
-- components: msgs, logs, acks
invariant [hb_agree_dur] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesRequest →
  msubtype m = .Heartbeat → durTerm (mdest m) = mterm m → 1 ≤ mcommitIndex m →
  mcommitIndex m ≤ TSeq.len (durLogEntries (mdest m)) ∧
  termAt (durLogEntries (mdest m)) (mcommitIndex m) = termAt (tlog (mterm m)) (mcommitIndex m)
-- components: msgs, votes
invariant [ack_led] ∀ m, (sentMsg m ∨ pendMsg m) → mtype m = .AppendEntriesResponse → msuccess m →
  termLed (mterm m) ∧ mdest m = termLeader (mterm m)
-- components: msgs
invariant [ack_pend_ghost] ∀ m, pendMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  mmatchIndex m ≤ ackPend (msource m) (mterm m)
-- components: msgs
invariant [ack_sent_ghost] ∀ m, sentMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  mmatchIndex m ≤ ackDel (msource m) (mterm m)
-- components: msgs, logs
invariant [ack_agree_pend] ∀ m, pendMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  currentTerm (msource m) = mterm m → 1 ≤ mmatchIndex m →
  mmatchIndex m ≤ TSeq.len (logs (msource m)) ∧
  termAt (logs (msource m)) (mmatchIndex m) = termAt (tlog (mterm m)) (mmatchIndex m)
-- components: msgs, logs
invariant [ack_agree_sent] ∀ m, sentMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  currentTerm (msource m) = mterm m → 1 ≤ mmatchIndex m →
  mmatchIndex m ≤ TSeq.len (logs (msource m)) ∧
  termAt (logs (msource m)) (mmatchIndex m) = termAt (tlog (mterm m)) (mmatchIndex m)
-- components: msgs, logs
invariant [ack_agree_sent_dur] ∀ m, sentMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  durTerm (msource m) = mterm m → 1 ≤ mmatchIndex m →
  mmatchIndex m ≤ TSeq.len (durLogEntries (msource m)) ∧
  termAt (durLogEntries (msource m)) (mmatchIndex m) = termAt (tlog (mterm m)) (mmatchIndex m)
-- components: acks, logs
invariant [ack_bound] ∀ k (t : Int), ackDel k t ≤ TSeq.len (tlog t) ∧ ackPend k t ≤ TSeq.len (tlog t)
-- components: acks
invariant [ackPend_term] ∀ k (t : Int), 0 < ackPend k t → durTerm k ≤ t ∧ t ≤ currentTerm k
-- components: acks
invariant [ackDel_term] ∀ k (t : Int), 0 < ackDel k t → t ≤ durTerm k
-- components: acks, msgs
invariant [mi_ack] ∀ L k, pcRole L = Leader → 1 ≤ matchIndex L k → matchIndex L k ≤ ackDel k (currentTerm L)
-- components: acks
invariant [mi_len] ∀ L k, pcRole L = Leader → matchIndex L k ≤ TSeq.len (logs L)
-- components: acks, logs, msgs
invariant [mi_agree] ∀ L j, pcRole L = Leader → currentTerm j = currentTerm L → 1 ≤ matchIndex L j →
  matchIndex L j ≤ TSeq.len (logs j) ∧ termAt (logs j) (matchIndex L j) = termAt (logs L) (matchIndex L j)
-- components: acks, logs, msgs
invariant [mi_agree_dur] ∀ L j, pcRole L = Leader → durTerm j = currentTerm L → 1 ≤ matchIndex L j →
  matchIndex L j ≤ TSeq.len (durLogEntries j) ∧
  termAt (durLogEntries j) (matchIndex L j) = termAt (logs L) (matchIndex L j)
-- components: acks
invariant [blk_quorum] ∀ (t p : Int), isBlocked t p → quorum (blockQ t p)
-- components: acks, logs
invariant [blk_own] ∀ (t p : Int), isBlocked t p → 1 ≤ p ∧ p ≤ TSeq.len (tlog t) ∧ termAt (tlog t) p = t
-- components: acks, votes
invariant [blk_members] ∀ (t p : Int) k, isBlocked t p → FinSet.mem k (blockQ t p) →
  t < durTerm k ∧ ackDel k t < p ∧ ackPend k t < p
-- components: acks, logs
invariant [blk_led] ∀ (t0 t n0 : Int), t0 < t → termLed t → 1 ≤ n0 → n0 ≤ TSeq.len (tlog t0) →
  termAt (tlog t0) n0 = t0 → ¬ isBlocked t0 n0 → n0 ≤ elogLen t ∧ termAt (tlog t) n0 = t0
-- components: acks, logs
invariant [ret_live] ∀ k (t p : Int), (p ≤ ackDel k t ∨ p ≤ ackPend k t) → 1 ≤ p → p ≤ TSeq.len (tlog t) →
  termAt (tlog t) p = t → ¬ isBlocked t p → p ≤ TSeq.len (logs k) ∧ termAt (logs k) p = t
-- components: acks, logs
invariant [ret_dur] ∀ k (t p : Int), p ≤ ackDel k t → 1 ≤ p → p ≤ TSeq.len (tlog t) →
  termAt (tlog t) p = t → ¬ isBlocked t p → p ≤ TSeq.len (durLogEntries k) ∧ termAt (durLogEntries k) p = t
-- components: acks, logs, votes
invariant [vote_granted] ∀ c k (t p : Int), pcRole c = Candidate → FinSet.mem k (votesGranted c) →
  t < currentTerm c → p ≤ ackDel k t → 1 ≤ p → p ≤ TSeq.len (tlog t) → termAt (tlog t) p = t →
  ¬ isBlocked t p → p ≤ TSeq.len (logs c) ∧ termAt (logs c) p = t
-- components: acks, logs, votes, msgs
invariant [vote_sent] ∀ m (t p : Int), sentMsg m → mtype m = .RequestVoteResponse → mvoteGranted m →
  t < mterm m → p ≤ ackDel (msource m) t → 1 ≤ p → p ≤ TSeq.len (tlog t) → termAt (tlog t) p = t →
  ¬ isBlocked t p → pcRole (mdest m) = Candidate → currentTerm (mdest m) = mterm m →
  p ≤ TSeq.len (logs (mdest m)) ∧ termAt (logs (mdest m)) p = t
-- components: acks, logs, votes, msgs
invariant [vote_pend] ∀ m (t p : Int), pendMsg m → mtype m = .RequestVoteResponse → mvoteGranted m →
  t < mterm m → (p ≤ ackDel (msource m) t ∨ p ≤ ackPend (msource m) t) → 1 ≤ p → p ≤ TSeq.len (tlog t) →
  termAt (tlog t) p = t → ¬ isBlocked t p → pcRole (mdest m) = Candidate → currentTerm (mdest m) = mterm m →
  p ≤ TSeq.len (logs (mdest m)) ∧ termAt (logs (mdest m)) p = t
-- components: commit, logs
invariant [cp_own] ∀ (t n : Int), cpOk t n → 1 ≤ n ∧ n ≤ TSeq.len (tlog t) ∧ termAt (tlog t) n = t
-- components: commit, acks
invariant [cp_quorum] ∀ (t n : Int), cpOk t n → ∃ Q, quorum Q ∧ ∀ k, FinSet.mem k Q → n ≤ ackDel k t
-- components: commit, logs, acks
invariant [ci_witness] ∀ i, 1 ≤ commitIndex i → ∃ (t0 n0 : Int), t0 ≤ currentTerm i ∧ cpOk t0 n0 ∧
  commitIndex i ≤ n0 ∧ termAt (logs i) (commitIndex i) = termAt (tlog t0) (commitIndex i)
-- components: commit, logs, acks
invariant [ci_dur_witness] ∀ i, 1 ≤ durCommitIndex i → ∃ (t0 n0 : Int), t0 ≤ durTerm i ∧ cpOk t0 n0 ∧
  durCommitIndex i ≤ n0 ∧ termAt (durLogEntries i) (durCommitIndex i) = termAt (tlog t0) (durCommitIndex i)
-- components: commit, logs, acks
invariant [rec_witness] ∀ c, commitHistory c → TSeq.len (centries c) = 0 ∨
  ∃ (t0 n0 : Int), t0 ≤ cterm c ∧ cpOk t0 n0 ∧ TSeq.len (centries c) ≤ n0 ∧
    ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (centries c) → TSeq.nth (centries c) k = TSeq.nth (tlog t0) k
-- components: durable
invariant [leader_durlen_le] ∀ L, pcRole L = Leader → durLogLen L ≤ TSeq.len (logs L)
-- components: durable
invariant [leader_dur_agree] ∀ L, pcRole L = Leader → 1 ≤ durLogLen L →
  termAt (durLogEntries L) (durLogLen L) = termAt (logs L) (durLogLen L)
-- components: durable, acks
invariant [cd_mi] ∀ L k, pcRole L = Leader → matchIndex L k ≤ durLogLen L
-- components: durable, logs
invariant [cd_elog] ∀ L, pcRole L = Leader → elogLen (currentTerm L) ≤ durLogLen L
-- components: durable, commit
invariant [cd_cp] ∀ L (n : Int), pcRole L = Leader → cpOk (currentTerm L) n → n ≤ durLogLen L
-- components: durable, msgs, acks
invariant [cd_ack_sent] ∀ m, sentMsg m → mtype m = .AppendEntriesResponse → msuccess m →
  pcRole (mdest m) = Leader → currentTerm (mdest m) = mterm m → mmatchIndex m ≤ durLogLen (mdest m)
-- components: durable, msgs, acks
invariant [cd_ack_pend] ∀ m, pendMsg m → mtype m = .AppendEntriesResponse → msuccess m → msource m ≠ mdest m →
  pcRole (mdest m) = Leader → currentTerm (mdest m) = mterm m → mmatchIndex m ≤ durLogLen (mdest m)
-- components: durable, msgs
invariant [cd_ack_self] ∀ m, pendMsg m → mtype m = .AppendEntriesResponse → msuccess m → msource m = mdest m →
  pcRole (mdest m) = Leader → currentTerm (mdest m) = mterm m → mmatchIndex m ≤ TSeq.len (logs (mdest m))
-- components: durable, msgs, logs
invariant [cd_ae_sent] ∀ m, sentMsg m → mtype m = .AppendEntriesRequest → pcRole (msource m) = Leader →
  currentTerm (msource m) = mterm m → mprevLogIndex m + TSeq.len (mentries m) ≤ durLogLen (msource m)

-- ===== Derived clauses (single-state) =====
-- components: votes
invariant [leader_durterm] ∀ i, pcRole i = Leader → durTerm i = currentTerm i
derive [leader_durterm] from [leader_led, led_leader_durterm, durTerm_le]
-- components: logs
invariant [logs_mono] ∀ j (k1 k2 : Int), 1 ≤ k1 → k1 ≤ k2 → k2 ≤ TSeq.len (logs j) →
  termAt (logs j) k1 ≤ termAt (logs j) k2
derive [logs_mono] from [tl_logs_led, tl_logs_nth, tlog_mono]
-- components: commit
invariant [cp_unblocked] ∀ (t n : Int), cpOk t n → ¬ isBlocked t n
derive [cp_unblocked] from [cp_quorum, blk_quorum, blk_members]

-- Safety, derived.
derive [MoreThanOneLeaderInv] from [leader_led]
derive [ElectionSafetyInv] from [leader_tlog, tl_logs_led, tl_logs_nth]
derive [LogMatchingInv] from [tl_logs_nth]
derive [NumericDomains] from [nonneg_basics, tl_logs_led, termLed_pos]
derive [LogInv] from [ci_witness, cp_own, cp_unblocked, blk_led, tl_logs_nth, tl_tlog_nth, unled_tlog, commit_le_len, elogLen_le]
derive [QuorumLogInv] from [ci_witness, cp_own, cp_quorum, cp_unblocked, ret_live, tl_logs_nth, tl_tlog_nth, commit_le_len]
derive [MoreUpToDateCorrectInv] from [ci_witness, cp_own, cp_quorum, cp_unblocked, ret_live, blk_led, tl_logs_led, tl_logs_nth, tl_tlog_led, tl_tlog_nth, tlog_mono, logs_mono, commit_le_len, elogLen_le, termLed_pos]
derive [LeaderCompletenessInv] from [rec_witness, cp_own, cp_unblocked, blk_led, elections_tlog, tl_tlog_nth, elogLen_le]
derive [CommittedIsDurableInv] from [ci_witness, cp_own, cp_unblocked, blk_led, leader_led, cd_elog, cd_cp, durLogLen_eq, elogLen_le]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem ClientRequest_blk_own (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@blk_own ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [blk_own, leader_tlog]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl t p hb
  have hlt := h_leader_tlog i hl
  by_cases hct : st.currentTerm i = t
  · subst hct
    rw [if_pos rfl]
    by_cases hp : ((st.logs i).length : ℤ) + 1 = p
    · subst hp
      refine ⟨by omega, by simp, ?_⟩
      rw [htd, hal]
    · have hb' : st.isBlocked (st.currentTerm i) p = true := by
        rw [if_neg (fun h => hp h.2)] at hb
        exact hb
      obtain ⟨h1,h2,h3⟩ := h_blk_own _ _ hb'
      rw [← hlt] at h2 h3
      refine ⟨h1, ?_, ?_⟩
      · simp; omega
      · rw [htd, hab _ _ _ h1 h2]; rw [htd] at h3; exact h3
  · rw [if_neg hct]
    rw [if_neg (fun h => hct h.1)] at hb
    exact h_blk_own t p hb

@[veil]
theorem ClientRequest_tlog_terms_le (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tlog_terms_le ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tlog_terms_le, leader_tlog]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl t k hk1 hk2
  have hlt := h_leader_tlog i hl
  by_cases hct : st.currentTerm i = t
  · subst hct
    rw [if_pos rfl] at hk2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hk2
    by_cases hk : k ≤ ((st.logs i).length : ℤ)
    · rw [htd, hab _ _ _ hk1 hk, ← htd]
      have := h_tlog_terms_le (st.currentTerm i) k hk1 (by rw [← hlt]; exact hk)
      rw [← hlt] at this
      exact this
    · have : k = ((st.logs i).length : ℤ) + 1 := by push_cast at hk2; omega
      subst this
      rw [htd, hal]
  · rw [if_neg hct] at hk2 ⊢
    exact h_tlog_terms_le t k hk1 hk2

@[veil]
theorem ClientRequest_tlog_mono (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tlog_mono ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tlog_mono, tlog_terms_le, leader_tlog]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl t k1 k2 hk1 hk12 hk2
  have hlt := h_leader_tlog i hl
  by_cases hct : st.currentTerm i = t
  · subst hct
    rw [if_pos rfl] at hk2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hk2
    by_cases hk : k2 ≤ ((st.logs i).length : ℤ)
    · rw [htd, htd, hab _ _ _ hk1 (by omega), hab _ _ _ (by omega) hk, ← htd, ← htd]
      have := h_tlog_mono (st.currentTerm i) k1 k2 hk1 hk12 (by rw [← hlt]; exact hk)
      rw [← hlt] at this
      exact this
    · have : k2 = ((st.logs i).length : ℤ) + 1 := by push_cast at hk2; omega
      subst this
      rw [htd (_ ++ _) (_ + 1), hal]
      by_cases hk' : k1 ≤ ((st.logs i).length : ℤ)
      · rw [htd, hab _ _ _ hk1 hk', ← htd]
        have := h_tlog_terms_le (st.currentTerm i) k1 hk1 (by rw [← hlt]; exact hk')
        rw [← hlt] at this
        exact this
      · have : k1 = ((st.logs i).length : ℤ) + 1 := by omega
        subst this
        rw [htd, hal]
  · rw [if_neg hct] at hk2 ⊢
    exact h_tlog_mono t k1 k2 hk1 hk12 hk2

@[veil]
theorem ClientRequest_terms_le_current (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@terms_le_current ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [terms_le_current]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl j k hk1 hk2
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hk2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hk2
    by_cases hk : k ≤ ((st.logs i).length : ℤ)
    · rw [htd, hab _ _ _ hk1 hk, ← htd]
      exact h_terms_le_current i k hk1 hk
    · have : k = ((st.logs i).length : ℤ) + 1 := by push_cast at hk2; omega
      subst this
      rw [htd, hal]
  · rw [if_neg hij] at hk2 ⊢
    exact h_terms_le_current j k hk1 hk2

@[veil]
theorem ClientRequest_tl_logs_led (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tl_logs_led ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tl_logs_led, leader_tlog, leader_led]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl j n hn1 hn2
  have hlt := h_leader_tlog i hl
  have hled := (h_leader_led i hl).1
  have mono : ∀ (u m : ℤ), m ≤ ((st.tlog u).length : ℤ) → m ≤ ((if st.currentTerm i = u then st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)] else st.tlog u).length : ℤ) := by
    intro u m h
    by_cases hu : st.currentTerm i = u
    · subst hu
      rw [if_pos rfl]
      rw [← hlt] at h
      simp only [List.length_append, List.length_cons, List.length_nil]
      push_cast
      omega
    · rw [if_neg hu]; exact h
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hn2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn2
    by_cases hk : n ≤ ((st.logs i).length : ℤ)
    · rw [htd, hab _ _ _ hn1 hk, ← htd]
      obtain ⟨h1, h2⟩ := h_tl_logs_led i n hn1 hk
      exact ⟨h1, mono _ _ h2⟩
    · have : n = ((st.logs i).length : ℤ) + 1 := by push_cast at hn2; omega
      subst this
      rw [htd, hal]
      refine ⟨hled, ?_⟩
      rw [if_pos rfl]
      simp
  · rw [if_neg hij] at hn2 ⊢
    obtain ⟨h1, h2⟩ := h_tl_logs_led j n hn1 hn2
    exact ⟨h1, mono _ _ h2⟩

@[veil]
theorem ClientRequest_tl_tlog_led (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tl_tlog_led ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tl_tlog_led, leader_tlog, leader_led]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl s n hn1 hn2
  have hlt := h_leader_tlog i hl
  have hled := (h_leader_led i hl).1
  have mono : ∀ (u m : ℤ), m ≤ ((st.tlog u).length : ℤ) → m ≤ ((if st.currentTerm i = u then st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)] else st.tlog u).length : ℤ) := by
    intro u m h
    by_cases hu : st.currentTerm i = u
    · subst hu
      rw [if_pos rfl]
      rw [← hlt] at h
      simp only [List.length_append, List.length_cons, List.length_nil]
      push_cast
      omega
    · rw [if_neg hu]; exact h
  by_cases hcs : st.currentTerm i = s
  · subst hcs
    rw [if_pos rfl] at hn2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn2
    by_cases hk : n ≤ ((st.logs i).length : ℤ)
    · rw [htd, hab _ _ _ hn1 hk, ← htd]
      obtain ⟨h1, h2⟩ := h_tl_tlog_led (st.currentTerm i) n hn1 (by rw [← hlt]; exact hk)
      rw [← hlt] at h1 h2
      exact ⟨h1, mono _ _ h2⟩
    · have : n = ((st.logs i).length : ℤ) + 1 := by push_cast at hn2; omega
      subst this
      rw [htd, hal]
      refine ⟨hled, ?_⟩
      rw [if_pos rfl]
      simp
  · rw [if_neg hcs] at hn2 ⊢
    obtain ⟨h1, h2⟩ := h_tl_tlog_led s n hn1 hn2
    exact ⟨h1, mono _ _ h2⟩

@[veil]
theorem ClientRequest_tl_logs_nth (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tl_logs_nth ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tl_logs_nth, tl_logs_led, leader_tlog, leader_led]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl j n k hk1 hkn hn2
  have hlt := h_leader_tlog i hl
  have hled := (h_leader_led i hl).1
  have key : ∀ (u m : ℤ), 1 ≤ m → m ≤ ((st.tlog u).length : ℤ) → listNth (if st.currentTerm i = u then st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)] else st.tlog u) m = listNth (st.tlog u) m := by
    intro u m h1 h
    by_cases hu : st.currentTerm i = u
    · subst hu
      rw [if_pos rfl]
      rw [← hlt] at h ⊢
      exact hab _ _ _ h1 h
    · rw [if_neg hu]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at hn2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn2
    by_cases hn : n ≤ ((st.logs i).length : ℤ)
    · have hu : th.termAt (st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)]) n = th.termAt (st.logs i) n := by
        rw [htd, htd, hab _ _ _ (by omega) hn]
      rw [hu, hab _ _ _ hk1 (by omega)]
      obtain ⟨h1, h2⟩ := h_tl_logs_led i n (by omega) hn
      rw [key _ _ hk1 (by omega)]
      exact h_tl_logs_nth i n k hk1 hkn hn
    · have : n = ((st.logs i).length : ℤ) + 1 := by push_cast at hn2; omega
      subst this
      have hu : th.termAt (st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)]) (((st.logs i).length : ℤ) + 1) = st.currentTerm i := by
        rw [htd, hal]
      rw [hu, if_pos rfl]
  · rw [if_neg hij] at hn2 ⊢
    obtain ⟨h1, h2⟩ := h_tl_logs_led j n (by omega) hn2
    rw [key _ _ hk1 (by omega)]
    exact h_tl_logs_nth j n k hk1 hkn hn2

@[veil]
theorem ClientRequest_tl_tlog_nth (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (i : server),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClientRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub i)
        (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub)
        (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tl_tlog_nth ρ σ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tl_tlog_nth, tl_tlog_led, leader_tlog]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hl s n k hk1 hkn hn2
  have hlt := h_leader_tlog i hl
  have key : ∀ (u m : ℤ), 1 ≤ m → m ≤ ((st.tlog u).length : ℤ) → listNth (if st.currentTerm i = u then st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)] else st.tlog u) m = listNth (st.tlog u) m := by
    intro u m h1 h
    by_cases hu : st.currentTerm i = u
    · subst hu
      rw [if_pos rfl]
      rw [← hlt] at h ⊢
      exact hab _ _ _ h1 h
    · rw [if_neg hu]
  by_cases hcs : st.currentTerm i = s
  · subst hcs
    rw [if_pos rfl] at hn2 ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at hn2
    by_cases hn : n ≤ ((st.logs i).length : ℤ)
    · have hn' : n ≤ ((st.tlog (st.currentTerm i)).length : ℤ) := by rw [← hlt]; exact hn
      have hu : th.termAt (st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)]) n = th.termAt (st.tlog (st.currentTerm i)) n := by
        rw [htd, htd, hab _ _ _ (by omega) hn, hlt]
      obtain ⟨h1, h2⟩ := h_tl_tlog_led (st.currentTerm i) n (by omega) hn'
      rw [hu, hab _ _ _ hk1 (by omega), key _ _ hk1 (by omega), hlt]
      exact h_tl_tlog_nth (st.currentTerm i) n k hk1 hkn hn'
    · have : n = ((st.logs i).length : ℤ) + 1 := by push_cast at hn2; omega
      subst this
      have hu : th.termAt (st.logs i ++ [({ term := st.currentTerm i, kind := .ValueEntry, val := 0 } : etcd_raft_v0.Entry)]) (((st.logs i).length : ℤ) + 1) = st.currentTerm i := by
        rw [htd, hal]
      rw [hu, if_pos rfl]
  · rw [if_neg hcs] at hn2 ⊢
    obtain ⟨h1, h2⟩ := h_tl_tlog_led s n (by omega) hn2
    rw [key _ _ hk1 (by omega)]
    exact h_tl_tlog_nth s n k hk1 hkn hn2

@[veil]
theorem Receive_NoConflictAppendEntriesRequest_tl_logs_nth (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ]
    [Receive_NoConflictAppendEntriesRequest_dec_0 :
      veil_delta%
        @etcd_raft_v7.Receive_NoConflictAppendEntriesRequest._veil_dec_type_0 server (Finset server)
          (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet electionSet χ
          (@_root_.etcd_raft_v7.proof_inst.lq) χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Receive_NoConflictAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub Receive_NoConflictAppendEntriesRequest_dec_0)
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
        ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@tl_logs_nth ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  obtain ⟨-, -, -, -, -, -, -, hqi, -, -, hcl, hcr, hsl, hsl0, hse, hta, hlt⟩ := has
  intro hsent hty hle heq hrole hlogok hne hci hp hnc j n k hk1 hkn hn
  by_cases hij : th.mdest m = j
  swap
  · rw [if_neg hij] at hn ⊢
    exact h_tl_logs_nth j n k hk1 hkn hn
  rw [if_pos hij] at hn ⊢
  subst hij
  generalize hsub : listSubSeq (th.mentries m) (↑(st.logs (th.mdest m)).length + 2 - (th.mprevLogIndex m + 1)) ↑(th.mentries m).length = sub at hn ⊢
  have hlenN : (((st.logs (th.mdest m)) ++ sub).length : Int) = ↑(st.logs (th.mdest m)).length + ↑sub.length := by
    simp
  have hae_len := h_ae_len m (Or.inl hsent) hty
  have hae_ent := h_ae_entries m
  by_cases hnl : n ≤ (↑(st.logs (th.mdest m)).length : Int)
  · have h1 : th.termAt (st.logs (th.mdest m) ++ sub) n = th.termAt (st.logs (th.mdest m)) n := by
      rw [hta, hta, hcl (st.logs (th.mdest m)) sub n (by omega) hnl]
    rw [h1, hcl (st.logs (th.mdest m)) sub k hk1 (by omega)]
    exact h_tl_logs_nth (th.mdest m) n k hk1 hkn hnl
  · have hsubpos : 0 ≤ ↑(th.mentries m).length + th.mprevLogIndex m - ↑(st.logs (th.mdest m)).length := by
      by_contra hcon
      have h := hsl0 (th.mentries m) (↑(st.logs (th.mdest m)).length + 2 - (th.mprevLogIndex m + 1)) ↑(th.mentries m).length (by omega)
      rw [hsub] at h
      rw [h, List.append_nil] at hn
      omega
    have hsublen : ((sub.length : Int)) = ↑(th.mentries m).length + th.mprevLogIndex m - ↑(st.logs (th.mdest m)).length := by
      have h := hsl (th.mentries m) (↑(st.logs (th.mdest m)).length + 2 - (th.mprevLogIndex m + 1)) ↑(th.mentries m).length (by omega)
      rw [hsub] at h
      omega
    have hnle : n ≤ th.mprevLogIndex m + ↑(th.mentries m).length := by omega
    have hF1 : ∀ q : Int, ↑(st.logs (th.mdest m)).length < q → q ≤ th.mprevLogIndex m + ↑(th.mentries m).length →
        listNth (st.logs (th.mdest m) ++ sub) q = listNth (st.tlog (th.mterm m)) q := by
      intro q hq1 hq2
      rw [hcr (st.logs (th.mdest m)) sub q hq1 (by omega), ← hsub,
        hse (th.mentries m) (↑(st.logs (th.mdest m)).length + 2 - (th.mprevLogIndex m + 1)) ↑(th.mentries m).length (q - ↑(st.logs (th.mdest m)).length) (by omega) (by omega)]
      have e1 : ↑(st.logs (th.mdest m)).length + 2 - (th.mprevLogIndex m + 1) + (q - ↑(st.logs (th.mdest m)).length) - 1 = q - th.mprevLogIndex m := by omega
      rw [e1, hae_ent (q - th.mprevLogIndex m) (Or.inl hsent) hty (by omega) (by omega)]
      congr 1
      omega
    have hF2 : 1 ≤ (↑(st.logs (th.mdest m)).length : Int) → th.termAt (st.logs (th.mdest m)) ↑(st.logs (th.mdest m)).length = th.termAt (st.tlog (th.mterm m)) ↑(st.logs (th.mdest m)).length := by
      intro hl1
      rcases lt_or_eq_of_le hp with hlt' | heq'
      · have h1 := hnc (↑(st.logs (th.mdest m)).length - th.mprevLogIndex m) (by omega) (by omega) (by omega)
        have e2 : th.mprevLogIndex m + 1 + (↑(st.logs (th.mdest m)).length - th.mprevLogIndex m) - 1 = ↑(st.logs (th.mdest m)).length := by omega
        rw [e2] at h1
        have h3 := hae_ent (↑(st.logs (th.mdest m)).length - th.mprevLogIndex m) (Or.inl hsent) hty (by omega) (by omega)
        rw [show th.mprevLogIndex m + (↑(st.logs (th.mdest m)).length - th.mprevLogIndex m) = ↑(st.logs (th.mdest m)).length by omega] at h3
        rw [hta, hta, h1, h3]
      · obtain ⟨_, _, h⟩ := hlogok (by omega)
        have h' := h_ae_prevterm m (Or.inl hsent) hty (by omega)
        rw [← heq']
        exact h.symm.trans h'
    have hF3 : ∀ q : Int, 1 ≤ q → q ≤ ↑(st.logs (th.mdest m)).length → listNth (st.logs (th.mdest m)) q = listNth (st.tlog (th.mterm m)) q := by
      intro q hq1 hq2
      rw [h_tl_logs_nth (th.mdest m) ↑(st.logs (th.mdest m)).length q hq1 hq2 le_rfl, hF2 (by omega)]
      exact (h_tl_tlog_nth (th.mterm m) ↑(st.logs (th.mdest m)).length q hq1 hq2 (by omega)).symm
    have hF4 : ∀ q : Int, 1 ≤ q → q ≤ n → listNth (st.logs (th.mdest m) ++ sub) q = listNth (st.tlog (th.mterm m)) q := by
      intro q hq1 hq2
      by_cases hq : q ≤ ↑(st.logs (th.mdest m)).length
      · rw [hcl (st.logs (th.mdest m)) sub q hq1 hq]
        exact hF3 q hq1 hq
      · exact hF1 q (by omega) (by omega)
    have hT : th.termAt (st.logs (th.mdest m) ++ sub) n = th.termAt (st.tlog (th.mterm m)) n := by
      rw [hta, hta, hF4 n (by omega) le_rfl]
    rw [hT, hF4 k hk1 hkn]
    exact h_tl_tlog_nth (th.mterm m) n k hk1 hkn (by omega)

@[veil]
theorem MoreUpToDateCorrectInv_derived (ρ : Type) (σ : Type) (server : Type) [server_dec_eq : DecidableEq.{1} server]
    [server_inhabited : Inhabited.{1} server] (role : Type) [role_dec_eq : DecidableEq.{1} role]
    [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (commitRec : Type)
    [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec] (electionRec : Type)
    [electionRec_dec_eq : DecidableEq.{1} electionRec] [electionRec_inhabited : Inhabited.{1} electionRec]
    (commitSet : Type) [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet]
    (electionSet : Type) [electionSet_dec_eq : DecidableEq.{1} electionSet]
    [electionSet_inhabited : Inhabited.{1} electionSet] [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
          role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
          commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
          commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
          ρ_sub th) →
        (@ci_witness ρ σ server server_dec_eq server_inhabited (Finset server)
            (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
            (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
            (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
            role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
            commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
            (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
            commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
            χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@cp_own ρ σ server server_dec_eq server_inhabited (Finset server)
              (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
              (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
              (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
              role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
              commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
              (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
              commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed
              elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@cp_quorum ρ σ server server_dec_eq server_inhabited (Finset server)
                (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
                role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
                commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed
                elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@cp_unblocked ρ σ server server_dec_eq server_inhabited (Finset server)
                  (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                  (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                  (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited)
                  role role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec
                  commitRec_dec_eq commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                  (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq)
                  commitSet commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                  committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ret_live ρ σ server server_dec_eq server_inhabited (Finset server)
                    (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                    (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                    (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited)
                    role role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec
                    commitRec_dec_eq commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                    (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq)
                    commitSet commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                    committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@blk_led ρ σ server server_dec_eq server_inhabited (Finset server)
                      (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                      (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                      (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited)
                      role role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec
                      commitRec_dec_eq commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                      (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq)
                      commitSet commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                      electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@tl_logs_led ρ σ server server_dec_eq server_inhabited (Finset server)
                        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                        (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited role_Enum
                        message message_dec_eq message_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                        electionRec electionRec_dec_eq electionRec_inhabited
                        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq)
                        commitSet commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                        electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@tl_logs_nth ρ σ server server_dec_eq server_inhabited (Finset server)
                          (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                          (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                          (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                          (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited role_Enum
                          message message_dec_eq message_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                          electionRec electionRec_dec_eq electionRec_inhabited
                          (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq)
                          commitSet commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq
                          electionSet_inhabited committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@tl_tlog_led ρ σ server server_dec_eq server_inhabited (Finset server)
                            (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                            (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                            (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                            (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited role_Enum
                            message message_dec_eq message_inhabited commitRec commitRec_dec_eq commitRec_inhabited
                            electionRec electionRec_dec_eq electionRec_inhabited
                            (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                            (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq commitSet_inhabited
                            electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@tl_tlog_nth ρ σ server server_dec_eq server_inhabited (Finset server)
                              (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                              (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                              (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                              (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited
                              role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                              commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                              (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                              (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq commitSet_inhabited
                              electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@tlog_mono ρ σ server server_dec_eq server_inhabited (Finset server)
                                (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                                (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited
                                role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                                commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq commitSet_inhabited
                                electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@logs_mono ρ σ server server_dec_eq server_inhabited (Finset server)
                                  (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                  (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
                                  (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                  (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited
                                  role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                                  commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                  (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                  (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq commitSet_inhabited
                                  electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                (@commit_le_len ρ σ server server_dec_eq server_inhabited (Finset server)
                                    (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                    (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server)
                                    (List etcd_raft_v0.Entry) (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                    (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited
                                    role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                                    commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                    (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                    (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq commitSet_inhabited
                                    electionSet electionSet_dec_eq electionSet_inhabited committed elected χ χ_rep
                                    χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@elogLen_le ρ σ server server_dec_eq server_inhabited (Finset server)
                                      (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                      (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server)
                                      (List etcd_raft_v0.Entry) (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                      (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq role_inhabited
                                      role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
                                      commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
                                      (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                      (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq
                                      commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed
                                      elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@termLed_pos ρ σ server server_dec_eq server_inhabited (Finset server)
                                        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server)
                                        (List etcd_raft_v0.Entry) (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq
                                        role_inhabited role_Enum message message_dec_eq message_inhabited commitRec
                                        commitRec_dec_eq commitRec_inhabited electionRec electionRec_dec_eq
                                        electionRec_inhabited (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq
                                        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                                        committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@MoreUpToDateCorrectInv ρ σ server server_dec_eq server_inhabited (Finset server)
                                        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server)
                                        (List etcd_raft_v0.Entry) (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role role_dec_eq
                                        role_inhabited role_Enum message message_dec_eq message_inhabited commitRec
                                        commitRec_dec_eq commitRec_inhabited electionRec electionRec_dec_eq
                                        electionRec_inhabited (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq)
                                        (@_root_.etcd_raft_v7.proof_inst.lq) commitSet commitSet_dec_eq
                                        commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited
                                        committed elected χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨-, -, -, -, -, -, -, hqi, -, -, -, -, -, -, -, hta, hlt⟩ := has
  intro hqQ hrank j
  have hpos : ∀ t, st.termLed t = true → 1 ≤ t := fun t h => (h_termLed_pos t h).1
  have hlast : ∀ l : List Entry, 1 ≤ (l.length : Int) → th.lastTermOf l = th.termAt l l.length := by
    intro l hl
    rw [hlt l, if_neg]
    intro h
    subst h
    simp at hl
  have hcl := h_commit_le_len j
  by_cases hc : 1 ≤ st.commitIndex j
  swap
  · exact ⟨by omega, fun k hk1 hk2 => by omega⟩
  obtain ⟨t0, ht0, n0, hcp, hn0, hterm⟩ := h_ci_witness j hc
  obtain ⟨hn0pos, hn0len, hn0t⟩ := h_cp_own t0 n0 hcp
  obtain ⟨Q1, hq1, hack⟩ := h_cp_quorum t0 n0 hcp
  obtain ⟨k, hkQ0, hkQ1⟩ := hqi _ Q1 hqQ hq1
  have hnb := h_cp_unblocked t0 n0 hcp
  obtain ⟨hkn, hkt⟩ := h_ret_live k t0 n0 (Or.inl (hack k hkQ1)) hn0pos hn0len hn0t hnb
  have hrk := hrank k hkQ0
  have hled0 : st.termLed t0 = true := by
    have := (h_tl_tlog_led t0 n0 hn0pos hn0len).1
    rwa [hn0t] at this
  have ht0pos := hpos t0 hled0
  have hlastk := hlast (st.logs k) (by omega)
  have hmonok := h_logs_mono k n0 (st.logs k).length hn0pos hkn le_rfl
  have key : n0 ≤ ((st.logs i).length : Int) ∧ th.termAt (st.logs i) n0 = t0 := by
    rcases hrk with hlt' | ⟨heq, hle⟩
    · have hN1 : 1 ≤ ((st.logs i).length : Int) := by
        by_contra hcon
        have hnil : st.logs i = [] := List.length_eq_zero_iff.mp (by omega)
        have hz : th.lastTermOf (st.logs i) = 0 := by rw [hlt, if_pos hnil]
        omega
      have hTi := hlast (st.logs i) hN1
      obtain ⟨T', hT'⟩ : ∃ T', T' = th.termAt (st.logs i) (st.logs i).length := ⟨_, rfl⟩
      obtain ⟨hledT, hlenT⟩ := h_tl_logs_led i _ hN1 le_rfl
      rw [← hT'] at hledT hlenT
      have hlt0 : t0 < T' := by omega
      obtain ⟨hn0e, hn0T⟩ := h_blk_led t0 T' n0 hlt0 hledT hn0pos hn0len hn0t hnb
      have hel := (h_elogLen_le T').2
      have h2 := h_tl_logs_nth i (st.logs i).length (st.logs i).length hN1 le_rfl le_rfl
      rw [← hT'] at h2
      have hn0le : n0 ≤ ((st.logs i).length : Int) := by
        by_contra hcon
        have h1 := h_tlog_mono T' (st.logs i).length n0 hN1 (by omega) (by omega)
        have h3 : th.termAt (st.tlog T') (st.logs i).length = T' := by
          rw [hta, ← h2, ← hta]; exact hT'.symm
        omega
      refine ⟨hn0le, ?_⟩
      have h4 := h_tl_logs_nth i (st.logs i).length n0 hn0pos hn0le le_rfl
      rw [← hT'] at h4
      rw [hta, h4, ← hta]
      exact hn0T
    · have hM1 : 1 ≤ ((st.logs k).length : Int) := by omega
      have hN1 : 1 ≤ ((st.logs i).length : Int) := by omega
      refine ⟨by omega, ?_⟩
      have hLi := hlast (st.logs i) hN1
      have e1 := h_tl_logs_nth k (st.logs k).length n0 hn0pos hkn le_rfl
      have e2 := h_tl_logs_nth i (st.logs i).length n0 hn0pos (by omega) le_rfl
      have e3 : th.termAt (st.logs i) (st.logs i).length = th.termAt (st.logs k) (st.logs k).length := by omega
      rw [← e3] at e1
      rw [hta, e2, ← e1, ← hta]
      exact hkt
  obtain ⟨hn0N, hterm0⟩ := key
  refine ⟨by omega, fun kk hk1 hk2 => ?_⟩
  have a1 := h_tl_logs_nth i n0 kk hk1 (by omega) hn0N
  rw [hterm0] at a1
  have a2 := h_tl_logs_nth j (st.commitIndex j) kk hk1 hk2 hcl
  rw [hterm] at a2
  have a3 := h_tl_tlog_nth t0 (st.commitIndex j) kk hk1 hk2 (by omega)
  exact a1.trans (a3.trans a2.symm)

@[veil]
theorem Receive_AppendEntriesAlreadyDone_ret_live (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ]
    [Receive_AppendEntriesAlreadyDone_dec_0 :
      veil_delta%
        @etcd_raft_v7.Receive_AppendEntriesAlreadyDone._veil_dec_type_0 server (Finset server) (List etcd_raft_v0.Entry)
          role message commitRec electionRec commitSet electionSet χ χ_rep (@_root_.etcd_raft_v7.proof_inst.lq)] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Receive_AppendEntriesAlreadyDone.ext ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub Receive_AppendEntriesAlreadyDone_dec_0)
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
        ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ret_live ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ret_live, ae_led, ae_len, ae_entries, ae_prevterm, hb_shape, ae_prev_nonneg, ci_witness, cp_own, cp_unblocked, blk_led, elogLen_le, tl_logs_nth, tl_tlog_nth, commit_le_len]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hsent htype hle heq hrole hlogok hguard
  have hnc := h_commit_le_len (th.mdest m)
  have hci := h_ci_witness (th.mdest m)
  obtain ⟨oc, hoc_eq⟩ : ∃ oc : ℤ, st.commitIndex (th.mdest m) = oc := ⟨_, rfl⟩
  rw [hoc_eq] at hnc hci hguard
  suffices key : ∃ p0 : ℤ, p0 = (if th.msubtype m = SubKind.Heartbeat ∨ oc < th.mprevLogIndex m + 1 then th.mprevLogIndex m + ↑(th.mentries m).length else oc) ∧ p0 ≤ ↑(st.logs (th.mdest m)).length ∧ ∀ k : ℤ, 1 ≤ k → k ≤ p0 → listNth (st.logs (th.mdest m)) k = listNth (st.tlog (th.mterm m)) k by
    obtain ⟨p0, hp0, hlen0, hag⟩ := key
    rw [hoc_eq]
    rw [← hp0]
    intro k t p hp h1 h2 h3 h4
    by_cases hcond : th.mdest m = k ∧ st.currentTerm (th.mdest m) = t
    · rw [if_pos hcond] at hp
      rcases hp with hp | hp
      · exact h_ret_live k t p (Or.inl hp) h1 h2 h3 h4
      · by_cases hcmp : st.ackPend (th.mdest m) (st.currentTerm (th.mdest m)) ≤ p0
        · rw [if_pos hcmp] at hp
          obtain ⟨hk, ht⟩ := hcond
          subst hk
          have htm : th.mterm m = t := heq.trans ht
          subst htm
          refine ⟨by omega, ?_⟩
          rw [htd, hag p h1 hp, ← htd, h3]
        · rw [if_neg hcmp] at hp
          obtain ⟨hk, ht⟩ := hcond
          subst hk
          subst ht
          exact h_ret_live _ _ p (Or.inr hp) h1 h2 h3 h4
    · rw [if_neg hcond] at hp
      rcases hp with hp | hp
      · exact h_ret_live k t p (Or.inl hp) h1 h2 h3 h4
      · exact h_ret_live k t p (Or.inr hp) h1 h2 h3 h4
  refine ⟨_, rfl, ?_⟩
  have hnn := h_ae_prev_nonneg m (Or.inl hsent) htype
  have hlen := h_ae_len m (Or.inl hsent) htype
  by_cases hhb : th.msubtype m = SubKind.Heartbeat
  · obtain ⟨hp, hl0⟩ := h_hb_shape m (Or.inl hsent) htype hhb
    rw [if_pos (Or.inl hhb), hl0]
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    exact ⟨by omega, fun k h1 h2 => by omega⟩
  by_cases hoc : oc < th.mprevLogIndex m + 1
  · rw [if_pos (Or.inr hoc)]
    have hg : th.mentries m = [] ∨ (¬th.mentries m = [] ∧ th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ ↑(th.mentries m).length → th.mprevLogIndex m + 1 + k ≤ ↑(List.length (st.logs (th.mdest m))) + 1 → (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m + 1 + k - 1)).term = (listNth (th.mentries m) k).term) := by
      rcases hguard with h | ⟨_, h⟩
      · exfalso; omega
      · exact h
    rcases hg with he | ⟨hne, hP, hpl, hnc2⟩
    · rw [he]
      simp only [List.length_nil, Nat.cast_zero, add_zero]
      rw [he] at hlen
      simp only [List.length_nil, Nat.cast_zero, add_zero] at hlen
      by_cases hp0 : th.mprevLogIndex m = 0
      · exact ⟨by omega, fun k h1 h2 => by omega⟩
      · obtain ⟨hpos, hpl, hpt⟩ := hlogok hp0
        have hpt2 := h_ae_prevterm m (Or.inl hsent) htype hpos
        refine ⟨hpl, fun k h1 h2 => ?_⟩
        have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m) := by
          rw [← hpt, hpt2]
        rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hpl, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
    · have hlpos : 0 < (th.mentries m).length := List.length_pos_of_ne_nil hne
      have e1 := hnc2 (th.mentries m).length (by omega) le_rfl (by omega)
      have e2 := h_ae_entries m (th.mentries m).length (Or.inl hsent) htype (by omega) le_rfl
      have e3 : th.mprevLogIndex m + 1 + ↑(th.mentries m).length - 1 = th.mprevLogIndex m + ↑(th.mentries m).length := by omega
      rw [e3, e2] at e1
      have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m + ↑(th.mentries m).length) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length) := by
        rw [htd, htd]; exact e1
      refine ⟨hP, fun k h1 h2 => ?_⟩
      rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hP, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
  rw [if_neg (fun h => h.elim hhb hoc)]
  refine ⟨hnc, ?_⟩
  by_cases hoc0 : oc < 1
  · intro k h1 h2; exfalso; omega
  · obtain ⟨t0, ht0, n0, hcp, hocn, hterm0⟩ := hci (by omega)
    obtain ⟨hn1, hn2, hn3⟩ := h_cp_own t0 n0 hcp
    have hunb := h_cp_unblocked t0 n0 hcp
    have htt : ∀ k : ℤ, 1 ≤ k → k ≤ oc → listNth (st.tlog (th.mterm m)) k = listNth (st.tlog t0) k := by
      intro k h1 h2
      rcases lt_or_eq_of_le (show t0 ≤ th.mterm m from heq ▸ ht0) with hlt | heq0
      · obtain ⟨hel, hterm'⟩ := h_blk_led t0 (th.mterm m) n0 hlt (h_ae_led m (Or.inl hsent) htype).1 hn1 hn2 hn3 hunb
        have hel2 := (h_elogLen_le (th.mterm m)).2
        rw [h_tl_tlog_nth (th.mterm m) n0 k h1 (by omega) (by omega), hterm']
      · rw [heq0]
    intro k h1 h2
    rw [htt k h1 h2, h_tl_logs_nth (th.mdest m) _ k h1 h2 hnc, hterm0]
    exact (h_tl_tlog_nth t0 _ k h1 h2 (by omega)).symm

@[veil]
theorem Receive_AppendEntriesAlreadyDone_ci_witness (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ]
    [Receive_AppendEntriesAlreadyDone_dec_0 :
      veil_delta%
        @etcd_raft_v7.Receive_AppendEntriesAlreadyDone._veil_dec_type_0 server (Finset server) (List etcd_raft_v0.Entry)
          role message commitRec electionRec commitSet electionSet χ χ_rep (@_root_.etcd_raft_v7.proof_inst.lq)] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Receive_AppendEntriesAlreadyDone.ext ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub Receive_AppendEntriesAlreadyDone_dec_0)
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
        ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ci_witness ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ci_witness, ae_commit, hb_agree, ae_len, ae_entries, ae_prevterm, ae_prev_nonneg, cp_own, tl_logs_nth, tl_tlog_nth, commit_le_len]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,-,-,-,htd,-⟩ := has
  intro hsent htype hle heq hrole hlogok hguard
  have hnc := h_commit_le_len (th.mdest m)
  have hci := h_ci_witness (th.mdest m)
  obtain ⟨oc, hoc_eq⟩ : ∃ oc : ℤ, st.commitIndex (th.mdest m) = oc := ⟨_, rfl⟩
  rw [hoc_eq] at hnc hci hguard ⊢
  have hnn := h_ae_prev_nonneg m (Or.inl hsent) htype
  have hlen := h_ae_len m (Or.inl hsent) htype
  by_cases hA : th.mprevLogIndex m + 1 ≤ oc
  · rw [if_pos hA]
    by_cases hhb : th.msubtype m = SubKind.Heartbeat
    · rw [if_pos hhb]
      intro i
      by_cases hdi : th.mdest m = i
      · subst hdi
        rw [if_pos (rfl : th.mdest m = th.mdest m)]
        by_cases hmc : oc ≤ th.mcommitIndex m
        · rw [if_pos hmc]
          intro h1
          obtain ⟨hl1, t0, ht0, n0, hcp, hmcn, hterm⟩ := h_ae_commit m (Or.inl hsent) htype h1
          obtain ⟨hl2, hag⟩ := h_hb_agree m (Or.inl hsent) htype hhb heq.symm h1
          exact ⟨t0, le_of_le_of_eq ht0 heq, n0, hcp, hmcn, by rw [hag, hterm]⟩
        · rw [if_neg hmc]; exact hci
      · rw [if_neg hdi]; exact h_ci_witness i
    · rw [if_neg hhb]; exact h_ci_witness
  · rw [if_neg hA]
    have hoc : oc < th.mprevLogIndex m + 1 := by omega
    have keyP : th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(st.logs (th.mdest m)).length ∧ ∀ k : ℤ, 1 ≤ k → k ≤ th.mprevLogIndex m + ↑(th.mentries m).length → listNth (st.logs (th.mdest m)) k = listNth (st.tlog (th.mterm m)) k := by
      have hg : th.mentries m = [] ∨ (¬th.mentries m = [] ∧ th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ ↑(th.mentries m).length → th.mprevLogIndex m + 1 + k ≤ ↑(List.length (st.logs (th.mdest m))) + 1 → (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m + 1 + k - 1)).term = (listNth (th.mentries m) k).term) := by
        rcases hguard with h | ⟨_, h⟩
        · exfalso; omega
        · exact h
      rcases hg with he | ⟨hne, hP, hpl, hnc2⟩
      · rw [he]
        simp only [List.length_nil, Nat.cast_zero, add_zero]
        rw [he] at hlen
        simp only [List.length_nil, Nat.cast_zero, add_zero] at hlen
        by_cases hp0 : th.mprevLogIndex m = 0
        · exact ⟨by omega, fun k h1 h2 => by omega⟩
        · obtain ⟨hpos, hpl, hpt⟩ := hlogok hp0
          have hpt2 := h_ae_prevterm m (Or.inl hsent) htype hpos
          refine ⟨hpl, fun k h1 h2 => ?_⟩
          have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m) := by
            rw [← hpt, hpt2]
          rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hpl, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
      · have hlpos : 0 < (th.mentries m).length := List.length_pos_of_ne_nil hne
        have e1 := hnc2 (th.mentries m).length (by omega) le_rfl (by omega)
        have e2 := h_ae_entries m (th.mentries m).length (Or.inl hsent) htype (by omega) le_rfl
        have e3 : th.mprevLogIndex m + 1 + ↑(th.mentries m).length - 1 = th.mprevLogIndex m + ↑(th.mentries m).length := by omega
        rw [e3, e2] at e1
        have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m + ↑(th.mentries m).length) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length) := by
          rw [htd, htd]; exact e1
        refine ⟨hP, fun k h1 h2 => ?_⟩
        rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hP, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
    have main : ∀ cand : ℤ, cand ≤ th.mcommitIndex m → cand ≤ th.mprevLogIndex m + ↑(th.mentries m).length → 1 ≤ cand → ∃ t0, t0 ≤ st.currentTerm (th.mdest m) ∧ ∃ x, st.cpOk t0 x = true ∧ cand ≤ x ∧ th.termAt (st.logs (th.mdest m)) cand = th.termAt (st.tlog t0) cand := by
      intro cand hcm hcP h1
      obtain ⟨hl1, t0, ht0, n0, hcp, hmcn, hterm⟩ := h_ae_commit m (Or.inl hsent) htype (by omega)
      obtain ⟨hn1, hn2, hn3⟩ := h_cp_own t0 n0 hcp
      have hTT : ∀ k : ℤ, 1 ≤ k → k ≤ th.mcommitIndex m → listNth (st.tlog (th.mterm m)) k = listNth (st.tlog t0) k := by
        intro k h1 h2
        rw [h_tl_tlog_nth (th.mterm m) _ k h1 h2 hl1, hterm]
        exact (h_tl_tlog_nth t0 _ k h1 h2 (by omega)).symm
      refine ⟨t0, le_of_le_of_eq ht0 heq, n0, hcp, by omega, ?_⟩
      rw [htd, htd, keyP.2 cand h1 hcP, hTT cand h1 hcm]
    intro i
    by_cases hdi : th.mdest m = i
    · subst hdi
      rw [if_pos (rfl : th.mdest m = th.mdest m)]
      by_cases hmc : th.mcommitIndex m ≤ th.mprevLogIndex m + ↑(th.mentries m).length
      · rw [if_pos hmc]
        by_cases hcc : oc ≤ th.mcommitIndex m
        · rw [if_pos hcc]
          exact fun h1 => main _ le_rfl hmc h1
        · rw [if_neg hcc]; exact hci
      · rw [if_neg hmc]
        by_cases hcc : oc ≤ th.mprevLogIndex m + ↑(th.mentries m).length
        · rw [if_pos hcc]
          exact fun h1 => main _ (by omega) le_rfl h1
        · rw [if_neg hcc]; exact hci
    · rw [if_neg hdi]; exact h_ci_witness i

@[veil]
theorem Receive_AppendEntriesAlreadyDone_rec_witness (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ]
    [Receive_AppendEntriesAlreadyDone_dec_0 :
      veil_delta%
        @etcd_raft_v7.Receive_AppendEntriesAlreadyDone._veil_dec_type_0 server (Finset server) (List etcd_raft_v0.Entry)
          role message commitRec electionRec commitSet electionSet χ χ_rep (@_root_.etcd_raft_v7.proof_inst.lq)] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Receive_AppendEntriesAlreadyDone.ext ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub Receive_AppendEntriesAlreadyDone_dec_0)
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
        ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@rec_witness ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rec_witness, ci_witness, ae_commit, hb_agree, ae_len, ae_entries, ae_prevterm, ae_prev_nonneg, cp_own, tl_logs_nth, tl_tlog_nth, commit_le_len, nonneg_basics]
  obtain ⟨-,hins,-,-,-,hcr,-,-,hab,hal,-,-,hsl,-,hse,htd,-⟩ := has
  intro hsent htype hle heq hrole hlogok hguard
  have hnc := h_commit_le_len (th.mdest m)
  obtain ⟨oc, hoc_eq⟩ : ∃ oc : ℤ, st.commitIndex (th.mdest m) = oc := ⟨_, rfl⟩
  have hoc0 : 0 ≤ oc := by
    have := (h_nonneg_basics.1 (th.mdest m)).2.1
    rw [hoc_eq] at this; exact this
  rw [hoc_eq] at hnc hguard ⊢
  have hnn := h_ae_prev_nonneg m (Or.inl hsent) htype
  have hlen := h_ae_len m (Or.inl hsent) htype
  have fin : ∀ c' : ℤ, oc < c' → (∃ t0, t0 ≤ st.currentTerm (th.mdest m) ∧ ∃ x, st.cpOk t0 x = true ∧ c' ≤ x ∧ ∀ k : ℤ, 1 ≤ k → k ≤ c' → listNth (st.logs (th.mdest m)) k = listNth (st.tlog t0) k) → ∀ c : commitRec, FinSet.mem c (FinSet.insert (th.makeCommit (th.mdest m) (st.currentTerm (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 c')) st.commits) = true → th.centries c = [] ∨ ∃ t0 ≤ th.cterm c, ∃ x, st.cpOk t0 x = true ∧ ↑(th.centries c).length ≤ x ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ ↑(th.centries c).length → listNth (th.centries c) k = listNth (st.tlog t0) k := by
    intro c' hlt hw c hc
    rw [hins] at hc
    rcases hc with hc | hc
    · subst hc
      obtain ⟨hcs, hct, hce⟩ := hcr (th.mdest m) (st.currentTerm (th.mdest m)) (listSubSeq (st.logs (th.mdest m)) 1 c')
      rw [hct, hce]
      right
      obtain ⟨t0, ht0, x, hcp, hcx, hag⟩ := hw
      have hlsub := hsl (st.logs (th.mdest m)) 1 c' (by omega)
      refine ⟨t0, ht0, x, hcp, ?_, ?_⟩
      · rw [hlsub]; omega
      · intro k h1 h2
        rw [hlsub] at h2
        rw [hse _ _ _ k h1 (by omega), show (1:ℤ) + k - 1 = k by omega]
        exact hag k h1 (by omega)
    · exact h_rec_witness c hc
  by_cases hA : th.mprevLogIndex m + 1 ≤ oc
  · rw [if_pos hA]
    by_cases hhb : th.msubtype m = SubKind.Heartbeat
    · rw [if_pos hhb]
      by_cases hmc : oc ≤ th.mcommitIndex m
      · rw [if_pos hmc]
        by_cases hlt : oc < th.mcommitIndex m
        · rw [if_pos hlt]
          apply fin _ hlt
          obtain ⟨hl1, t0, ht0, n0, hcp, hmcn, hterm⟩ := h_ae_commit m (Or.inl hsent) htype (by omega)
          obtain ⟨hl2, hag⟩ := h_hb_agree m (Or.inl hsent) htype hhb heq.symm (by omega)
          obtain ⟨hn1, hn2, hn3⟩ := h_cp_own t0 n0 hcp
          refine ⟨t0, le_of_le_of_eq ht0 heq, n0, hcp, hmcn, ?_⟩
          intro k h1 h2
          rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hl2, hag, hterm]
          exact (h_tl_tlog_nth t0 _ k h1 h2 (by omega)).symm
        · rw [if_neg hlt]; exact h_rec_witness
      · rw [if_neg hmc, if_neg (lt_irrefl oc)]; exact h_rec_witness
    · rw [if_neg hhb]; exact h_rec_witness
  · rw [if_neg hA]
    have hoc : oc < th.mprevLogIndex m + 1 := by omega
    have keyP : th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(st.logs (th.mdest m)).length ∧ ∀ k : ℤ, 1 ≤ k → k ≤ th.mprevLogIndex m + ↑(th.mentries m).length → listNth (st.logs (th.mdest m)) k = listNth (st.tlog (th.mterm m)) k := by
      have hg : th.mentries m = [] ∨ (¬th.mentries m = [] ∧ th.mprevLogIndex m + ↑(th.mentries m).length ≤ ↑(List.length (st.logs (th.mdest m))) ∧ th.mprevLogIndex m ≤ ↑(List.length (st.logs (th.mdest m))) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ ↑(th.mentries m).length → th.mprevLogIndex m + 1 + k ≤ ↑(List.length (st.logs (th.mdest m))) + 1 → (listNth (st.logs (th.mdest m)) (th.mprevLogIndex m + 1 + k - 1)).term = (listNth (th.mentries m) k).term) := by
        rcases hguard with h | ⟨_, h⟩
        · exfalso; omega
        · exact h
      rcases hg with he | ⟨hne, hP, hpl, hnc2⟩
      · rw [he]
        simp only [List.length_nil, Nat.cast_zero, add_zero]
        rw [he] at hlen
        simp only [List.length_nil, Nat.cast_zero, add_zero] at hlen
        by_cases hp0 : th.mprevLogIndex m = 0
        · exact ⟨by omega, fun k h1 h2 => by omega⟩
        · obtain ⟨hpos, hpl, hpt⟩ := hlogok hp0
          have hpt2 := h_ae_prevterm m (Or.inl hsent) htype hpos
          refine ⟨hpl, fun k h1 h2 => ?_⟩
          have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m) := by
            rw [← hpt, hpt2]
          rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hpl, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
      · have hlpos : 0 < (th.mentries m).length := List.length_pos_of_ne_nil hne
        have e1 := hnc2 (th.mentries m).length (by omega) le_rfl (by omega)
        have e2 := h_ae_entries m (th.mentries m).length (Or.inl hsent) htype (by omega) le_rfl
        have e3 : th.mprevLogIndex m + 1 + ↑(th.mentries m).length - 1 = th.mprevLogIndex m + ↑(th.mentries m).length := by omega
        rw [e3, e2] at e1
        have e : th.termAt (st.logs (th.mdest m)) (th.mprevLogIndex m + ↑(th.mentries m).length) = th.termAt (st.tlog (th.mterm m)) (th.mprevLogIndex m + ↑(th.mentries m).length) := by
          rw [htd, htd]; exact e1
        refine ⟨hP, fun k h1 h2 => ?_⟩
        rw [h_tl_logs_nth (th.mdest m) _ k h1 h2 hP, h_tl_tlog_nth (th.mterm m) _ k h1 h2 hlen, e]
    have main : ∀ cand : ℤ, oc < cand → cand ≤ th.mcommitIndex m → cand ≤ th.mprevLogIndex m + ↑(th.mentries m).length → ∃ t0, t0 ≤ st.currentTerm (th.mdest m) ∧ ∃ x, st.cpOk t0 x = true ∧ cand ≤ x ∧ ∀ k : ℤ, 1 ≤ k → k ≤ cand → listNth (st.logs (th.mdest m)) k = listNth (st.tlog t0) k := by
      intro cand hlt hcm hcP
      obtain ⟨hl1, t0, ht0, n0, hcp, hmcn, hterm⟩ := h_ae_commit m (Or.inl hsent) htype (by omega)
      obtain ⟨hn1, hn2, hn3⟩ := h_cp_own t0 n0 hcp
      have hTT : ∀ k : ℤ, 1 ≤ k → k ≤ th.mcommitIndex m → listNth (st.tlog (th.mterm m)) k = listNth (st.tlog t0) k := by
        intro k h1 h2
        rw [h_tl_tlog_nth (th.mterm m) _ k h1 h2 hl1, hterm]
        exact (h_tl_tlog_nth t0 _ k h1 h2 (by omega)).symm
      refine ⟨t0, le_of_le_of_eq ht0 heq, n0, hcp, by omega, ?_⟩
      intro k h1 h2
      rw [keyP.2 k h1 (by omega), hTT k h1 (by omega)]
    by_cases hmc : th.mcommitIndex m ≤ th.mprevLogIndex m + ↑(th.mentries m).length
    · rw [if_pos hmc]
      by_cases hcc : oc ≤ th.mcommitIndex m
      · rw [if_pos hcc]
        by_cases hlt : oc < th.mcommitIndex m
        · rw [if_pos hlt]
          exact fin _ hlt (main _ hlt le_rfl hmc)
        · rw [if_neg hlt]; exact h_rec_witness
      · rw [if_neg hcc, if_neg (lt_irrefl oc)]; exact h_rec_witness
    · rw [if_neg hmc]
      by_cases hcc : oc ≤ th.mprevLogIndex m + ↑(th.mentries m).length
      · rw [if_pos hcc]
        by_cases hlt : oc < th.mprevLogIndex m + ↑(th.mentries m).length
        · rw [if_pos hlt]
          exact fin _ hlt (main _ hlt (by omega) le_rfl)
        · rw [if_neg hlt]; exact h_rec_witness
      · rw [if_neg hcc, if_neg (lt_irrefl oc)]; exact h_rec_witness

@[veil]
theorem Receive_ConflictAppendEntriesRequest_ret_live (ρ : Type) (σ : Type) (server : Type)
    [server_dec_eq : DecidableEq.{1} server] [server_inhabited : Inhabited.{1} server] (role : Type)
    [role_dec_eq : DecidableEq.{1} role] [role_inhabited : Inhabited.{1} role] [role_Enum : @role_EnumClass role]
    (message : Type) [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message]
    (commitRec : Type) [commitRec_dec_eq : DecidableEq.{1} commitRec] [commitRec_inhabited : Inhabited.{1} commitRec]
    (electionRec : Type) [electionRec_dec_eq : DecidableEq.{1} electionRec]
    [electionRec_inhabited : Inhabited.{1} electionRec] (commitSet : Type)
    [commitSet_dec_eq : DecidableEq.{1} commitSet] [commitSet_inhabited : Inhabited.{1} commitSet] (electionSet : Type)
    [electionSet_dec_eq : DecidableEq.{1} electionSet] [electionSet_inhabited : Inhabited.{1} electionSet]
    [committed : TLA.FinSet commitRec commitSet] [elected : TLA.FinSet electionRec electionSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (State.Label.toCodomain server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec
            commitSet electionSet __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory server (Finset server) (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet
          electionSet)
        ρ]
    [Receive_ConflictAppendEntriesRequest_dec_0 :
      veil_delta%
        @etcd_raft_v7.Receive_ConflictAppendEntriesRequest._veil_dec_type_0 server (Finset server)
          (List etcd_raft_v0.Entry) role message commitRec electionRec commitSet electionSet χ
          (@_root_.etcd_raft_v7.proof_inst.lq) χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Receive_ConflictAppendEntriesRequest.ext ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub Receive_ConflictAppendEntriesRequest_dec_0)
      (@Assumptions ρ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected
        ρ_sub)
      (@Invariants ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@ret_live ρ σ server server_dec_eq server_inhabited (Finset server)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_dec_eq server server_dec_eq)
        (@_root_.etcd_raft_v7.proof_inst.serverSet_inhabited server) (List etcd_raft_v0.Entry)
        (@_root_.etcd_raft_v7.proof_inst.logSeq_dec_eq) (@_root_.etcd_raft_v7.proof_inst.logSeq_inhabited) role
        role_dec_eq role_inhabited role_Enum message message_dec_eq message_inhabited commitRec commitRec_dec_eq
        commitRec_inhabited electionRec electionRec_dec_eq electionRec_inhabited
        (@_root_.etcd_raft_v7.proof_inst.ss server server_dec_eq) (@_root_.etcd_raft_v7.proof_inst.lq) commitSet
        commitSet_dec_eq commitSet_inhabited electionSet electionSet_dec_eq electionSet_inhabited committed elected χ
        χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ret_live, terms_le_current, ae_led, ae_entries, ae_prev_nonneg, blk_led, elogLen_le, tl_logs_nth, tl_tlog_nth]
  obtain ⟨-,-,-,-,-,-,-,-,hab,hal,-,-,hsl,-,hse,htd,-⟩ := has
  intro hsent htype hle heq hrole hlogok hne hidx hconf
  intro k t p hp h1 h2 h3 h4
  have old := h_ret_live k t p hp h1 h2 h3 h4
  by_cases hk : th.mdest m = k
  swap
  · rw [if_neg hk]; exact old
  rw [if_pos hk]
  subst hk
  obtain ⟨hp1, hp2⟩ := old
  have hnn := h_ae_prev_nonneg m (Or.inl hsent) htype
  have hpn : p ≤ ↑(List.length (st.logs (th.mdest m))) - 1 := by
    by_contra hcon
    have hpeq : p = ↑(List.length (st.logs (th.mdest m))) := by omega
    have hle2 : t ≤ th.mterm m := by
      have := h_terms_le_current (th.mdest m) p h1 hp1
      rw [hp2] at this
      omega
    have hTt : th.termAt (st.tlog (th.mterm m)) p = t ∧ p ≤ ↑(List.length (st.tlog (th.mterm m))) := by
      rcases lt_or_eq_of_le hle2 with hlt | heq0
      · obtain ⟨hel, hterm'⟩ := h_blk_led t (th.mterm m) p hlt (h_ae_led m (Or.inl hsent) htype).1 h1 h2 h3 h4
        have hel2 := (h_elogLen_le (th.mterm m)).2
        exact ⟨hterm', by omega⟩
      · exact ⟨by rw [← heq0]; exact h3, by rw [← heq0]; exact h2⟩
    have hag : ∀ j : ℤ, 1 ≤ j → j ≤ p → listNth (st.logs (th.mdest m)) j = listNth (st.tlog (th.mterm m)) j := by
      intro j h1' h2'
      rw [h_tl_logs_nth (th.mdest m) p j h1' h2' hp1, hp2, h_tl_tlog_nth (th.mterm m) p j h1' h2' hTt.2, hTt.1]
    rcases hconf with hgap | ⟨kk, hk1, hk2, hk3, hk4⟩
    · by_cases hp0 : th.mprevLogIndex m = 0
      · omega
      · obtain ⟨hpos, hpl, hpt⟩ := hlogok hp0
        omega
    · have e2 := h_ae_entries m kk (Or.inl hsent) htype hk1 hk2
      have e3 : th.mprevLogIndex m + 1 + kk - 1 = th.mprevLogIndex m + kk := by omega
      rw [e3] at hk4
      apply hk4
      rw [hag _ (by omega) (by omega), e2]
  have hlsub := hsl (st.logs (th.mdest m)) 1 (↑(List.length (st.logs (th.mdest m))) - 1) (by omega)
  refine ⟨by rw [hlsub]; omega, ?_⟩
  rw [htd, hse _ _ _ p h1 (by omega), show (1:ℤ) + p - 1 = p by omega, ← htd]
  exact hp2
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/etcd-raft-safety-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end etcd_raft_v7
