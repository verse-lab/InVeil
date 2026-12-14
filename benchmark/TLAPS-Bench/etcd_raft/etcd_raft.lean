import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Finite-function and integer translation of etcd_raftModel.tla
and etcd_raftDefs.tla.
The protocol exposes integer bag multiplicities and stores histories as finite
sets. Logs have one-based integer positions. -/
veil module etcd_raft

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

private def maxInt (a b : Int) : Int := if a ≤ b then b else a
private def minInt (a b : Int) : Int := if a ≤ b then a else b

type server
type serverSet
type logSeq

enum role = {Follower, Candidate, Leader}

@[veil_decl] inductive EntryKind
| ValueEntry
| ConfigEntry
deriving instance Veil.Enumeration for EntryKind

@[veil_decl] inductive MsgKind
| RequestVoteRequest
| RequestVoteResponse
| AppendEntriesRequest
| AppendEntriesResponse
deriving instance Veil.Enumeration for MsgKind

/-- `msubtype` upstream is one of `"app"`, `"heartbeat"`, `"snapshot"`;
`NoSub` marks the `RequestVote` records that carry no such field. -/
@[veil_decl] inductive SubKind
| App
| Heartbeat
| Snapshot
| NoSub
deriving instance Veil.Enumeration for SubKind

/-- `[term |-> …, type |-> …, value |-> [val |-> v]]`. The one-field `value`
record is represented by its single component. -/
@[veil_decl] structure Entry where
  term : Int
  kind : EntryKind
  val : Int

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
immutable function setIndex : serverSet → server → Int
immutable function setAt : serverSet → Int → server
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

type messageBag
type commitSet
type electionSet
instantiate storedMessages : TLA.BagMembership message messageBag
instantiate committed : TLA.FinSet commitRec commitSet
instantiate elected : TLA.FinSet electionRec electionSet

-- The integer view is shared with SMT. The executable carrier stores only
-- positive counts. Ready partitions pending messages by their source.
immutable individual emptyBag : messageBag
immutable function insertMessage : message → messageBag → messageBag
immutable function removeMessage : message → messageBag → messageBag
immutable function multiplicity : messageBag → message → Int
immutable function deliverFrom : messageBag → messageBag → server → messageBag
immutable function discardFrom : messageBag → server → messageBag

individual networkMessages : messageBag
individual networkPending : messageBag

function currentTerm : server → Int
function pcRole : server → role
function votedFor : server → server
relation votedForDef : server → Bool

function logs : server → logSeq
function commitIndex : server → Int

function votesResponded : server → serverSet
function votesGranted : server → serverSet

function matchIndex : server → server → Int
function pendingConfChangeIndex : server → Int

function configJoint1 : server → serverSet
function configJoint2 : server → serverSet
function configLearners : server → serverSet
individual reconfigCount : Int

function durTerm : server → Int
function durVotedFor : server → server
relation durVotedForDef : server → Bool
function durLogLen : server → Int
function durLogEntries : server → logSeq
function durCommitIndex : server → Int
function durJoint1 : server → serverSet
function durJoint2 : server → serverSet
function durLearners : server → serverSet

-- `VARIABLE commitHistory, electionHistory`: sets of
-- `[server |-> s, term |-> t, entries |-> e]` records.
individual commits : commitSet
individual elections : electionSet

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

prove_on_instantiation { logSeq := List Entry, serverSet := Finset server }

ghost function messages (m : message) : Int := multiplicity networkMessages m
ghost function pendingMessages (m : message) : Int := multiplicity networkPending m
ghost relation commitHistory (c : commitRec) := FinSet.mem c commits
ghost relation electionHistory (e : electionRec) := FinSet.mem e elections

attribute [local nextSimp, local smtSimp] messages pendingMessages commitHistory electionHistory

assumption [messages_empty] ∀ m : message, multiplicity (emptyBag : messageBag) m = 0
assumption [messages_nonnegative] ∀ (b : messageBag) (m : message),
  0 ≤ multiplicity b m
assumption [messages_contains] ∀ (b : messageBag) (m : message),
  TLA.BagMembership.contains m b ↔ 0 < multiplicity b m
assumption [messages_insert] ∀ (b : messageBag) (m q : message),
  multiplicity (insertMessage m b) q = multiplicity b q + if q = m then 1 else 0
assumption [messages_remove] ∀ (b : messageBag) (m q : message), 0 < multiplicity b m →
  multiplicity (removeMessage m b) q = multiplicity b q - if q = m then 1 else 0
assumption [messages_deliver] ∀ (b p : messageBag) (s : server) (m : message),
  multiplicity (deliverFrom b p s) m =
    multiplicity b m + if msource m = s then multiplicity p m else 0
assumption [messages_discard] ∀ (p : messageBag) (s : server) (m : message),
  multiplicity (discardFrom p s) m = if msource m = s then 0 else multiplicity p m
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

assumption [message_extensional] ∀ r,
  makeMessage (mtype r) (msubtype r) (mterm r) (mlastLogTerm r) (mlastLogIndex r) (mvoteGranted r) (mprevLogIndex r) (mprevLogTerm r) (mentries r) (mcommitIndex r) (msuccess r) (mmatchIndex r) (msource r) (mdest r) = r

assumption [commitRec_fields] ∀ cserverArg ctermArg centriesArg,
  cserver (makeCommit cserverArg ctermArg centriesArg) = cserverArg ∧
  cterm (makeCommit cserverArg ctermArg centriesArg) = ctermArg ∧
  centries (makeCommit cserverArg ctermArg centriesArg) = centriesArg

assumption [commitRec_extensional] ∀ r,
  makeCommit (cserver r) (cterm r) (centries r) = r

assumption [electionRec_fields] ∀ eserverArg etermArg eentriesArg,
  eserver (makeElection eserverArg etermArg eentriesArg) = eserverArg ∧
  eterm (makeElection eserverArg etermArg eentriesArg) = etermArg ∧
  eentries (makeElection eserverArg etermArg eentriesArg) = eentriesArg

assumption [electionRec_extensional] ∀ r,
  makeElection (eserver r) (eterm r) (eentries r) = r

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
assumption [subseq_length] ∀ (s : logSeq) lo hi, TSeq.len (TSeq.subSeq s lo hi) = maxInt 0 (hi - lo + 1)
assumption [subseq_entry] ∀ (s : logSeq) lo hi (k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  1 ≤ lo + k - 1 → lo + k - 1 ≤ TSeq.len s →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)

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
  networkMessages := emptyBag
  networkPending := emptyBag
  currentTerm S := (0 : Int)
  pcRole S := Follower
  votedFor S := nilServer
  votedForDef S := false
  logs S := TSeq.empty
  commitIndex S := (0 : Int)
  votesResponded S := FinSet.empty
  votesGranted S := FinSet.empty
  matchIndex S T := (0 : Int)
  pendingConfChangeIndex S := (0 : Int)
  configJoint1 S := initServer
  configJoint2 S := FinSet.empty
  configLearners S := FinSet.empty
  reconfigCount := (0 : Int)
  -- `InitDurableState` mirrors the state just established.
  durTerm S := (0 : Int)
  durVotedFor S := nilServer
  durVotedForDef S := false
  durLogLen S := (0 : Int)
  durLogEntries S := TSeq.empty
  durCommitIndex S := (0 : Int)
  durJoint1 S := initServer
  durJoint2 S := FinSet.empty
  durLearners S := FinSet.empty
  -- `Init == ProtocolInit /\ commitHistory = {} /\ electionHistory = {}`
  commits := FinSet.empty
  elections := FinSet.empty
}

action Timeout (i : server) {
  require pcRole i = Follower ∨ pcRole i = Candidate
  require FinSet.mem i (configJoint1 i)
  pcRole i := Candidate
  currentTerm i := (currentTerm i + 1 : Int)
  votedFor i := i
  votedForDef i := true
  votesResponded i := FinSet.empty
  votesGranted i := FinSet.empty
}

action RequestVote (i : server) (j : server) {
  require pcRole i = Candidate
  require FinSet.mem j (configJoint1 i) ∨ FinSet.mem j (configLearners i)
  require ¬ FinSet.mem j (votesResponded i)
  if i ≠ j then
    let sent : message :=
      makeMessage (.RequestVoteRequest) (.NoSub) (currentTerm i) (lastTermOf (logs i)) (TSeq.len (logs i)) false 0 0 TSeq.empty 0 false 0 i j
    networkPending := insertMessage sent networkPending
  else
    let sent : message :=
      makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0 0 true 0 0 TSeq.empty 0 false 0 i i
    networkPending := insertMessage sent networkPending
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
  require FinSet.mem j (configJoint1 i) ∨ FinSet.mem j (configLearners i)
  let prevLogIndex : Int := b - 1
  let prevLogTerm : Int := if prevLogIndex > 0 ∧ prevLogIndex ≤ TSeq.len (logs i)
                     then termAt (logs i) prevLogIndex else 0
  let lastEntry : Int := minInt (TSeq.len (logs i)) (e - 1)
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.App) (currentTerm i) 0 0 false prevLogIndex prevLogTerm (TSeq.subSeq (logs i) b lastEntry) (minInt (commitIndex i) lastEntry) false 0 i j
  networkPending := insertMessage sent networkPending
}

-- `Heartbeat(i, j)` is the helper at range `<<1,1>>`: `prevLogIndex = 0`,
-- `lastEntry = 0`, no entries, and the heartbeat commit rule.
action Heartbeat (i : server) (j : server) {
  require i ≠ j
  require pcRole i = Leader
  require FinSet.mem j (configJoint1 i) ∨ FinSet.mem j (configLearners i)
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0 0 false 0 0 TSeq.empty (minInt (commitIndex i) (matchIndex i j)) false 0 i j
  networkPending := insertMessage sent networkPending
}

-- `SendSnapshot(i, j, index)` is the helper at range `<<1, index+1>>`.
action SendSnapshot (i : server) (j : server) {
  let index : Int :| 1 ≤ index ∧ index ≤ commitIndex i
  require i ≠ j
  require pcRole i = Leader
  require FinSet.mem j (configJoint1 i) ∨ FinSet.mem j (configLearners i)
  let lastEntry : Int := minInt (TSeq.len (logs i)) index
  let sent : message :=
    makeMessage (.AppendEntriesRequest) (.Snapshot) (currentTerm i) 0 0 false 0 0 (TSeq.subSeq (logs i) 1 lastEntry) (minInt (commitIndex i) lastEntry) false 0 i j
  networkPending := insertMessage sent networkPending
}

action AppendEntriesToSelf (i : server) {
  require pcRole i = Leader
  let sent : message :=
    makeMessage (.AppendEntriesResponse) (.App) (currentTerm i) 0 0 false 0 0 TSeq.empty 0 true (TSeq.len (logs i)) i i
  networkPending := insertMessage sent networkPending
}

action BecomeLeader (i : server) {
  require pcRole i = Candidate
  -- `votesGranted[i] ∈ Quorum(GetConfig(i))`
  require ∀ s, FinSet.mem s (votesGranted i) → FinSet.mem s (configJoint1 i)
  require FinSet.card (votesGranted i) * 2 > FinSet.card (configJoint1 i)
  pcRole i := Leader
  matchIndex i J := (if J = i then TSeq.len (logs i) else 0 : Int)
  -- RecordEvents: `i` goes from `Candidate` (`# Leader`) to `Leader`, and no
  -- other server's `state` changes. `currentTerm` and `log` are unchanged,
  -- so their primed values are the current ones. No `commitIndex` changes.
  let event : electionRec :=
    makeElection i (currentTerm i) (logs i)
  elections := FinSet.insert event elections
}

-- `NextAsync` instantiates `ClientRequest(i, 0)` only.
action ClientRequest (i : server) {
  require pcRole i = Leader
  logs i := TSeq.append (logs i) { term := currentTerm i, kind := .ValueEntry, val := 0 }
}

-- A finite configuration admits every subset via FinSet.empty and FinSet.insert.
-- For this cardinality comparison a majority subset of matching servers
-- exists exactly when the full set of matching servers is a majority.
ghost relation HasMatchMajority (i : server) (c : serverSet) (index : Int) :=
  ∃ votes : serverSet, FinSet.card votes * 2 > FinSet.card c ∧
    ∀ k, FinSet.mem k votes → FinSet.mem k c ∧ matchIndex i k ≥ index

action AdvanceCommitIndex (i : server) {
  require pcRole i = Leader
  let c := configJoint1 i
  -- `Agree(index)` is already a subset of `GetConfig(i)`, so membership in
  -- `Quorum(GetConfig(i))` reduces to the cardinality test.
  -- The sequence-length law and the two cases below imply this interval.
  let best : Int :| 0 ≤ best ∧ best ≤ TSeq.len (logs i) ∧ (
    (best = 0 ∧ ¬ ∃ idx : Int, 1 ≤ idx ∧ idx ≤ TSeq.len (logs i) ∧
      HasMatchMajority i c idx) ∨
    (1 ≤ best ∧ best ≤ TSeq.len (logs i) ∧
      HasMatchMajority i c best ∧
      ∀ idx : Int, 1 ≤ idx → idx ≤ TSeq.len (logs i) →
        HasMatchMajority i c idx → idx ≤ best))
  let newCommitIndex : Int := if best ≠ 0 ∧ termAt (logs i) best = currentTerm i
                        then best else commitIndex i
  let oldCommit : Int := commitIndex i
  commitIndex i := (maxInt (commitIndex i) newCommitIndex : Int)
  -- RecordEvents, read on the post-state: `i` is the only server whose
  -- `commitIndex` can rise, and `state[i]` stays `Leader`.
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
  durJoint1 i := configJoint1 i
  durJoint2 i := configJoint2 i
  durLearners i := configLearners i
  -- SendPendingMessages(i) moves every pending copy from this source.
  let oldPending := networkPending
  networkMessages := deliverFrom networkMessages oldPending i
  networkPending := discardFrom oldPending i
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
  votesResponded i := FinSet.empty
  votesGranted i := FinSet.empty
  matchIndex i J := (0 : Int)
  pendingConfChangeIndex i := (0 : Int)
  networkPending := discardFrom networkPending i
  currentTerm i := durTerm i
  commitIndex i := durCommitIndex i
  votedFor i := durVotedFor i
  votedForDef i := durVotedForDef i
  logs i := durLogEntries i
  configJoint1 i := durJoint1 i
  configJoint2 i := durJoint2 i
  configLearners i := durLearners i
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
  let m : message :| TLA.BagMembership.contains m networkMessages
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
  let m : message :| TLA.BagMembership.contains m networkMessages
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
  networkPending := insertMessage sent networkPending
  networkMessages := removeMessage m networkMessages
  if grant then
    votedFor i := j
    votedForDef i := true
}

action Receive_HandleRequestVoteResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = .RequestVoteResponse
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) = currentTerm i
  votesResponded i := FinSet.insert j (votesResponded i)
  if (mvoteGranted m) then
    votesGranted i := FinSet.insert j (votesGranted i)
  networkMessages := removeMessage m networkMessages
}

action Receive_DropStaleResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = .RequestVoteResponse ∨ (mtype m) = .AppendEntriesResponse
  let i := (mdest m)
  require (mterm m) < currentTerm i
  networkMessages := removeMessage m networkMessages
}

action Receive_HandleAppendEntriesResponse {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = .AppendEntriesResponse
  let i := (mdest m)
  let j := (msource m)
  require (mterm m) = currentTerm i
  if (msuccess m) then
    matchIndex i j := (maxInt (matchIndex i j) (mmatchIndex m) : Int)
  networkMessages := removeMessage m networkMessages
}

action Receive_RejectAppendEntriesRequest {
  let m : message :| TLA.BagMembership.contains m networkMessages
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
  networkPending := insertMessage sent networkPending
  networkMessages := removeMessage m networkMessages
}

-- `ReturnToFollowerState` leaves `messageVars` unchanged: the request stays in
-- the bag.
action Receive_ReturnToFollowerState {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require (mtype m) = .AppendEntriesRequest
  let i := (mdest m)
  require (mterm m) ≤ currentTerm i
  require (mterm m) = currentTerm i
  require pcRole i = Candidate
  pcRole i := Follower
}

action Receive_AppendEntriesAlreadyDone {
  let m : message :| TLA.BagMembership.contains m networkMessages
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
      commitIndex i := (maxInt oldCommit (mcommitIndex m) : Int)
  else
    commitIndex i := (maxInt oldCommit
      (minInt (mcommitIndex m) ((mprevLogIndex m) + TSeq.len (mentries m))) : Int)
  let sent : message :=
    makeMessage (.AppendEntriesResponse) ((msubtype m)) (currentTerm i) 0 0 false 0 0 TSeq.empty 0 true (if (msubtype m) = .Heartbeat ∨ index > oldCommit then (mprevLogIndex m) + TSeq.len (mentries m) else oldCommit) i j
  networkPending := insertMessage sent networkPending
  networkMessages := removeMessage m networkMessages
  -- RecordEvents, read on the post-state (`currentTerm` and `log` unchanged).
  if commitIndex i > oldCommit then
    let event : commitRec :=
      makeCommit i (currentTerm i) (TSeq.subSeq (logs i) 1 (commitIndex i))
    commits := FinSet.insert event commits
}

action Receive_ConflictAppendEntriesRequest {
  let m : message :| TLA.BagMembership.contains m networkMessages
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
  let m : message :| TLA.BagMembership.contains m networkMessages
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

action DuplicateMessage {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require messages m = 1
  networkMessages := insertMessage m networkMessages
}

action DropMessage {
  let m : message :| TLA.BagMembership.contains m networkMessages
  require messages m = 1
  networkMessages := removeMessage m networkMessages
}

safety [LogInv]
  ∀ (i j : server),
    isPrefixSeq (TSeq.subSeq (logs i) 1 (commitIndex i))
                (TSeq.subSeq (logs j) 1 (commitIndex j)) ∨
    isPrefixSeq (TSeq.subSeq (logs j) 1 (commitIndex j))
                (TSeq.subSeq (logs i) 1 (commitIndex i))

safety [MoreThanOneLeaderInv]
  ∀ (i j : server),
    currentTerm i = currentTerm j ∧ pcRole i = Leader ∧ pcRole j = Leader → i = j

-- Maximum comparison expanded extensionally; empty index sets have max 0.
safety [ElectionSafetyInv]
  ∀ (i j : server), pcRole i = Leader →
    ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (logs j) → termAt (logs j) n = currentTerm i →
      ∃ m : Int, 1 ≤ m ∧ m ≤ TSeq.len (logs i) ∧
        termAt (logs i) m = currentTerm i ∧ n ≤ m

safety [LogMatchingInv]
  ∀ (i j : server) (n : Int),
    1 ≤ n → n ≤ TSeq.len (logs i) → n ≤ TSeq.len (logs j) →
    termAt (logs i) n = termAt (logs j) n →
    TSeq.subSeq (logs i) 1 n = TSeq.subSeq (logs j) 1 n

safety [QuorumLogInv]
  ∀ (i : server) (S : serverSet),
    (∀ s, FinSet.mem s S → FinSet.mem s (configJoint1 i)) →
    FinSet.card S * 2 > FinSet.card (configJoint1 i) →
    ∃ j, FinSet.mem j S ∧ isPrefixSeq (TSeq.subSeq (logs i) 1 (commitIndex i)) (logs j)

-- `\E Q \in Quorum(GetConfig(i)) : \A j \in Q : …` is expanded as in
-- `QuorumLogInv`.
safety [MoreUpToDateCorrectInv]
  ∀ (i : server),
    (∃ (Q : serverSet),
      (∀ s, FinSet.mem s Q → FinSet.mem s (configJoint1 i)) ∧
      FinSet.card Q * 2 > FinSet.card (configJoint1 i) ∧
      ∀ j, FinSet.mem j Q →
        (lastTermOf (logs i) > lastTermOf (logs j) ∨
         (lastTermOf (logs i) = lastTermOf (logs j) ∧
          TSeq.len (logs i) ≥ TSeq.len (logs j)))) →
    ∀ (j : server), isPrefixSeq (TSeq.subSeq (logs j) 1 (commitIndex j)) (logs i)

-- `\A c \in commitHistory, e \in electionHistory :
--     c.term < e.term => IsPrefix(c.entries, e.entries)`
safety [LeaderCompletenessInv]
  ∀ (c : commitRec), commitHistory c →
    ∀ (e : electionRec), electionHistory e →
    (cterm c) < (eterm e) → isPrefixSeq (centries c) (eentries e)

safety [CommittedIsDurableInv]
  ∀ (i : server), pcRole i = Leader → commitIndex i ≤ durLogLen i

invariant [NumericDomains]
  (∀ i, 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ pendingConfChangeIndex i ∧
    0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤ durCommitIndex i) ∧
  (∀ i j, 0 ≤ matchIndex i j) ∧ 0 ≤ reconfigCount ∧
  (∀ i (k : Int), 1 ≤ k → k ≤ TSeq.len (logs i) → 0 ≤ (TSeq.nth (logs i) k).term)

-- The proof-side action relation can restrict the initial :| choices of an
-- existing action. AppendEntries picks two indices, and Receive/Drop pick one
-- message. Reader and state operations before a pick leave the choices intact.
private def restrictInitialPicks {m : Type → Type} {α : Type} :
    NonDetT m α → List (Σ carrier : Type, carrier) → NonDetT m α
  | computation, [] => computation
  | .pure result, _ :: _ => .pickCont Unit (fun _ => False) (fun _ => .pure result)
  | .vis operation resume, choice :: rest =>
      .vis operation fun result => restrictInitialPicks (resume result) (choice :: rest)
  | .pickCont carrier guard resume, ⟨expected, value⟩ :: rest =>
      .pickCont carrier (fun x => guard x ∧ ∃ h : carrier = expected, cast h x = value)
        fun x => restrictInitialPicks (resume x) rest

-- TLA+'s <<A>>_vars counts only transitions that change the state.
private def changingStep {σ : Type} (step : σ → σ → Prop) (before after : σ) : Prop :=
  before ≠ after ∧ step before after

local macro "raftField% " st:ident field:ident : term => do
  let projection := Lean.mkIdent (`etcd_raft.State ++ field.getId)
  let label := Lean.mkIdent (`etcd_raft.State.Label ++ field.getId)
  let representation := Lean.mkIdent `χ_rep
  `(($representation $label).get ($projection (IsSubStateOf.getFrom $st)))

-- Source theorem CommitLiveness in etcd_raft.tla. The proof-mode behavior
-- already supplies Init and Next. The explicit equality branch inside
-- stableStep is the stuttering alternative of [StableReplicationNext]_vars.
temporal (only := verify) [CommitLiveness]
  (let run := fun (computation : Veil.VeilM .external ρ σ Unit) choices =>
     Veil.VeilM.toTransition (restrictInitialPicks computation choices) __veil_th
   let receive := fun (m : message) (before after : σ) =>
     run _root_.etcd_raft.Receive_UpdateTerm.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_DropStaleResponse.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_HandleAppendEntriesResponse.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_RejectAppendEntriesRequest.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_ReturnToFollowerState.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_AppendEntriesAlreadyDone.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_ConflictAppendEntriesRequest.ext [⟨message, m⟩] before after ∨
     run _root_.etcd_raft.Receive_NoConflictAppendEntriesRequest.ext [⟨message, m⟩] before after
   let sendThrough := fun (l j : server) (n : Int) => changingStep fun (before after : σ) =>
     let matched := (raftField% before matchIndex) l j
     1 ≤ n ∧ n ≤ TSeq.len ((raftField% before logs) l) ∧ matched < n ∧
     run (_root_.etcd_raft.AppendEntries.ext l j) [⟨Int, matched + 1⟩, ⟨Int, n + 1⟩] before after
   let receiveThrough := fun (l j : server) (n : Int) => changingStep fun (before after : σ) =>
     ∃ m : message, mtype m = .AppendEntriesRequest ∧ msource m = l ∧ mdest m = j ∧
       mterm m = (raftField% before currentTerm) l ∧ msubtype m = .App ∧
       mprevLogIndex m < n ∧ n ≤ mprevLogIndex m + TSeq.len (mentries m) ∧
       receive m before after
   let receiveAckThrough := fun (l j : server) (n : Int) => changingStep fun (before after : σ) =>
     ∃ m : message, mtype m = .AppendEntriesResponse ∧ msource m = j ∧ mdest m = l ∧
       mterm m = (raftField% before currentTerm) l ∧ msuccess m = true ∧
       n ≤ mmatchIndex m ∧ receive m before after
   let stableStep := fun (l : server) (q : serverSet) (before after : σ) =>
     before = after ∨
     ((raftField% after currentTerm) l = (raftField% before currentTerm) l ∧
      (raftField% after pcRole) l = Leader ∧
      ((∃ i j, RequestVote i j before after) ∨
       (∃ i, BecomeLeader i before after) ∨
       (∃ i, ClientRequest i before after) ∨
       (∃ i, AdvanceCommitIndex i before after) ∨
       (∃ i j, AppendEntries i j before after) ∨
       (∃ i, AppendEntriesToSelf i before after) ∨
       (∃ i j, Heartbeat i j before after) ∨
       (∃ i j, SendSnapshot i j before after) ∨
       (∃ m, receive m before after) ∨
       Receive_HandleRequestVoteRequest before after ∨ Receive_HandleRequestVoteResponse before after ∨
       (∃ i, Ready i before after) ∨
       (∃ i, ¬ FinSet.mem i q ∧ Restart i before after) ∨
       (∃ i, i ≠ l ∧ StepDownToFollower i before after) ∨
       DuplicateMessage before after ∨
       (∃ m : message, ¬ (FinSet.mem (msource m) q ∧ FinSet.mem (mdest m) q) ∧
         run _root_.etcd_raft.DropMessage.ext [⟨message, m⟩] before after)))
   [tlfml| ∀ l : server, ∀ q : serverSet, ∀ n : Int,
     ⌞ FinSet.mem l initServer ∧ FinSet.mem l q ∧
       (∀ j : server, FinSet.mem j q → FinSet.mem j initServer) ∧
       FinSet.card q * 2 > FinSet.card initServer ∧ 0 < n ⌟ →
     (◇ □ ⌜ pcRole l = Leader ∧
       ∀ j : server, FinSet.mem j q → currentTerm j ≤ currentTerm l ⌝) →
     (◇ □ ⟨ stableStep l q ⟩) →
     (∀ j : server, ⌞ FinSet.mem j q ⌟ → 𝒲ℱ (changingStep (Ready j))) →
     𝒲ℱ (changingStep (fun before after =>
       (raftField% before matchIndex) l l < n ∧ AppendEntriesToSelf l before after)) →
     𝒲ℱ (changingStep (AdvanceCommitIndex l)) →
     (∀ j : server, ⌞ FinSet.mem j q ⌟ → 𝒮ℱ (receiveAckThrough l j n)) →
     (∀ j : server, ⌞ FinSet.mem j q ∧ j ≠ l ⌟ →
       𝒲ℱ (sendThrough l j n) ∧ 𝒮ℱ (receiveThrough l j n)) →
     ◇ □ (⌜ pcRole l = Leader ∧ 1 ≤ n ∧ n ≤ TSeq.len (logs l) ∧
       termAt (logs l) n = currentTerm l ⌝ ↝ ⌜ commitIndex l ≥ n ⌝)])

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end etcd_raft
