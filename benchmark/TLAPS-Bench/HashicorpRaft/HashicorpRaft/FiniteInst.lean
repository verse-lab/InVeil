import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
-- FINITE: instantiation
-- FINITE: becomes
import VeilRefinement.TLA.FinSetOfTSet
-- FINITE: end

-- The source's Min and Max use ordinary integer order.
private def minI (a b : Int) : Int := if a ≤ b then a else b
private def maxI (a b : Int) : Int := if a ≥ b then a else b

/-! Translation of HashicorpRaftRuntime.tla. All six safety targets are retained.

The translation follows TLA+'s finite functions and integer arithmetic;
SMT acceptance is not a criterion.

Sequences and finite server sets are extensional sorts. Lengths, indices,
terms, set cardinalities and message multiplicities use integer arithmetic.
Histories are relations; the network is a per-message multiplicity function.
Source set comprehensions / extrema are first-order predicates, never runtime
container traversals. -/
veil module HashicorpRaft

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

-- FINITE: instantiation
--| type server
--| type value
--| type serverSet
-- FINITE: becomes
-- tlc.cfg's instance: Server = {s1, s2}; Values = {v1} plus the Nil sentinel
-- (`NilValue := 0`, `isValue v := v ≠ 0`, below); all four server subsets.
abbrev server := Fin 2
abbrev value := Fin 2
abbrev serverSet := OrdList (Fin 2)
-- FINITE: end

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

-- FINITE: instantiation
--| type logEntry
--| -- TLA+ sequences of log entries: `TLA.TSeq` (`lq`) below.
--| type logSeq
--| type message
--| type electionRec
--| type commitRec
-- FINITE: becomes
-- Records as structures, with the field order of their `make…` constructors.
-- They stay infinite: Veil stores a field over them sparsely, written at points.
@[veil_decl] structure logEntry where
  term : Int
  kind : EntryKind
  config : serverSet
  val : value
-- TLA+ sequences of log entries: `TLA.TSeq` (`lq`) below, `TLA.listSeq` on `List`.
abbrev logSeq := List logEntry
@[veil_decl] structure message where
  mtype : MsgKind
  msubtype : SubKind
  mterm : Int
  mlastLogTerm : Int
  mlastLogIndex : Int
  mvoteGranted : Bool
  mprevLogIndex : Int
  mprevLogTerm : Int
  mentries : logSeq
  mcommitIndex : Int
  msuccess : Bool
  mmatchIndex : Int
  msource : server
  mdest : server
@[veil_decl] structure electionRec where
  eserver : server
  eterm : Int
  eentries : logSeq
@[veil_decl] structure commitRec where
  cserver : server
  cterm : Int
  centries : logSeq
-- Veil keeps a function field in a sparse map whose missing entries read as the
-- default; it stores a written `0` as an entry, so a message's count brought back to
-- `0` would leave a state that is the same function as one without the entry, but
-- compares unequal to it. With `Int` values, writing `0` erases the entry instead
-- (`get` is unchanged), so states equal as functions are equal as maps.
instance (priority := high) intMapErasingZero {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] :
    Veil.FinmapLike α Int (Std.ExtTreeMap α Int cmp) where
  get mp a := mp.getD a 0
  insert a b mp := if b = 0 then mp.erase a else mp.insert a b
instance (priority := high) intMapErasingZeroLawful {α : Type} {cmp : α → α → Ordering}
    [Std.LawfulEqCmp cmp] [Std.TransCmp cmp] [DecidableEq α] :
    @Veil.LawfulFinmapLike α Int (Std.ExtTreeMap α Int cmp) intMapErasingZero _ where
  insert_get a a' b mp := by
    show (if b = 0 then mp.erase a else mp.insert a b).getD a' 0 = if a = a' then b else mp.getD a' 0
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte, Std.ExtTreeMap.getD_erase]; by_cases h : a = a' <;> simp [h]
    · simp only [hb, ↓reduceIte, Std.ExtTreeMap.getD_insert]; by_cases h : a = a' <;> simp [h]
-- FINITE: end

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
function messages : message → Int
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
relation electionHistory : electionRec → Bool
relation commitHistory : commitRec → Bool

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

-- FINITE: instantiation
--| prove_on_instantiation { logSeq := List logEntry, serverSet := Finset server }
-- FINITE: becomes
-- `prove_on_instantiation` names the sorts this file instantiates itself.
-- FINITE: end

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
-- FINITE: rewritten update
--|   messages M := (0 : Int)
-- FINITE: becomes
  -- The search's initial pre-state is Veil's `default`: the empty map, `0` everywhere.
-- FINITE: end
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
-- FINITE: rewritten update
--|   electionHistory E := false
-- FINITE: becomes
  -- The search's initial pre-state is Veil's `default`: the empty map, `false` everywhere.
-- FINITE: end
-- FINITE: rewritten update
--|   commitHistory C := false
-- FINITE: becomes
  -- The search's initial pre-state is Veil's `default`: the empty map, `false` everywhere.
-- FINITE: end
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
-- FINITE: rewritten update
--|   messages M := messages M + if (mdest M) ≠ i ∧ FinSet.mem (mdest M) targets ∧
--|     M =
--|           (makeMessage (.RequestVoteRequest) (.NoSub) newTerm lastT
--|             lastI false 0 0
--|             TSeq.empty 0 false 0
--|             i ((mdest M)))
--|     then (1 : Int) else (0 : Int)
-- FINITE: becomes
  -- One point update per server (`server := Fin 2`): the request to `j`, if `j ≠ i` is in `targets`.
  let request0 := makeMessage (.RequestVoteRequest) (.NoSub) newTerm lastT
    lastI false 0 0 TSeq.empty 0 false 0 i (0 : server)
  if (0 : server) ≠ i ∧ FinSet.mem (0 : server) targets then
    messages request0 := messages request0 + (1 : Int)
  let request1 := makeMessage (.RequestVoteRequest) (.NoSub) newTerm lastT
    lastI false 0 0 TSeq.empty 0 false 0 i (1 : server)
  if (1 : server) ≠ i ∧ FinSet.mem (1 : server) targets then
    messages request1 := messages request1 + (1 : Int)
-- FINITE: end
}

/-! `HandleRequestVoteRequest` is a four-way disjunction whose first branch
(reject while `Follower`) overlaps the other three, so the branches become four
separate actions rather than one `if`-chain. -/

action HandleRequestVoteRequest_FollowerReject {
  let m :| messages m > 0
  require (mtype m) = (.RequestVoteRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i
  require FinSet.mem (msource m) (latestConfig i)
  require pcRole i = Follower
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|     (if M =
--|       (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
--|         0 false 0 0
--|         TSeq.empty 0 false 0
--|         i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  messages m := messages m - (1 : Int)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
}

action HandleRequestVoteRequest_Reject {
  let m :| messages m > 0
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
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|     (if M =
--|       (makeMessage (.RequestVoteResponse) (.NoSub) (maxI oldTerm (mterm m)) 0
--|         0 false 0 0
--|         TSeq.empty 0 false 0
--|         i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (maxI oldTerm (mterm m)) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  messages m := messages m - (1 : Int)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
  if (mterm m) > oldTerm then
    currentTerm i := (mterm m)
    votedFor i := nilServer
    votedForDef i := false
    pcRole i := Follower
    persistedTerm i := (mterm m)
}

action HandleRequestVoteRequest_GrantSameTerm {
  let m :| messages m > 0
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
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|     (if M =
--|       (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
--|         0 true 0 0
--|         TSeq.empty 0 false 0
--|         i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) (currentTerm i) 0
    0 true 0 0
    TSeq.empty 0 false 0
    i ((msource m)))
  messages m := messages m - (1 : Int)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
}

action HandleRequestVoteRequest_GrantHigherTerm {
  let m :| messages m > 0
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
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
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
-- FINITE: rewritten update
--|   messages M := messages M +
--|     (if M =
--|       (makeMessage (.RequestVoteResponse) (.NoSub) trm 0
--|         0 true 0 0
--|         TSeq.empty 0 false 0
--|         i cand) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.RequestVoteResponse) (.NoSub) trm 0
    0 true 0 0
    TSeq.empty 0 false 0
    i cand)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
}

action HandleRequestVoteResponse {
  let m :| messages m > 0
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
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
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
  electionHistory (makeElection i (currentTerm i) (logs i)) := true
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
-- FINITE: rewritten update
--|   messages M := messages M +
--|     (if M =
--|       (makeMessage (.AppendEntriesRequest) (.Replicate) (currentTerm i) 0
--|         0 false prevIdx prevTerm
--|         entries (commitIndex i) false 0
--|         i j) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Replicate) (currentTerm i) 0
    0 false prevIdx prevTerm
    entries (commitIndex i) false 0
    i j)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
}

action SendHeartbeat (i : server) (j : server) {
  require pcRole i = Leader
  require i ≠ j
-- FINITE: rewritten update
--|   messages M := messages M +
--|     (if M =
--|       (makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0
--|         0 false 0 0
--|         TSeq.empty 0 false 0
--|         i j) then (1 : Int) else (0 : Int))
-- FINITE: becomes
  let reply :=
    (makeMessage (.AppendEntriesRequest) (.Heartbeat) (currentTerm i) 0
    0 false 0 0
    TSeq.empty 0 false 0
    i j)
  messages reply := messages reply + (1 : Int)
-- FINITE: end
}

-- The three disjuncts are guarded by `mterm < currentTerm`, `≥ ∧ ¬logOk` and
-- `≥ ∧ logOk`, which are mutually exclusive, so one `if`-chain suffices.
action HandleAppendEntriesRequest {
  let m :| messages m > 0
  require (mtype m) = (.AppendEntriesRequest)
  let i := (mdest m)
  require ¬ pendingVoteDef i ∨ (msubtype m) = (.Heartbeat)
  let oldTerm := currentTerm i
  let oldCommit := commitIndex i
  let logOk := (mprevLogIndex m) = 0 ∨
    ((mprevLogIndex m) > 0 ∧ (mprevLogIndex m) ≤ (TSeq.len (logs i)) ∧
     logTermAt (logs i) (mprevLogIndex m) = (mprevLogTerm m))
  if (mterm m) < oldTerm then
-- FINITE: rewritten update
--|     messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|       (if M =
--|         (makeMessage (.AppendEntriesResponse) ((msubtype m)) oldTerm 0
--|           0 false 0 0
--|           TSeq.empty 0 false 0
--|           i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
    let reply :=
      (makeMessage (.AppendEntriesResponse) ((msubtype m)) oldTerm 0
      0 false 0 0
      TSeq.empty 0 false 0
      i ((msource m)))
    messages m := messages m - (1 : Int)
    messages reply := messages reply + (1 : Int)
-- FINITE: end
  else
    if ¬ logOk then
-- FINITE: rewritten update
--|       messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|         (if M =
--|           (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
--|             0 false 0 0
--|             TSeq.empty 0 false 0
--|             i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 false 0
        i ((msource m)))
      messages m := messages m - (1 : Int)
      messages reply := messages reply + (1 : Int)
-- FINITE: end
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
-- FINITE: rewritten update
--|       messages M := messages M - (if M = m then (1 : Int) else (0 : Int)) +
--|         (if M =
--|           (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
--|             0 false 0 0
--|             TSeq.empty 0 true ((mprevLogIndex m) + (TSeq.len (mentries m)))
--|             i ((msource m))) then (1 : Int) else (0 : Int))
-- FINITE: becomes
      let reply :=
        (makeMessage (.AppendEntriesResponse) ((msubtype m)) ((mterm m)) 0
        0 false 0 0
        TSeq.empty 0 true ((mprevLogIndex m) + (TSeq.len (mentries m)))
        i ((msource m)))
      messages m := messages m - (1 : Int)
      messages reply := messages reply + (1 : Int)
-- FINITE: end
      currentTerm i := (mterm m)
      pcRole i := Follower
      if (mterm m) > oldTerm then
        votedFor i := nilServer
        votedForDef i := false
        persistedTerm i := (mterm m)
      -- RecordEvents; `currentTerm'[i]` is `(mterm m)`.
      if newCommitIdx > oldCommit then
        commitHistory (makeCommit i ((mterm m)) (TSeq.subSeq newLog 1 newCommitIdx)) := true
}

action HandleReplicateResponse {
  let m :| messages m > 0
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
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
}

action HandleHeartbeatResponse {
  let m :| messages m > 0
  require (mtype m) = (.AppendEntriesResponse)
  require (msubtype m) = (.Heartbeat)
  let i := (mdest m)
  require pcRole i = Leader
  leaseContact i := FinSet.insert (msource m) (leaseContact i)
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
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
    commitHistory (makeCommit i (currentTerm i) ((TSeq.subSeq (logs i) 1 newCommitIdx))) := true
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
  let m :| messages m > 0
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
}

-- The source's four `mtype` disjuncts all carry the same term test, so their
-- disjunction is exactly `(mterm m) < currentTerm[(mdest m)]`.
action DropStaleMessage {
  let m :| messages m > 0
  require (mterm m) < currentTerm (mdest m)
-- FINITE: rewritten update
--|   messages M := messages M - (if M = m then (1 : Int) else (0 : Int))
-- FINITE: becomes
  messages m := messages m - (1 : Int)
-- FINITE: end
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
  (∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧ 0 ≤ persistedTerm s ∧
    0 ≤ persistedVoteTerm s ∧ 0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s) ∧
  (∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t) ∧
  (∀ m, 0 ≤ messages m) ∧
  (∀ m, 0 < messages m → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)) ∧
  (∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ (entryTerm (TSeq.nth (logs s) k))) ∧
  (∀ e, electionHistory e → 0 ≤ (eterm e)) ∧
  (∀ c, commitHistory c → 0 ≤ (cterm c))

-- FINITE: instantiation
-- FINITE: becomes
/-! ### The executable instance

Server sets are `OrdList (Fin 2)` with their own operations
(`TLA.FinSet.ofLawfulTSet`). Logs are `List` with `TLA.listSeq`, the global
instance of `TLA.TSeq`. The theory's functions are `Finite.…` below, the
record functions the structures' constructors and projections; `finiteTheory`
(below) collects them, and the search profile `FiniteInst.check.lean` passes it
to `#model_check`. `firstNew` and `latestConfigIdxIn` use `Bool`
predicates; the laws are proved of them below. -/
instance finiteServerSets : TLA.FinSet server serverSet := TLA.FinSet.ofLawfulTSet

namespace Finite

/-- Members are numbered in `OrdList` order, from `0`. -/
def setIndex (s : serverSet) (x : server) : Int := ((TSet.toList s).idxOf x : Int)
def setAt (s : serverSet) (k : Int) : server := (TSet.toList s).getD k.toNat 0

/-- The least `j < n` with `p j`, or `n`. -/
def firstWhere (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p 0 then 0 else 1 + firstWhere (fun k => p (k + 1)) n

/-- The greatest `k ∈ 1..n` with `p k`, or `0`. -/
def lastWhere (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else lastWhere p n

def mismatch (old entries : logSeq) (prev : Int) (j : Nat) : Bool :=
  decide ((old.length : Int) < prev + (j : Int) + 1 ∨
    (TLA.listNth old (prev + (j : Int) + 1)).term ≠ (TLA.listNth entries ((j : Int) + 1)).term)

def firstNew (old entries : logSeq) (prev : Int) : Int :=
  (firstWhere (mismatch old entries prev) entries.length : Int) + 1

def isConfigIndex (s : logSeq) (k : Int) : Bool :=
  decide (1 ≤ k ∧ k ≤ (s.length : Int) ∧ (TLA.listNth s k).kind = EntryKind.ConfigEntry)

def latestConfigIdxIn (s : logSeq) (bound : Int) : Int :=
  lastWhere (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound)) s.length

end Finite

/-! ### Executable choices and decisions

`let m :| messages m > 0` takes the messages the sparse field stores with a
positive count: every message with a positive count, since the field is never
written at every message (no wildcard write is left) and so stays a map,
whose unstored entries are `0`. The list is given as a partial candidate list
(`#refinement_partial_executable` after `#gen_spec` extracts the model with
`#extract`, not `#extract!`) only because
the field's executable type also has a closure case, which this model never
builds; that case panics (logically `[]`), stopping the search.
`AdvanceCommitIndex`'s `newCommitIdx : Int :| P` takes every `P` in
`oldCommit+1 .. lastIdx`, a range `P` implies, so the list is complete. -/

open Veil in
instance (priority := high + 300) positiveMessages {α : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : NotNecessarilyFinmapLikeUpdates.HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) :
    MultiExtractor.PartialCandidates
      (fun m => NotNecessarilyFinmapLikeUpdates.HybridFinmapLike.get e fc m > 0) where
  find _ := (match fc with
    | .concrete stored => stored.keys
    -- Never built by this model; listing nothing would drop transitions silently.
    | .canonical _ => panic! "FiniteInst: a field over records is a closure; this model never builds one").filter
      (fun k => decide (NotNecessarilyFinmapLikeUpdates.HybridFinmapLike.get e fc k > 0))
  find_then x h := by simpa using (List.mem_filter.mp h).2

/-- The integers in `a+1 .. b`. -/
def Finite.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun (k : Nat) => a + 1 + (k : Int)

theorem Finite.mem_range (a b x : Int) : x ∈ Finite.range a b ↔ a < x ∧ x ≤ b := by
  simp only [Finite.range, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(x - a - 1).toNat, by omega, by omega⟩

instance (priority := high + 300) intRangeCandidates (a b : Int) (Q : Int → Prop) [DecidablePred Q] :
    MultiExtractor.Candidates (fun x : Int => a < x ∧ x ≤ b ∧ Q x) where
  find _ := (Finite.range a b).filter fun x => decide (Q x)
  find_iff x := by
    simp only [List.mem_filter, Finite.mem_range, decide_eq_true_eq, and_assoc]

instance (priority := high + 300) intRangePartialCandidates (a b : Int) (Q : Int → Prop)
    [DecidablePred Q] : MultiExtractor.PartialCandidates (fun x : Int => a < x ∧ x ≤ b ∧ Q x) :=
  @MultiExtractor.PartialCandidates.of_Candidates _ _ (intRangeCandidates a b Q)

instance (priority := high) decIntBallLt (a b : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ k : Int, a < k → k ≤ b → P k) :=
  decidable_of_iff ((Finite.range a b).all fun k => decide (P k)) (by
    simp only [List.all_eq_true, Finite.mem_range, decide_eq_true_eq]; grind)

instance (priority := high) decIntBallLe (a b : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ k : Int, a ≤ k → k ≤ b → P k) :=
  decidable_of_iff ((Finite.range (a - 1) b).all fun k => decide (P k)) (by
    simp only [List.all_eq_true, Finite.mem_range, decide_eq_true_eq]; grind)

/-- `ConfigurationSafety`'s two configuration indices, each in `1 .. Len(log)` by `configIndex`. -/
instance (priority := high) decIntBallTwoIndices (H : Prop) [Decidable H] (n : Int) (R : Int → Prop)
    [DecidablePred R] (P : Int → Int → Prop) [∀ a b, Decidable (P a b)] :
    Decidable (∀ a b : Int, H → (1 ≤ a ∧ a ≤ n ∧ R a) → (1 ≤ b ∧ b ≤ n ∧ R b) → P a b) :=
  decidable_of_iff (H → (Finite.range 0 n).all fun a => (Finite.range 0 n).all fun b =>
      decide (R a → R b → P a b)) (by
    simp only [List.all_eq_true, Finite.mem_range, decide_eq_true_eq]
    constructor
    · intro h a b hH ha hb; exact h hH a (by omega) b (by omega) ha.2.2 hb.2.2
    · intro h hH a ha b hb hRa hRb; exact h a b hH ⟨by omega, ha.2, hRa⟩ ⟨by omega, hb.2, hRb⟩)

/-! ### Quantifiers over records, decided on the stored keys

ElectionSafety, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved
and NumericDomains quantify over records, each quantifier guarded by a history
(`∀ r, h r → P r`) or a message count (`∀ m, 0 < messages m → P m`), or a bound
the count meets unstored (`∀ m, 0 ≤ messages m`). Each instance decides the
clause exactly on the stored keys of the field's map, where an unstored key
makes the guard false (reads `false` or `0`), and is proved to decide it.
Veil's hybrid type also has a closure case, which this model never builds: no
update of these fields is written for every record. Nothing decides a
quantifier over a closure, so that case is `closureCase`: `Classical`, whose
code panics, stopping the search rather than answering. -/
section StoredKeys
open Veil Veil.NotNecessarilyFinmapLikeUpdates

/-- The closure case of a field over records: never built by this model, which
writes such a field only at points. Deciding a quantifier over it would need
every record; the search stops instead. -/
unsafe def closureCaseImpl (p : Prop) : Decidable p :=
  have : Inhabited (Decidable p) := ⟨unsafeCast (isFalse id : Decidable False)⟩
  panic! "FiniteInst: a field over records is a closure; this model never builds one"

@[implemented_by closureCaseImpl]
def closureCase (p : Prop) : Decidable p := Classical.propDecidable p

variable {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- The record a stored key stands for. -/
def keyRecord (e : Veil.Equiv (Veil.IteratedProd [α]) α) (k : α) : α := (e.invFun k).1

theorem keyRecord_spec (e : Veil.Equiv (Veil.IteratedProd [α]) α) (r : α) :
    keyRecord e (e.toFun (r, ())) = r := by
  simp only [keyRecord, e.left_inv (r, ())]

theorem key_of_keyRecord (e : Veil.Equiv (Veil.IteratedProd [α]) α) (k : α) :
    e.toFun (keyRecord e k, ()) = k := by
  have := e.right_inv k
  simp only [keyRecord]
  rcases h : e.invFun k with ⟨r, u⟩
  cases u
  rw [h] at this
  exact this

/-- `∀ r, h r → P r` for a history `h`: `P` of every stored record; an unstored one is not in `h`. -/
instance (priority := high + 300) decStoredHistory (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeSet α cmp) [α] Bool) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ r, HybridFinmapLike.get e fc r = true → P r) :=
  match fc with
  | .concrete s => decidable_of_iff (s.toList.all fun k => decide (P (keyRecord e k))) (by
      simp only [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h r hr
        have : e.toFun (r, ()) ∈ s := by
          simpa [HybridFinmapLike.get, FieldRepresentation.FinmapLike.get, IteratedArrow.curry,
            FinmapLike.get, Std.ExtTreeSet.contains_iff_mem] using hr
        have := h _ (Std.ExtTreeSet.mem_toList.mpr this)
        rwa [keyRecord_spec] at this
      · intro h k hk
        apply h
        have hk' : e.toFun (keyRecord e k, ()) ∈ s := by
          rw [key_of_keyRecord]; exact Std.ExtTreeSet.mem_toList.mp hk
        simpa [HybridFinmapLike.get, FieldRepresentation.FinmapLike.get, IteratedArrow.curry,
          FinmapLike.get, Std.ExtTreeSet.contains_iff_mem] using hk')
  | .canonical _ => closureCase _

/-- An unstored key of a message count map reads `0`. -/
theorem stored_of_count_ne_zero (e : Veil.Equiv (Veil.IteratedProd [α]) α) (s : Std.ExtTreeMap α Int cmp)
    (r : α) (h : HybridFinmapLike.get e (.concrete s : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) r ≠ 0) :
    e.toFun (r, ()) ∈ s.keys := by
  rw [Std.ExtTreeMap.mem_keys]
  refine Classical.byContradiction fun hn => h ?_
  show s.getD (e.toFun (r, ())) 0 = 0
  exact Std.ExtTreeMap.getD_eq_fallback hn

/-- `∀ m, 0 < f m → P m` for a message count map `f`: `P` of every stored message with a positive
count; an unstored one counts `0`. -/
instance (priority := high + 300) decStoredPositive (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ m, 0 < HybridFinmapLike.get e fc m → P m) :=
  match fc with
  | .concrete s => decidable_of_iff (s.keys.all fun k =>
        decide (0 < HybridFinmapLike.get e (.concrete s) (keyRecord e k) → P (keyRecord e k))) (by
      simp only [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h m hm
        have := h _ (stored_of_count_ne_zero e s m fun h0 => by
          rw [h0] at hm; exact Int.lt_irrefl 0 hm)
        rw [keyRecord_spec] at this
        exact this hm
      · intro h k _; exact h _)
  | .canonical _ => closureCase _

/-- `∀ m, 0 ≤ f m` for a message count map `f`: every stored count; an unstored one is `0`. -/
instance (priority := high + 300) decStoredNonneg (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) :
    Decidable (∀ m, 0 ≤ HybridFinmapLike.get e fc m) :=
  match fc with
  | .concrete s => decidable_of_iff (s.keys.all fun k =>
        decide (0 ≤ HybridFinmapLike.get e (.concrete s) (keyRecord e k))) (by
      simp only [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h m
        by_cases hm : HybridFinmapLike.get e (.concrete s : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) m = 0
        · exact hm ▸ Int.le_refl 0
        · have := h _ (stored_of_count_ne_zero e s m hm)
          rwa [keyRecord_spec] at this
      · intro h k _; exact h _)
  | .canonical _ => closureCase _

end StoredKeys

section TwoHistories
open Veil Veil.NotNecessarilyFinmapLikeUpdates
variable {α β : Type} {cmpα : α → α → Ordering} {cmpβ : β → β → Ordering}
  [Std.TransCmp cmpα] [Std.LawfulEqCmp cmpα] [Std.TransCmp cmpβ] [Std.LawfulEqCmp cmpβ]

/-- `∀ a b, h a → h' b → P a b` (ElectionSafety, StateMachineSafety): `decStoredHistory` twice. -/
instance (priority := high + 300) decStoredHistory₂ (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeSet α cmpα) [α] Bool) (e' : Veil.Equiv (Veil.IteratedProd [β]) β)
    (fc' : HybridFinmapLike (Std.ExtTreeSet β cmpβ) [β] Bool) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    Decidable (∀ a b, HybridFinmapLike.get e fc a = true → HybridFinmapLike.get e' fc' b = true → P a b) :=
  decidable_of_iff (∀ a, HybridFinmapLike.get e fc a = true → ∀ b, HybridFinmapLike.get e' fc' b = true → P a b)
    ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

/-- `∀ a b (k : Int), h a → h' b → 1 ≤ k → k ≤ n a → P a b k` (LeaderCompleteness). -/
instance (priority := high + 300) decStoredHistory₂Range (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeSet α cmpα) [α] Bool) (e' : Veil.Equiv (Veil.IteratedProd [β]) β)
    (fc' : HybridFinmapLike (Std.ExtTreeSet β cmpβ) [β] Bool) (n : α → Int) (P : α → β → Int → Prop)
    [∀ a b k, Decidable (P a b k)] :
    Decidable (∀ a b (k : Int), HybridFinmapLike.get e fc a = true → HybridFinmapLike.get e' fc' b = true →
      1 ≤ k → k ≤ n a → P a b k) :=
  decidable_of_iff (∀ a, HybridFinmapLike.get e fc a = true → ∀ b, HybridFinmapLike.get e' fc' b = true →
      ∀ k : Int, 1 ≤ k → k ≤ n a → P a b k)
    ⟨fun h a b k ha hb => h a ha b hb k, fun h a ha b hb k => h a b k ha hb⟩

end TwoHistories

/-! ### The instance's theory satisfies the assumptions

The search does not evaluate the assumptions (laws quantified over every
integer, list and record, which nothing decides); `#assumptions_hold_for`
after `#gen_spec` proves them of `finiteTheory`, the profile's theory, and the
searches on it then set them aside (`VeilRefinement/AssumptionWitness.lean`).
The record laws hold by the structures' constructors and projections, the set
laws by `TLA.FinSet.ofLawfulTSet_lawful`, the sequence laws by `TLA.listLawful`,
and the others below. -/
instance finiteServerSetsLawful : TLA.LawfulFinSet server serverSet := TLA.FinSet.ofLawfulTSet_lawful

/-- The search's theory: `tlc.cfg`'s instance, as `FiniteInst.check.lean` passes it to `#model_check`. -/
def finiteTheory : Theory role_IndT := {
  makeEntry := logEntry.mk, entryTerm := logEntry.term, entryKind := logEntry.kind,
  entryConfig := logEntry.config, entryValue := logEntry.val,
  makeMessage := message.mk, mtype := message.mtype, msubtype := message.msubtype,
  mterm := message.mterm, mlastLogTerm := message.mlastLogTerm,
  mlastLogIndex := message.mlastLogIndex, mvoteGranted := message.mvoteGranted,
  mprevLogIndex := message.mprevLogIndex, mprevLogTerm := message.mprevLogTerm,
  mentries := message.mentries, mcommitIndex := message.mcommitIndex,
  msuccess := message.msuccess, mmatchIndex := message.mmatchIndex,
  msource := message.msource, mdest := message.mdest,
  makeElection := electionRec.mk, eserver := electionRec.eserver,
  eterm := electionRec.eterm, eentries := electionRec.eentries,
  makeCommit := commitRec.mk, cserver := commitRec.cserver,
  cterm := commitRec.cterm, centries := commitRec.centries,
  setIndex := Finite.setIndex, setAt := Finite.setAt,
  firstNew := Finite.firstNew, latestConfigIdxIn := Finite.latestConfigIdxIn,
  allServers := OrdList.ofList [0, 1],
  isValue := fun v => decide (v ≠ 0),
  NilValue := 0,
  nilServer := 0
}

namespace Finite
open TLA

theorem mem_iff (s : serverSet) (x : server) : FinSet.mem x s = true ↔ x ∈ TSet.toList s :=
  TSet.toList_contains_iff x s
theorem card_eq (s : serverSet) : FinSet.card s = ((TSet.toList s).length : Int) := by
  show ((TSet.count s : Nat) : Int) = _
  rw [LawfulTSet.count_eq_length]

theorem set_index_range (s : serverSet) (x : server) (h : FinSet.mem x s = true) :
    0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s := by
  have := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  rw [card_eq]; unfold setIndex; omega

theorem set_index_inverse (s : serverSet) (x : server) (h : FinSet.mem x s = true) :
    setAt s (setIndex s x) = x := by
  have hlt := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  simp only [setAt, setIndex, Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  exact List.getElem_idxOf hlt

theorem set_index_onto (s : serverSet) (k : Int) (h0 : 0 ≤ k) (hk : k < FinSet.card s) :
    FinSet.mem (setAt s k) s = true ∧ setIndex s (setAt s k) = k := by
  rw [card_eq] at hk
  have hlt : k.toNat < (TSet.toList s).length := by omega
  have hat : setAt s k = (TSet.toList s)[k.toNat] := by
    simp only [setAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hat, mem_iff]
  refine ⟨List.getElem_mem hlt, ?_⟩
  simp only [setIndex]
  rw [List.Nodup.idxOf_getElem (LawfulTSet.toList_nodup s)]
  omega

/-- `allServers` is both servers. -/
theorem all_servers_total (s : server) : FinSet.mem s (OrdList.ofList [0, 1] : serverSet) = true := by
  rw [mem_iff]
  show s ∈ OrdList.ofList.inner [0, 1]
  rw [(OrdList.ofList.inner_spec [0, 1]).2]
  revert s; decide

/-- `SubSeq`'s length, `Max(0, hi - lo + 1)`, from `TLA.listLawful`'s two laws. -/
theorem subseq_length (s : logSeq) (lo hi : Int) : TSeq.len (TSeq.subSeq s lo hi) = maxI 0 (hi - lo + 1) := by
  by_cases h : 0 ≤ hi - lo + 1
  · rw [TLA.LawfulTSeq.len_subSeq s lo hi h]; unfold maxI; split <;> omega
  · rw [TLA.LawfulTSeq.len_subSeq_empty s lo hi (by omega)]; unfold maxI; split <;> omega

theorem firstWhere_le (p : Nat → Bool) (n : Nat) : firstWhere p n ≤ n := by
  induction n generalizing p with
  | zero => simp [firstWhere]
  | succ n ih =>
    simp only [firstWhere]
    split
    · omega
    · have := ih (fun k => p (k + 1)); omega

theorem firstWhere_before (p : Nat → Bool) (n j : Nat) (h : j < firstWhere p n) : p j = false := by
  induction n generalizing p j with
  | zero => simp [firstWhere] at h
  | succ n ih =>
    simp only [firstWhere] at h
    split at h
    · omega
    · rename_i hp
      cases j with
      | zero => simpa using hp
      | succ j => exact ih (fun k => p (k + 1)) j (by omega)

theorem firstWhere_hit (p : Nat → Bool) (n : Nat) (h : firstWhere p n < n) : p (firstWhere p n) = true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    simp only [firstWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp
      simpa [hp, Nat.add_comm] using ih (fun k => p (k + 1)) (by omega)

theorem lastWhere_le (p : Nat → Bool) (n : Nat) : lastWhere p n ≤ n := by
  induction n with
  | zero => simp [lastWhere]
  | succ n ih => simp only [lastWhere]; split <;> omega

theorem lastWhere_member (p : Nat → Bool) (n : Nat) (h : lastWhere p n ≠ 0) : p (lastWhere p n) = true := by
  induction n with
  | zero => simp [lastWhere] at h
  | succ n ih =>
    simp only [lastWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp; simpa [hp] using ih h

theorem lastWhere_greatest (p : Nat → Bool) (n k : Nat) (hk0 : 1 ≤ k) (hkn : k ≤ n) (hpk : p k = true) :
    k ≤ lastWhere p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [lastWhere]
    split
    · omega
    · rename_i hp
      have : k ≤ n := by
        by_cases h : k ≤ n
        · exact h
        · have heq : k = n + 1 := by omega
          exact False.elim (hp (heq ▸ hpk))
      exact ih this

theorem len_eq (s : logSeq) : TSeq.len s = (s.length : Int) := rfl
theorem nth_eq (s : logSeq) (k : Int) : TSeq.nth s k = TLA.listNth s k := rfl

theorem first_new_range (old entries : logSeq) (prev : Int) (_ : 0 ≤ prev) :
    1 ≤ firstNew old entries prev ∧ firstNew old entries prev ≤ TSeq.len entries + 1 := by
  have h := firstWhere_le (mismatch old entries prev) entries.length
  simp only [firstNew, len_eq]
  omega

theorem first_new_before (old entries : logSeq) (prev j : Int) (_ : 0 ≤ prev)
    (hj : 1 ≤ j) (hlt : j < firstNew old entries prev) :
    prev + j ≤ TSeq.len old ∧ (TSeq.nth old (prev + j)).term = (TSeq.nth entries j).term := by
  have hjcast : ((j - 1).toNat : Int) + 1 = j := by omega
  have h := firstWhere_before (mismatch old entries prev) entries.length (j - 1).toNat
    (by unfold firstNew at hlt; omega)
  simp only [mismatch, Int.add_assoc, hjcast, decide_eq_false_iff_not, not_or, Decidable.not_not] at h
  exact ⟨by rw [len_eq]; omega, h.2⟩

theorem first_new_mismatch (old entries : logSeq) (prev : Int) (_ : 0 ≤ prev)
    (hlt : firstNew old entries prev ≤ TSeq.len entries) :
    TSeq.len old < prev + firstNew old entries prev ∨
      (TSeq.nth old (prev + firstNew old entries prev)).term ≠
        (TSeq.nth entries (firstNew old entries prev)).term := by
  have h := firstWhere_hit (mismatch old entries prev) entries.length
    (by unfold firstNew at hlt; rw [len_eq] at hlt; omega)
  simpa only [mismatch, firstNew, Int.add_assoc, decide_eq_true_eq, len_eq, nth_eq] using h

def configIndexProp (s : logSeq) (k : Int) : Prop :=
  1 ≤ k ∧ k ≤ TSeq.len s ∧ (TSeq.nth s k).kind = EntryKind.ConfigEntry

theorem isConfigIndex_iff (s : logSeq) (k : Int) : isConfigIndex s k = true ↔ configIndexProp s k := by
  simp only [isConfigIndex, configIndexProp, decide_eq_true_eq, len_eq, nth_eq]

theorem latest_config_member (s : logSeq) (bound : Int) (hn : latestConfigIdxIn s bound ≠ 0) :
    configIndexProp s (latestConfigIdxIn s bound) ∧ latestConfigIdxIn s bound ≤ bound := by
  have h := lastWhere_member (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound)) s.length
    (fun h => hn (by simp only [latestConfigIdxIn, h, Int.natCast_zero]))
  simp only [Bool.and_eq_true, decide_eq_true_eq, isConfigIndex_iff] at h
  exact h

theorem latest_config_greatest (s : logSeq) (bound k : Int)
    (hk : configIndexProp s k) (hb : k ≤ bound) : k ≤ latestConfigIdxIn s bound := by
  have hk0 : 1 ≤ k := hk.1
  have hcast : (k.toNat : Int) = k := by omega
  have h := lastWhere_greatest (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound))
    s.length k.toNat (by omega)
    (by have h1 := hk.2.1; rw [len_eq] at h1; omega)
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, isConfigIndex_iff, hcast]; exact ⟨hk, hb⟩)
  unfold latestConfigIdxIn
  omega

theorem latest_config_empty (s : logSeq) (bound : Int) :
    latestConfigIdxIn s bound = 0 ↔ ¬ ∃ k : Int, configIndexProp s k ∧ k ≤ bound := by
  constructor
  · intro he ⟨k, hk, hb⟩
    have h := latest_config_greatest s bound k hk hb
    have h0 : 1 ≤ k := hk.1
    omega
  · intro hn
    by_cases he : latestConfigIdxIn s bound = 0
    · exact he
    · exact False.elim (hn ⟨_, latest_config_member s bound he⟩)
end Finite
-- FINITE: end
-- INVEIL_INVARIANTS
#gen_spec
-- FINITE: instantiation
-- FINITE: becomes
-- The assumptions hold for the search's theory (`finiteTheory`, above), so
-- the searches on it do not evaluate them; and the executable model, built
-- with the partial candidate list `positiveMessages` (`#extract`, not `#extract!`).
#assumptions_hold_for finiteTheory by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- The records: constructors and projections.
  · exact fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  -- The server sets.
  · exact TLA.LawfulFinSet.ext
  · exact TLA.LawfulFinSet.mem_empty
  · exact TLA.LawfulFinSet.mem_insert
  · exact TLA.LawfulFinSet.mem_remove
  · exact TLA.LawfulFinSet.mem_inter
  · exact TLA.LawfulFinSet.card_nonneg
  · exact TLA.LawfulFinSet.card_empty
  · exact TLA.LawfulFinSet.card_insert
  · exact TLA.LawfulFinSet.card_remove
  · exact Finite.set_index_range
  · exact Finite.set_index_inverse
  · exact Finite.set_index_onto
  -- The logs: `TLA.listLawful`.
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact TLA.LawfulTSeq.len_concat
  · exact TLA.LawfulTSeq.nth_concat_left
  · exact TLA.LawfulTSeq.nth_concat_right
  · exact Finite.subseq_length
  · exact fun s lo hi k h1 h2 _ _ => TLA.LawfulTSeq.nth_subSeq s lo hi k h1 h2
  -- The log functions.
  · exact Finite.first_new_range
  · exact Finite.first_new_before
  · exact Finite.first_new_mismatch
  · exact Finite.latest_config_empty
  · exact Finite.latest_config_member
  · exact Finite.latest_config_greatest
  -- The constants.
  · exact Finite.all_servers_total
  · exact ⟨1, rfl⟩
  · decide
#refinement_partial_executable
-- FINITE: end
-- INVEIL_CHECK
#register_module

end HashicorpRaft
