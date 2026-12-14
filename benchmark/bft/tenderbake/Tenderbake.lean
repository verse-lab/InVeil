import VeilRefinement.Frontend
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.IntervalCases

/-! Tenderbake safety at TezEdge revision bd4538407bd54b137a436e71cbb491b3b7f2e03e.
The target is Agreement from the published MC_safety configuration. -/

namespace TenderbakeData

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

inductive Phase
  | P | P_ | PE | PE_ | E | E_
  deriving DecidableEq, Inhabited, Repr, Hashable

instance : Veil.Enumeration Phase where
  allValues := [.P, .P_, .PE, .PE_, .E, .E_]
  complete := by intro p; cases p <;> simp

-- The hash is symmetric in all members, so equal Finsets hash identically.
private def memberHash [Hashable α] (x : α) : Nat :=
  (hash x).toNat

instance [Hashable α] : Hashable (Finset α) where
  hash s := UInt64.ofNat (s.fold (· + ·) 0 memberHash)

-- Mathlib's generic Finset Repr calls noncomputable toList. Sort the
-- rendered members instead so extracted choices can be printed.
instance (priority := 2000) [Repr α] : Repr (Finset α) where
  reprPrec s _ := repr ((s.val.map reprStr).sort (· ≤ ·))

@[veil_decl] structure Preendorsement (node : Type) where
  sender : node
  level : Int
  round : Int
  pred : Option Int
  value : Bool
  deriving DecidableEq, Inhabited

@[veil_decl] structure Endorsement (node : Type) where
  sender : node
  level : Int
  round : Int
  pred : Option Int
  pqc : Finset (Preendorsement node)
  deriving DecidableEq, Inhabited

@[veil_decl] structure Proposal (node : Type) where
  sender : node
  level : Int
  round : Int
  pred : Option Int
  eqc : Finset (Endorsement node)
  value : Bool
  endorsableRound : Int
  pqc : Finset (Preendorsement node)
  deriving DecidableEq, Inhabited

@[veil_decl] inductive Message (node : Type)
  | propose (message : Proposal node)
  | preendorse (message : Preendorsement node)
  | preendorsements (message : Endorsement node)
  | endorse (message : Endorsement node)
  deriving DecidableEq, Inhabited

@[veil_decl] structure Block (node : Type) where
  level : Int
  round : Int
  pred : Option Int
  proposer : Option node
  eqc : Finset (Endorsement node)
  contents : Option Bool
  deriving DecidableEq, Inhabited

@[veil_decl] inductive ChainProof (node : Type)
  | endorsements (messages : Finset (Endorsement node))
  | proposals (messages : Finset (Proposal node))
  deriving DecidableEq, Inhabited

@[veil_decl] inductive Event (node : Type)
  | newChain (chain : List (Block node)) (proof : ChainProof node)
  | newMessage (message : Message node)
  | pqc (votes : Finset (Preendorsement node))
  deriving DecidableEq, Inhabited

@[veil_decl] structure Local (node : Type) where
  messages : Finset (Message node)
  blockchain : List (Block node)
  headCert : Finset (Endorsement node)
  level : Int
  round : Int
  phase : Phase
  lockedValue : Option Bool
  lockedRound : Int
  endorsableValue : Option Bool
  endorsableRound : Int
  preendorsementQC : Finset (Preendorsement node)
  deriving DecidableEq, Inhabited

/-- A fixed choice per extensional set. The source leaves an empty pick unspecified. -/
structure Choices (node : Type) where
  preendorsement : Finset (Preendorsement node) → Preendorsement node
  endorsement : Finset (Endorsement node) → Endorsement node
  proposal : Finset (Proposal node) → Proposal node
  value : Finset Bool → Bool
  number : Finset Int → Int
  pqc : Finset (Finset (Preendorsement node)) → Finset (Preendorsement node)
  outsideChain : List (Block node) → Int → Block node
  deriving Inhabited

def Choices.Valid (choice : Choices node) : Prop :=
  (∀ s, s.Nonempty → choice.preendorsement s ∈ s) ∧
  (∀ s, s.Nonempty → choice.endorsement s ∈ s) ∧
  (∀ s, s.Nonempty → choice.proposal s ∈ s) ∧
  (∀ s, s.Nonempty → choice.value s ∈ s) ∧
  (∀ s, s.Nonempty → choice.number s ∈ s) ∧
  (∀ s, s.Nonempty → choice.pqc s ∈ s)

instance [Nonempty node] : Nonempty (Choices node) := by
  obtain ⟨element⟩ := ‹Nonempty node›
  let _ : Inhabited node := ⟨element⟩
  exact ⟨default⟩

def genesis : Block node := ⟨0, 0, none, none, ∅, some true⟩

def head (s : Local node) : Block node := s.blockchain.headD genesis

def prevLevel (s : Local node) : Int := if s.level ≤ 1 then 0 else s.level - 1

def prevBlock (choice : Choices node) (s : Local node) : Block node :=
  if s.level ≤ 1 then genesis
  else
    let i := s.level - (s.level - 1)
    if i ≤ 0 then choice.outsideChain s.blockchain i
    else (s.blockchain[(i - 1).toNat]?).getD (choice.outsideChain s.blockchain i)

/-- The stored chains run newest to oldest. -/
def isPrefix [DecidableEq node] (s t : List (Block node)) : Prop :=
  s.reverse <+: t.reverse

instance [DecidableEq node] (s t : List (Block node)) : Decidable (isPrefix s t) :=
  inferInstanceAs (Decidable (s.reverse <+: t.reverse))

def msgLevel : Message node → Int
  | .propose m => m.level
  | .preendorse m => m.level
  | .preendorsements m | .endorse m => m.level

def msgRound : Message node → Int
  | .propose m => m.round
  | .preendorse m => m.round
  | .preendorsements m | .endorse m => m.round

def msgPred : Message node → Option Int
  | .propose m => m.pred
  | .preendorse m => m.pred
  | .preendorsements m | .endorse m => m.pred

def asProposal : Message node → Option (Proposal node)
  | .propose m => some m
  | _ => none

def asPreendorsement : Message node → Option (Preendorsement node)
  | .preendorse m => some m
  | _ => none

def asEndorsement : Message node → Option (Endorsement node)
  | .endorse m => some m
  | _ => none

def proposalMsgs [DecidableEq node] (s : Local node) : Finset (Proposal node) :=
  (s.messages.image asProposal).eraseNone

def preendorseMsgs [DecidableEq node] (s : Local node) : Finset (Preendorsement node) :=
  (s.messages.image asPreendorsement).eraseNone

def endorseMsgs [DecidableEq node] (s : Local node) : Finset (Endorsement node) :=
  (s.messages.image asEndorsement).eraseNone

private theorem mem_endorseMsgs [DecidableEq node] {s : Local node} {e : Endorsement node} :
    e ∈ endorseMsgs s ↔ Message.endorse e ∈ s.messages := by
  simp only [endorseMsgs, Finset.mem_eraseNone, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, he⟩
    cases m <;> simp_all [asEndorsement]
  · intro he
    exact ⟨.endorse e, he, rfl⟩

private def preendorsementMatches (s : Local node) (key : Option Int × Bool)
    (m : Preendorsement node) : Prop :=
  m.level = s.level ∧ m.round = s.round ∧ m.pred = key.1 ∧ m.value = key.2

private instance (s : Local node) (key : Option Int × Bool) :
    DecidablePred (preendorsementMatches s key) :=
  by intro m; unfold preendorsementMatches; infer_instance

private def preendorsementGroup [DecidableEq node] (s : Local node)
    (ps : Finset (Preendorsement node)) (key : Option Int × Bool) : Finset (Preendorsement node) :=
  ps.filter (preendorsementMatches s key)

private def isLargestGroup (collections : Finset (Finset (Preendorsement node)))
    (votes : Finset (Preendorsement node)) : Prop :=
  ∀ other ∈ collections, other.card ≤ votes.card

private instance [DecidableEq node] (collections : Finset (Finset (Preendorsement node))) :
    DecidablePred (isLargestGroup collections) :=
  by intro votes; unfold isLargestGroup; infer_instance

def preendorseMsgsForPQC [DecidableEq node] (choice : Choices node) (s : Local node) :
    Finset (Preendorsement node) :=
  let ps := preendorseMsgs s
  let hs := ps.image Preendorsement.pred
  let us := ps.image Preendorsement.value
  let collections := (hs ×ˢ us).image (preendorsementGroup s ps)
  if ps = ∅ then ∅
  else choice.pqc (collections.filter (isLargestGroup collections))

structure CertificateFields (node : Type) where
  level : Int
  round : Int
  pred : Option Int
  value : Bool
  senders : Finset node

def pqcOfMsgs [DecidableEq node] (choice : Choices node) (votes : Finset (Preendorsement node)) :
    CertificateFields node :=
  if votes = ∅ then ⟨0, 0, none, true, ∅⟩
  else
    let m := choice.preendorsement votes
    ⟨m.level, m.round, m.pred, m.value, votes.image Preendorsement.sender⟩

def eqcOfMsgs [DecidableEq node] (choice : Choices node) (votes : Finset (Endorsement node)) :
    CertificateFields node :=
  if votes = ∅ then ⟨0, 0, none, true, ∅⟩
  else
    let m := choice.endorsement votes
    ⟨m.level, m.round, m.pred, (choice.preendorsement m.pqc).value,
      votes.image Endorsement.sender⟩

def blockOfProposal (m : Proposal node) : Block node :=
  ⟨m.level, m.round, m.pred, some m.sender, m.eqc, some m.value⟩

def getPQC : Message node → Option (Finset (Preendorsement node))
  | .propose m => some m.pqc
  | .preendorsements m | .endorse m => some m.pqc
  | .preendorse _ => none

def getCertificate [DecidableEq node] (choice : Choices node) :
    ChainProof node → Finset (Endorsement node)
  | .endorsements cert => cert
  | .proposals ps => if ps = ∅ then ∅ else (choice.proposal ps).eqc

def proposedValue [DecidableEq node] (choice : Choices node) (s : Local node) : Option Bool :=
  let values := (proposalMsgs s).image Proposal.value
  if values = ∅ then none else some (choice.value values)

def validCertificate [DecidableEq node] (committee : Int → Finset node)
    (l r : Int) (h : Option Int) (u : Option Bool) (qc : CertificateFields node) : Prop :=
  (l = 1 ∧ r = 1) ∨
    (qc.level = l ∧ qc.round = r ∧ qc.pred = h ∧ some qc.value = u ∧ qc.senders ⊆ committee l)

instance [DecidableEq node] (committee : Int → Finset node) (l r : Int) (h : Option Int)
    (u : Option Bool) (qc : CertificateFields node) :
    Decidable (validCertificate committee l r h u qc) := by
  unfold validCertificate
  infer_instance

def quorumOf [DecidableEq node] (faulty comm senders : Finset node) : Prop :=
  senders ⊆ comm ∧ 2 * (senders ∩ faulty).card + 1 ≤ senders.card

instance [DecidableEq node] (faulty comm senders : Finset node) :
    Decidable (quorumOf faulty comm senders) := by
  unfold quorumOf
  infer_instance

def isValidMessage [DecidableEq node] (choice : Choices node) (hashValue : Int)
    (faulty : Finset node) (committee : Int → Finset node) (proposer : Int → Int → node)
    (s : Local node) (m : Message node) : Bool :=
  match m with
  | .propose msg =>
    let pb := prevBlock choice s
    let prev := prevLevel s
    if msg.sender = proposer s.level msg.round ∧
        (s.level = 1 ∨ quorumOf faulty (committee prev) (msg.eqc.image Endorsement.sender)) ∧
        validCertificate committee prev pb.round pb.pred pb.contents (eqcOfMsgs choice msg.eqc) ∧
        ((msg.pqc = ∅ ∧ msg.endorsableRound = 0) ∨
          let q := choice.preendorsement msg.pqc
          q.value = msg.value ∧ q.round = msg.endorsableRound ∧
          validCertificate committee s.level msg.endorsableRound (some hashValue) (some msg.value)
            (pqcOfMsgs choice msg.pqc))
    then true else false
  | .preendorse msg =>
    if msg.sender ∈ committee s.level ∧ msg.level = s.level ∧
        (msg.round = s.round ∨ msg.round = s.round + 1) ∧ msg.pred = some hashValue
    then true else false
  | .endorse msg =>
    if msg.sender ∈ committee s.level ∧ msg.level = s.level ∧
        (msg.round = s.round ∨ msg.round = s.round + 1) ∧ msg.pred = some hashValue
    then true else false
  | .preendorsements msg =>
    let u := (choice.preendorsement msg.pqc).value
    if msg.sender ∈ committee s.level ∧ msg.level = s.level ∧
        (msg.round = s.round ∨ msg.round = s.round + 1) ∧ msg.pred = some hashValue ∧
        validCertificate committee s.level msg.round (head s).pred (some u) (pqcOfMsgs choice msg.pqc)
    then true else false

def updateState [DecidableEq node] (s : Local node) (chain : List (Block node))
    (cert : Finset (Endorsement node)) : Local node :=
  if isPrefix s.blockchain.tail chain then
    { s with blockchain := chain, headCert := cert, level := Int.ofNat chain.length, round := 1 }
  else { s with round := s.round + 1 }

def chainAndCert [DecidableEq node] (s : Local node) : Event node :=
  let props := proposalMsgs s
  .newChain s.blockchain (if props = ∅ then .endorsements s.headCert else .proposals props)

def pullChain [DecidableEq node] (processes : Finset node) (states : node → Local node)
    (evts : Finset (Event node)) : Finset (Event node) :=
  evts ∪ processes.image (chainAndCert ∘ states)

def updateEndorsable [DecidableEq node] (choice : Choices node) (threshold : Nat)
    (s : Local node) (m : Message node) : Local node :=
  if msgRound m = s.round then
    let current := preendorseMsgsForPQC choice s
    let votes := match m with
      | .preendorse v => insert v current
      | .endorse v => current ∪ v.pqc
      | _ => current
    if threshold ≤ votes.card then
      let value := some (choice.preendorsement votes).value
      let next := { s with
        endorsableValue := value
        endorsableRound := s.round
        preendorsementQC := votes }
      match m with
      | .endorse _ =>
        if s.phase = .E ∨ s.phase = .E_ then
          { next with lockedValue := value, lockedRound := s.round }
        else next
      | _ => next
    else
      match m with
      | .propose _ | .preendorsements _ =>
        let votes := (getPQC m).getD ∅
        let qc := pqcOfMsgs choice votes
        if s.endorsableRound < qc.round then
          { s with
            endorsableValue := some qc.value
            endorsableRound := qc.round
            preendorsementQC := votes }
        else s
      | _ => s
  else s

private def matchesRound (l r : Int) (m : Message node) : Prop :=
  msgLevel m = l ∧ msgRound m = r

private instance (l r : Int) : DecidablePred (matchesRound (node := node) l r) :=
  by intro m; unfold matchesRound; infer_instance

def filterMessages [DecidableEq node] (msgs : Finset (Message node)) (l r : Int) :
    Finset (Message node) :=
  msgs.filter (matchesRound l r)

def retainEvent (choice : Choices node) (l : Int) : Event node → Prop
  | .newChain _ _ => True
  | .newMessage m => l < msgLevel m
  | .pqc votes => l < (choice.preendorsement votes).level

instance (choice : Choices node) (l : Int) : DecidablePred (retainEvent choice l) :=
  by intro e; cases e <;> unfold retainEvent <;> infer_instance

def filterEvents [DecidableEq node] (choice : Choices node) (evts : Finset (Event node))
    (l : Int) : Finset (Event node) :=
  evts.filter (retainEvent choice l)

def betterHead [DecidableEq node] (choice : Choices node) (s : Local node)
    (chain : List (Block node)) (cert : Finset (Endorsement node)) : Prop :=
  cert.Nonempty ∧
    s.endorsableRound = 0 ∧ (chain.headD (choice.outsideChain chain 1)).round <
      (prevBlock choice s).round

instance [DecidableEq node] (choice : Choices node) (s : Local node) (chain : List (Block node))
    (cert : Finset (Endorsement node)) : Decidable (betterHead choice s chain cert) := by
  unfold betterHead
  infer_instance

def justify [DecidableEq node] (choice : Choices node) (committee : Int → Finset node)
    (threshold : Nat) (b : Block node) (cert : Finset (Endorsement node)) : Bool :=
  if validCertificate committee b.level b.round b.pred b.contents (eqcOfMsgs choice cert) ∧
      threshold ≤ cert.card ∧ b.eqc = cert
  then true else false

def isValidValue [DecidableEq node] (choice : Choices node) (hashValue : Int)
    (committee : Int → Finset node) (proposer : Int → Int → node) (threshold : Nat)
    (b prev : Block node) : Bool :=
  if b.pred = some hashValue ∧
      b.proposer = some (proposer b.level b.round) ∧
      (b.eqc.image Endorsement.sender) ⊆ committee prev.level ∧
      choice.number (b.eqc.image Endorsement.level) = b.level ∧
      choice.number (b.eqc.image Endorsement.round) = b.round ∧ threshold ≤ b.eqc.card
  then true else false

def biMap [DecidableEq node] (f : Block node → Block node → Bool) : List (Block node) → Bool
  | [] => true
  | [b] => if b = genesis then true else false
  | b :: c :: rest => f b c && biMap f (c :: rest)

def validChain [DecidableEq node] (choice : Choices node) (hashValue : Int)
    (committee : Int → Finset node) (proposer : Int → Int → node) (threshold : Nat)
    (chain : List (Block node)) (cert : Finset (Endorsement node)) : Bool :=
  if chain = [genesis] then true
  else justify choice committee threshold (chain.headD (choice.outsideChain chain 1)) cert &&
    biMap (isValidValue choice hashValue committee proposer threshold) chain

def decision [DecidableEq node] (proposer : Int → Int → node) (hashValue : Int)
    (threshold : Nat) (s : Local node) : Option (Block node × Finset (Endorsement node)) :=
  let votes := endorseMsgs s
  if votes.card < threshold then none
  else some
    (⟨s.level, s.lockedRound, some hashValue, some (proposer s.level s.lockedRound),
      votes, s.lockedValue⟩, votes)

def handleEvent [DecidableEq node] (choice : Choices node) (hashValue : Int)
    (faulty : Finset node) (committee : Int → Finset node) (proposer : Int → Int → node)
    (threshold : Nat) (processes : Finset node) (states : node → Local node)
    (p : node) (oldEvents : Finset (Event node)) (ev : Event node) (nextPhase : Phase) :
    Option (Local node × Finset (Event node)) :=
  let s := states p
  let removed := oldEvents.erase ev
  let next := { s with phase := nextPhase }
  match ev with
  | .newChain chain proof =>
    let cert := getCertificate choice proof
    if validChain choice hashValue committee proposer threshold chain cert = false then none
    else if s.level < Int.ofNat chain.length ∨
        (Int.ofNat chain.length = s.level ∧ betterHead choice s chain cert) then
      -- The source conjoins two equations for events'. Keep both constraints.
      if filterEvents choice oldEvents s.level = removed then
        let updated := updateState s chain cert
        some ({ updated with
          phase := nextPhase
          messages := filterMessages s.messages updated.level updated.round }, removed)
      else none
    else if Int.ofNat chain.length = s.level then none
    else some (next, removed)
  | .newMessage m =>
    if msgLevel m = s.level ∧ msgPred m = some hashValue ∧
        (msgRound m = s.round ∨ msgRound m = s.round + 1) then
      if isValidMessage choice hashValue faulty committee proposer s m then
        let updated := updateEndorsable choice threshold s m
        some ({ updated with phase := nextPhase, messages := insert m s.messages }, removed)
      else some (next, removed)
    else if (msgLevel m = s.level ∧ msgPred m ≠ some hashValue) ∨ s.level < msgLevel m then
      some (next, pullChain processes states removed)
    else some (next, removed)
  | .pqc votes =>
    some ({ next with messages := s.messages ∪ votes.image Message.preendorse }, removed)

def advanceState [DecidableEq node] (choice : Choices node) (hashValue : Int)
    (proposer : Int → Int → node) (threshold : Nat) (p : node)
    (s : Local node) (pending : Finset (Event node)) :
    Local node × Finset (Event node) :=
  match decision proposer hashValue threshold s with
  | none =>
    let r := s.round + 1
    ({ s with
      round := r
      messages := filterMessages s.messages s.level r
      phase := if p = proposer s.level r then .P else .P_ }, pending)
  | some (b, cert) =>
    let next := updateState s (b :: s.blockchain) cert
    ({ next with
      lockedValue := none
      lockedRound := 0
      endorsableValue := none
      endorsableRound := 0
      preendorsementQC := ∅
      messages := filterMessages s.messages next.level next.round
      phase := if p = proposer next.level next.round then .P else .P_ },
      filterEvents choice pending s.level)

def initLocal (p : node) [DecidableEq node] (proposer : Int → Int → node) : Local node :=
  { messages := ∅, blockchain := [genesis], headCert := ∅, level := 1, round := 1,
    phase := if p = proposer 1 1 then .P else .P_, lockedValue := none, lockedRound := 0,
    endorsableValue := none, endorsableRound := 0, preendorsementQC := ∅ }

/-- Receiving a NewChain event cannot satisfy both equations for events'
when HandleNewChain takes a chain-update branch. -/
theorem filteredNewChain_ne_erase [DecidableEq node] (choice : Choices node)
    (pending : Finset (Event node)) (l : Int) (chain : List (Block node))
    (cert : ChainProof node) (present : Event.newChain chain cert ∈ pending) :
    filterEvents choice pending l ≠ pending.erase (.newChain chain cert) := by
  intro eq
  have kept : Event.newChain chain cert ∈ filterEvents choice pending l := by
    simp [filterEvents, retainEvent, present]
  rw [eq] at kept
  simp at kept


structure Config (node : Type) where
  correct : Finset node
  faulty : Finset node
  committee : Int → Finset node
  proposer : Int → Int → node
  committeeSize : Nat
  hashValue : Int
  choice : Choices node
  choiceValid : choice.Valid

def Config.processes [DecidableEq node] (c : Config node) : Finset node :=
  c.correct ∪ c.faulty

def Config.threshold (c : Config node) : Nat :=
  2 * c.faulty.card + 1

def canReceive [DecidableEq node] (c : Config node) (s : Local node) : Event node → Bool
  | .newChain chain proof =>
    if Int.ofNat chain.length < s.level then
      validChain c.choice c.hashValue c.committee c.proposer c.threshold chain
        (getCertificate c.choice proof)
    else false
  | _ => true

def receiveLocal [DecidableEq node] (c : Config node) (s : Local node)
    (ev : Event node) (phase : Phase) : Local node :=
  { (match ev with
    | .newChain _ _ => s
    | .newMessage m =>
      if msgLevel m = s.level ∧ msgPred m = some c.hashValue ∧
          (msgRound m = s.round ∨ msgRound m = s.round + 1) then
        if isValidMessage c.choice c.hashValue c.faulty c.committee c.proposer s m then
          { updateEndorsable c.choice c.threshold s m with messages := insert m s.messages }
        else s
      else s
    | .pqc votes => { s with messages := s.messages ∪ votes.image Message.preendorse })
    with phase := phase }

/-- True exactly when receiving the event inserts a new endorsement record. -/
def addsEndorsement [DecidableEq node] (c : Config node) (s : Local node) : Event node → Bool
  | .newMessage (.endorse m) =>
    if m.level = s.level ∧ m.pred = some c.hashValue ∧
      (m.round = s.round ∨ m.round = s.round + 1) ∧
      m.sender ∈ c.committee s.level ∧ Message.endorse m ∉ s.messages
    then true else false
  | _ => false

theorem receiveLocal_endorsementCount [DecidableEq node] (c : Config node) (s : Local node)
    (ev : Event node) (ph : Phase) :
    (endorseMsgs (receiveLocal c s ev ph)).card =
      (endorseMsgs s).card + if addsEndorsement c s ev then 1 else 0 := by
  have inserted (m : Message node) :
      endorseMsgs {s with messages := insert m s.messages} =
        (asEndorsement m).toFinset ∪ endorseMsgs s := by
    ext e
    cases m <;> simp [mem_endorseMsgs, asEndorsement]
  cases ev with
  | newChain => simp [receiveLocal, addsEndorsement, endorseMsgs]
  | pqc votes =>
    have unchanged :
        endorseMsgs {s with phase := ph, messages := s.messages ∪ votes.image Message.preendorse} =
          endorseMsgs s := by
      ext e
      simp [mem_endorseMsgs]
    simpa [receiveLocal, addsEndorsement] using congrArg Finset.card unchanged
  | newMessage m =>
    simp only [receiveLocal]
    split
    · rename_i compatible
      split
      · rename_i valid
        change (endorseMsgs {s with messages := insert m s.messages}).card = _
        rw [inserted]
        cases m <;> simp_all [addsEndorsement, isValidMessage, asEndorsement,
          ← mem_endorseMsgs, Finset.card_insert_eq_ite]
        split <;> simp
      · cases m <;> simp_all [addsEndorsement, isValidMessage, endorseMsgs]
        grind
    · cases m <;> simp_all [addsEndorsement, endorseMsgs, msgLevel, msgPred, msgRound]

def receivePending [DecidableEq node] (c : Config node) (states : node → Local node)
    (p : node) (pending : Finset (Event node)) (ev : Event node) : Finset (Event node) :=
  let removed := pending.erase ev
  match ev with
  | .newMessage m =>
    let s := states p
    if (msgLevel m = s.level ∧ msgPred m ≠ some c.hashValue) ∨ s.level < msgLevel m then
      pullChain c.processes states removed
    else removed
  | _ => removed

theorem updateEndorsable_chain [DecidableEq node] (choice : Choices node) (threshold : Nat)
    (s : Local node) (m : Message node) :
    (updateEndorsable choice threshold s m).blockchain = s.blockchain := by
  cases m <;> simp only [updateEndorsable] <;> (repeat' first | rfl | split)

theorem receiveLocal_chain [DecidableEq node] (c : Config node) (s : Local node)
    (ev : Event node) (phase : Phase) :
    (receiveLocal c s ev phase).blockchain = s.blockchain := by
  cases ev with
  | newChain => rfl
  | pqc => rfl
  | newMessage m =>
    simp only [receiveLocal]
    split
    · split
      · exact updateEndorsable_chain c.choice c.threshold s m
      · rfl
    · rfl

theorem handleEvent_split [DecidableEq node] (c : Config node) (states : node → Local node)
    (p : node) (pending : Finset (Event node)) (ev : Event node) (phase : Phase)
    (present : ev ∈ pending) :
    handleEvent c.choice c.hashValue c.faulty c.committee c.proposer c.threshold c.processes
      states p pending ev phase =
      (if canReceive c (states p) ev then
        some (receiveLocal c (states p) ev phase, receivePending c states p pending ev)
      else none) := by
  cases ev with
  | newChain chain proof =>
    have h := filteredNewChain_ne_erase c.choice pending (states p).level chain proof present
    unfold handleEvent canReceive receiveLocal receivePending
    dsimp only
    simp only [h, ↓reduceIte]
    by_cases hlt : Int.ofNat chain.length < (states p).level
    · have heq : Int.ofNat chain.length ≠ (states p).level := ne_of_lt hlt
      have hgt : ¬ (states p).level < Int.ofNat chain.length := by omega
      by_cases hv : validChain c.choice c.hashValue c.committee c.proposer c.threshold chain
          (getCertificate c.choice proof) = false
      · simp only [hlt, hv, Bool.false_eq_true, ↓reduceIte]
      · have hv' : validChain c.choice c.hashValue c.committee c.proposer c.threshold chain
            (getCertificate c.choice proof) = true := Bool.eq_true_of_not_eq_false hv
        simp only [hlt, heq, hgt, hv', Bool.true_eq_false, false_and, or_false, ↓reduceIte]
    · by_cases heq : Int.ofNat chain.length = (states p).level
      · simp only [heq, lt_irrefl, Bool.false_eq_true, ↓reduceIte, ite_self]
      · have hgt : (states p).level < Int.ofNat chain.length := by omega
        simp only [hlt, hgt, Bool.false_eq_true, true_or, ↓reduceIte, ite_self]
  | pqc => rfl
  | newMessage m =>
    unfold handleEvent canReceive receiveLocal receivePending
    simp only [↓reduceIte]
    split
    · rename_i h
      have hnot : ¬ ((msgLevel m = (states p).level ∧ msgPred m ≠ some c.hashValue) ∨
        (states p).level < msgLevel m) := by
        rcases h with ⟨h₁, h₂, _⟩
        simp [h₁, h₂]
      simp only [hnot, ↓reduceIte]
      split <;> rfl
    · split <;> rfl

def canPreendorse (s : Local node) (m : Proposal node) : Bool :=
  if s.lockedValue = some m.value ∨
    (s.lockedRound < m.endorsableRound ∧ m.endorsableRound < s.round) ∨
    (m.level = 1 ∧ m.round = 1 ∧ s.level = 1 ∧ s.round = 1) then true else false

def proposalEvent (c : Config node) (p : node) (s : Local node) : Event node :=
  let r := if s.endorsableValue.isSome then s.endorsableRound else s.round
  .newMessage (.propose ⟨p, s.level, r, some c.hashValue, s.headCert,
    s.endorsableValue.getD true, s.endorsableRound, s.preendorsementQC⟩)

def preendorseEvent (p : node) (s : Local node) (m : Proposal node) : Event node :=
  if canPreendorse s m then
    .newMessage (.preendorse ⟨p, m.level, m.round, m.pred, m.value⟩)
  else
    .newMessage (.preendorsements ⟨p, m.level, m.round, m.pred, s.preendorsementQC⟩)

def endorsed [DecidableEq node] (c : Config node) (s : Local node)
    (votes : Finset (Preendorsement node)) : Local node :=
  let u := proposedValue c.choice s
  { s with
    phase := .E_
    lockedValue := u
    lockedRound := s.round
    endorsableValue := u
    endorsableRound := s.round
    preendorsementQC := votes }

def extendChain [DecidableEq node] (c : Config node) (s : Local node) : List (Block node) :=
  match decision c.proposer c.hashValue c.threshold s with
  | none => s.blockchain
  | some (b, _) => b :: s.blockchain

theorem prefix_tail_extend [DecidableEq node] (s : List (Block node)) (b : Block node) :
    isPrefix s.tail (b :: s) := by
  cases s with
  | nil => simp [isPrefix]
  | cons a s =>
    simp only [isPrefix, List.tail_cons, List.reverse_cons]
    exact List.prefix_append _ _ |>.trans (List.prefix_append _ _)

def advanceLocal [DecidableEq node] (c : Config node) (p : node) (s : Local node) : Local node :=
  (advanceState c.choice c.hashValue c.proposer c.threshold p s ∅).1

theorem advanceLocal_endorsementCount [DecidableEq node] (c : Config node) (p : node)
    (s : Local node) : (endorseMsgs (advanceLocal c p s)).card ≤ (endorseMsgs s).card := by
  apply Finset.card_le_card
  have subset (l r : Int) :
      endorseMsgs {s with messages := filterMessages s.messages l r} ⊆ endorseMsgs s := by
    intro e
    simp only [mem_endorseMsgs, filterMessages, Finset.mem_filter]
    exact And.left
  unfold advanceLocal advanceState
  split <;> exact subset _ _

theorem advanceLocal_chain [DecidableEq node] (c : Config node) (p : node) (s : Local node) :
    (advanceLocal c p s).blockchain = extendChain c s := by
  unfold advanceLocal advanceState extendChain
  split
  · rfl
  · rename_i result h
    obtain ⟨b, cert⟩ := result
    simp [updateState, prefix_tail_extend]

theorem advanceState_split [DecidableEq node] (c : Config node) (p : node) (s : Local node)
    (pending : Finset (Event node)) :
    advanceState c.choice c.hashValue c.proposer c.threshold p s pending =
      (advanceLocal c p s, if (decision c.proposer c.hashValue c.threshold s).isSome
        then filterEvents c.choice pending s.level else pending) := by
  unfold advanceLocal advanceState
  split <;> simp_all

@[instance_reducible] private def encoding {α β : Type} [Encodable β]
    (pack : α → β) (unpack : β → α) (roundTrip : ∀ x, unpack (pack x) = x) : Encodable α := by
  apply Encodable.ofLeftInjection pack (some ∘ unpack)
  intro x
  exact congrArg some (roundTrip x)

private def encodePreendorsement (v : Preendorsement α) :=
  (v.sender, v.level, v.round, v.pred, v.value)

private def decodePreendorsement : α × Int × Int × Option Int × Bool → Preendorsement α
  | (p, l, r, h, u) => ⟨p, l, r, h, u⟩

instance [Encodable α] : Encodable (Preendorsement α) :=
  encoding encodePreendorsement decodePreendorsement (by intro x; rfl)

private def encodeEndorsement (v : Endorsement α) :=
  (v.sender, v.level, v.round, v.pred, v.pqc)

private def decodeEndorsement :
    α × Int × Int × Option Int × Finset (Preendorsement α) → Endorsement α
  | (p, l, r, h, q) => ⟨p, l, r, h, q⟩

instance [Encodable α] : Encodable (Endorsement α) :=
  encoding encodeEndorsement decodeEndorsement (by intro x; rfl)

private def encodeProposal (v : Proposal α) :=
  (v.sender, v.level, v.round, v.pred, v.eqc, v.value, v.endorsableRound, v.pqc)

private def decodeProposal :
    α × Int × Int × Option Int × Finset (Endorsement α) × Bool × Int ×
      Finset (Preendorsement α) → Proposal α
  | (p, l, r, h, eqc, u, er, pqc) => ⟨p, l, r, h, eqc, u, er, pqc⟩

instance [Encodable α] : Encodable (Proposal α) :=
  encoding encodeProposal decodeProposal (by intro x; rfl)

private def encodeMessage : Message α →
    Proposal α ⊕ Preendorsement α ⊕ Endorsement α ⊕ Endorsement α
  | .propose p => .inl p
  | .preendorse p => .inr (.inl p)
  | .preendorsements p => .inr (.inr (.inl p))
  | .endorse p => .inr (.inr (.inr p))

private def decodeMessage :
    Proposal α ⊕ Preendorsement α ⊕ Endorsement α ⊕ Endorsement α → Message α
  | .inl p => .propose p
  | .inr (.inl p) => .preendorse p
  | .inr (.inr (.inl p)) => .preendorsements p
  | .inr (.inr (.inr p)) => .endorse p

instance [Encodable α] : Encodable (Message α) :=
  encoding encodeMessage decodeMessage (by intro x; cases x <;> rfl)

private def encodeBlock (v : Block α) :=
  (v.level, v.round, v.pred, v.proposer, v.eqc, v.contents)

private def decodeBlock :
    Int × Int × Option Int × Option α × Finset (Endorsement α) × Option Bool → Block α
  | (l, r, h, p, q, u) => ⟨l, r, h, p, q, u⟩

instance [Encodable α] : Encodable (Block α) :=
  encoding encodeBlock decodeBlock (by intro x; rfl)

private def encodeChainProof : ChainProof α → Finset (Endorsement α) ⊕ Finset (Proposal α)
  | .endorsements cert => .inl cert
  | .proposals props => .inr props

instance [Encodable α] : Encodable (ChainProof α) :=
  encoding encodeChainProof (Sum.elim ChainProof.endorsements ChainProof.proposals)
    (by intro x; cases x <;> rfl)

private def encodeEvent : Event α →
    (List (Block α) × ChainProof α) ⊕ Message α ⊕ Finset (Preendorsement α)
  | .newChain chain cert => .inl (chain, cert)
  | .newMessage msg => .inr (.inl msg)
  | .pqc votes => .inr (.inr votes)

private def decodeEvent :
    (List (Block α) × ChainProof α) ⊕ Message α ⊕ Finset (Preendorsement α) → Event α
  | .inl (chain, cert) => .newChain chain cert
  | .inr (.inl msg) => .newMessage msg
  | .inr (.inr votes) => .pqc votes

instance [Encodable α] : Encodable (Event α) :=
  encoding encodeEvent decodeEvent (by intro x; cases x <;> rfl)

/-- Computing the sorted list visits only the stored finite set, even if its
element type includes unbounded rounds or chains. -/
def orderedMembers {α : Type} [Encodable α] (s : Finset α) : List α :=
  s.sort (Order.Preimage (Encodable.encode' α) (· ≤ ·))

@[simp] theorem memOrderedMembers {α : Type} [Encodable α] (s : Finset α) (x : α) :
    x ∈ orderedMembers s ↔ x ∈ s :=
  Finset.mem_sort _


end TenderbakeData

/-- The protocol's operations on packed records and collections. The actions
use the same operations for proof and execution. The only operations over a
process map write pending events, which Agreement does not read. -/
class TenderbakeOps (node config baker chain event pending proposal proposals votes : Type) where
  isCorrect : config → node → Bool
  isFaulty : config → node → Bool
  inCommittee : config → Int → node → Bool
  proposerAt : config → Int → Int → node
  committeeSize : config → Int
  committeeCount : config → Int → Int
  committeeFaults : config → Int → Int
  faultyCount : config → Int
  choicesValid : config → Prop
  atLevel : baker → Int
  atRound : baker → Int
  phaseOf : baker → TenderbakeData.Phase
  setPhase : baker → TenderbakeData.Phase → baker
  chainOf : baker → chain
  tail : chain → chain
  chainLength : chain → Int
  prefixOf : chain → chain → Prop
  initBaker : config → node → baker
  newEventSet : pending
  enqueue : event → pending → pending
  hasEvent : pending → event → Bool
  availableProposals : baker → proposals
  hasProposal : proposals → proposal → Bool
  proposeEvent : config → node → baker → event
  preendorseEvent : node → baker → proposal → event
  preendorseVotes : config → baker → votes
  hasVotes : votes → Bool
  enoughVotes : config → votes → Bool
  endorseBaker : config → baker → votes → baker
  endorseEvent : config → node → baker → votes → event
  qcEvent : votes → event
  canHandle : config → baker → event → Bool
  handleBaker : config → baker → event → TenderbakeData.Phase → baker
  handlePending : config → (node → baker) → node → pending → event → pending
  pullPending : config → (node → baker) → pending → pending
  advanceBaker : config → node → baker → baker
  advancePending : config → baker → pending → pending
  endorsementCount : baker → Int
  addsEndorsement : config → baker → event → Bool
  chainAfterAdvance : config → baker → chain
  eventCandidates : ∀ s, MultiExtractor.Candidates (hasEvent s ·)
  proposalCandidates : ∀ s, MultiExtractor.Candidates (hasProposal s ·)
  prefixDecidable : ∀ a b, Decidable (prefixOf a b)

section
variable {node config baker chain event pending proposal proposals votes : Type}
  [TenderbakeOps node config baker chain event pending proposal proposals votes]

open TenderbakeOps in
instance (priority := high + 300) (s : pending) :
    MultiExtractor.Candidates
      (hasEvent (node := node) (config := config) (baker := baker) (chain := chain)
        (event := event) (proposal := proposal) (proposals := proposals) (votes := votes) s ·) :=
  eventCandidates s

open TenderbakeOps in
instance (priority := high + 300) (s : proposals) :
    MultiExtractor.Candidates
      (hasProposal (node := node) (config := config) (baker := baker) (chain := chain)
        (event := event) (pending := pending) (proposal := proposal) (votes := votes) s ·) :=
  proposalCandidates s

open TenderbakeOps in
instance (a b : chain) :
    Decidable (prefixOf (node := node) (config := config) (baker := baker) (event := event)
      (pending := pending) (proposal := proposal) (proposals := proposals) (votes := votes) a b) :=
  prefixDecidable a b
end

open TenderbakeData in
instance tenderbakeConcreteOps [DecidableEq node] [Encodable node] :
    TenderbakeOps node (Config node) (Local node) (List (Block node)) (Event node)
      (Finset (Event node)) (Proposal node) (Finset (Proposal node)) (Finset (Preendorsement node)) where
  isCorrect c p := if p ∈ c.correct then true else false
  isFaulty c p := if p ∈ c.faulty then true else false
  inCommittee c l p := if p ∈ c.committee l then true else false
  proposerAt c := c.proposer
  committeeSize c := c.committeeSize
  committeeCount c l := (c.committee l).card
  committeeFaults c l := ((c.committee l) ∩ c.faulty).card
  faultyCount c := c.faulty.card
  choicesValid c := c.choice.Valid
  atLevel := Local.level
  atRound := Local.round
  phaseOf := Local.phase
  setPhase s ph := { s with phase := ph }
  chainOf := Local.blockchain
  tail := List.tail
  chainLength c := c.length
  prefixOf := isPrefix
  initBaker c p := initLocal p c.proposer
  newEventSet := ∅
  enqueue := insert
  hasEvent s ev := if ev ∈ s then true else false
  availableProposals := proposalMsgs
  hasProposal s m := if m ∈ s then true else false
  proposeEvent := proposalEvent
  preendorseEvent := TenderbakeData.preendorseEvent
  preendorseVotes c := preendorseMsgsForPQC c.choice
  hasVotes s := if s.Nonempty then true else false
  enoughVotes c s := if c.threshold ≤ s.card then true else false
  endorseBaker := endorsed
  endorseEvent c p s votes := .newMessage (.endorse ⟨p, s.level, s.round, some c.hashValue, votes⟩)
  qcEvent := Event.pqc
  canHandle := canReceive
  handleBaker := receiveLocal
  handlePending := receivePending
  pullPending c states pending := pullChain c.processes states pending
  advanceBaker := advanceLocal
  advancePending c s pending :=
    if (decision c.proposer c.hashValue c.threshold s).isSome
    then filterEvents c.choice pending s.level else pending
  endorsementCount s := (endorseMsgs s).card
  addsEndorsement := TenderbakeData.addsEndorsement
  chainAfterAdvance := extendChain
  eventCandidates s := { find _ := orderedMembers s, find_iff := by intro ev; simp }
  proposalCandidates s := { find _ := orderedMembers s, find_iff := by intro m; simp }
  prefixDecidable _ _ := inferInstance

veil module Tenderbake

open TenderbakeData
open TenderbakeOps

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

type node
param config : Type
type baker
type chain
type event
type pending
type proposal
type proposals
type votes
instantiate nodeEncoding : Encodable.{0} node
instantiate ops : TenderbakeOps node config baker chain event pending proposal proposals votes

immutable individual cfg : config
function localState : node → baker
function events : node → pending

#gen_state

-- Lean VCs use the exact record operations for any node type and configuration.
-- SMT sees the abstract sorts and the first-order laws below.
prove_on_instantiation {
  config := Config node, baker := Local node, chain := List (Block node),
  event := Event node, pending := Finset (Event node), proposal := Proposal node,
  proposals := Finset (Proposal node), votes := Finset (Preendorsement node)
}

assumption [procDomain] ∀ p : node, ops.isCorrect cfg p ∨ ops.isFaulty cfg p
assumption [proposerInCommittee] ∀ l r : Int,
  1 ≤ l → l ≤ 10 → 1 ≤ r → r ≤ 10 → ops.inCommittee cfg l (ops.proposerAt cfg l r)
assumption [committees] ∀ l : Int, 1 ≤ l → l ≤ 10 →
  ops.committeeCount cfg l = ops.committeeSize cfg ∧ 3 * ops.committeeFaults cfg l + 1 ≤ ops.committeeCount cfg l
assumption [validChoices] ops.choicesValid cfg

assumption [prefixRefl] ∀ h : chain, ops.prefixOf h h
assumption [initialChain] ∀ (c : config) (p q : node),
  ops.chainOf (ops.initBaker c p) = ops.chainOf (ops.initBaker c q) ∧
    ops.chainLength (ops.chainOf (ops.initBaker c p)) = 1
assumption [initialBaker] ∀ (c : config) (p : node),
  ops.atLevel (ops.initBaker c p) = 1 ∧ ops.atRound (ops.initBaker c p) = 1 ∧
  (p = ops.proposerAt c 1 1 → ops.phaseOf (ops.initBaker c p) = .P) ∧
  (p ≠ ops.proposerAt c 1 1 → ops.phaseOf (ops.initBaker c p) = .P_) ∧
  ops.endorsementCount (ops.initBaker c p) = 0
assumption [faultyCountNonneg] ∀ c : config, 0 ≤ ops.faultyCount c
assumption [phasePreservesEndorsements] ∀ (s : baker) (ph : Phase),
  ops.endorsementCount (ops.setPhase s ph) = ops.endorsementCount s
assumption [endorsePreservesEndorsements] ∀ (c : config) (s : baker) (q : votes),
  ops.endorsementCount (ops.endorseBaker c s q) = ops.endorsementCount s
assumption [handleEndorsements] ∀ (c : config) (s : baker) (e : event) (ph : Phase),
  ops.endorsementCount (ops.handleBaker c s e ph) =
    ops.endorsementCount s + (if ops.addsEndorsement c s e then 1 else 0)
assumption [advanceFiltersEndorsements] ∀ (c : config) (p : node) (s : baker),
  ops.endorsementCount (ops.advanceBaker c p s) ≤ ops.endorsementCount s
assumption [phasePreservesChain] ∀ (s : baker) (ph : Phase), ops.chainOf (ops.setPhase s ph) = ops.chainOf s
assumption [endorsePreservesChain] ∀ (c : config) (s : baker) (q : votes),
  ops.chainOf (ops.endorseBaker c s q) = ops.chainOf s
assumption [handlePreservesChain] ∀ (c : config) (s : baker) (e : event) (ph : Phase),
  ops.chainOf (ops.handleBaker c s e ph) = ops.chainOf s
assumption [advanceChain] ∀ (c : config) (p : node) (s : baker),
  ops.chainOf (ops.advanceBaker c p s) = ops.chainAfterAdvance c s
assumption [advanceWithoutDecision] ∀ (c : config) (s : baker),
  ops.endorsementCount s < 2 * ops.faultyCount c + 1 →
    ops.chainAfterAdvance c s = ops.chainOf s
assumption [advanceWithDecision] ∀ (c : config) (s : baker),
  2 * ops.faultyCount c + 1 ≤ ops.endorsementCount s →
    ops.tail (ops.chainAfterAdvance c s) = ops.chainOf s ∧
    ops.chainLength (ops.chainAfterAdvance c s) = ops.chainLength (ops.chainOf s) + 1
assumption [advancePhase] ∀ (c : config) (p : node) (s : baker),
  let next := ops.advanceBaker c p s
  let proposer := ops.proposerAt c (ops.atLevel next) (ops.atRound next)
  (p = proposer → ops.phaseOf next = .P) ∧ (p ≠ proposer → ops.phaseOf next = .P_)

after_init {
  localState P := ops.initBaker cfg P
  events P := ops.newEventSet
}

procedure broadcastEvent (ev : event) {
  events P := ops.enqueue ev (events P)
}

procedure HandleEvent (p : node) (ev : event) (nextPhase : Phase) {
  let s := localState p
  assume ops.canHandle cfg s ev
  events p := ops.handlePending cfg localState p (events p) ev
  localState p := ops.handleBaker cfg s ev nextPhase
}

procedure advance (p : node) {
  let s := localState p
  events p := ops.advancePending cfg s (events p)
  localState p := ops.advanceBaker cfg p s
}

action Propose (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (p = ops.proposerAt cfg (ops.atLevel s) (ops.atRound s) ∧ ops.phaseOf s = .P)
  localState p := ops.setPhase s .P_
  broadcastEvent (ops.proposeEvent cfg p s)
}

action Propose_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ (ops.phaseOf s = .P ∨ ops.phaseOf s = .P_))
  let ev : event :| ops.hasEvent (events p) ev
  let next : Phase :| next = .P_ ∨ next = .PE
  HandleEvent p ev next
}

action Preendorse (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .PE)
  let m : proposal :| ops.hasProposal (ops.availableProposals s) m
  localState p := ops.setPhase s .PE_
  broadcastEvent (ops.preendorseEvent p s m)
}

action Preendorse_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ (ops.phaseOf s = .PE ∨ ops.phaseOf s = .PE_))
  let ev : event :| ops.hasEvent (events p) ev
  let next : Phase :| next = .PE_ ∨ next = .E
  HandleEvent p ev next
}

action Endorse (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .E)
  let pre := ops.preendorseVotes cfg s
  require ops.hasVotes pre
  if ops.enoughVotes cfg pre then
    localState p := ops.endorseBaker cfg s pre
    broadcastEvent (ops.endorseEvent cfg p s pre)
    broadcastEvent (ops.qcEvent pre)
  else
    localState p := ops.setPhase s .E_
}

action Endorse_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ (ops.phaseOf s = .E ∨ ops.phaseOf s = .E_))
  let ev : event :| ops.hasEvent (events p) ev
  let next : Phase :| next = .E ∨ next = .E_
  HandleEvent p ev next
}

action Endorse_advance (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (ops.inCommittee cfg (ops.atLevel s) p ∧ (ops.phaseOf s = .E ∨ ops.phaseOf s = .E_))
  advance p
}

action ObserveP_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .P_)
  let ev : event :| ops.hasEvent (events p) ev
  HandleEvent p ev (ops.phaseOf s)
}

action ObserveP_PE_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .P_)
  let ev : event :| ops.hasEvent (events p) ev
  HandleEvent p ev .PE_
}

action ObserveP_PE (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .P_)
  localState p := ops.setPhase s .PE_
}

action ObservePE_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .PE_)
  let ev : event :| ops.hasEvent (events p) ev
  HandleEvent p ev (ops.phaseOf s)
}

action ObservePE_E_handle (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .PE_)
  let ev : event :| ops.hasEvent (events p) ev
  HandleEvent p ev .E_
}

action ObservePE_E (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .PE_)
  localState p := ops.setPhase s .E_
}

action ObserveE (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .E_)
  let ev : event :| ops.hasEvent (events p) ev
  HandleEvent p ev .E_
}

action ObserveE_advance (p : node) {
  let s := localState p
  require ops.isFaulty cfg p ∨ (¬ ops.inCommittee cfg (ops.atLevel s) p ∧ ops.phaseOf s = .E_)
  advance p
}

action OnTimeoutPullChain (p : node) {
  events p := ops.pullPending cfg localState (events p)
}

safety [Agreement]
  ∀ p q : node, ops.isCorrect cfg p → ops.isCorrect cfg q →
    ops.prefixOf (ops.tail (ops.chainOf (localState p))) (ops.tail (ops.chainOf (localState q))) ∨
    ops.prefixOf (ops.tail (ops.chainOf (localState q))) (ops.tail (ops.chainOf (localState p)))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Tenderbake
