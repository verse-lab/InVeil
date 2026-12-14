import Veil

/-! The relational model of the pinned `PConProofDefs.tla` and of the
    `PConProof.tla` instantiated by `BPConProofDefs`. Ballots remain
    unbounded. Separate message constructors preserve TLA+ record shapes. -/
namespace ByzantinePCon

inductive Message (acceptor value : Type) where
  | oneA (ballot : Nat)
  | oneB (sender : acceptor) (ballot : Nat) (maxVBal : Int) (maxVVal : Option value)
  | oneC (ballot : Nat) (value : value)
  | twoA (ballot : Nat) (value : value)
  | twoB (sender : acceptor) (ballot : Nat) (value : value)

structure State (acceptor value : Type) where
  maxBal : acceptor → Int
  maxVBal : acceptor → Int
  maxVVal : acceptor → Option value
  msgs : Message acceptor value → Prop

structure Theory (acceptor : Type) where
  isAcceptor : acceptor → Prop
  isQuorum : (acceptor → Prop) → Prop

variable {acceptor value : Type}

/-- Message union, keeping retransmission idempotent. -/
def addMessage (s s' : State acceptor value) (m : Message acceptor value) : Prop :=
  ∀ x, s'.msgs x ↔ s.msgs x ∨ x = m

def showsSafeAt (s : State acceptor value) (q : acceptor → Prop) (b : Nat) (v : value) : Prop :=
  (∀ a, q a → ∃ mb mv, s.msgs (.oneB a b mb mv)) ∧
  ((∀ a mb mv, q a → s.msgs (.oneB a b mb mv) → mb = -1) ∨
    (∃ k : Nat, s.msgs (.oneC k v) ∧
      ∀ a mb mv, q a → s.msgs (.oneB a b mb mv) →
        (mb ≤ (k : Int) ∧ (mb = (k : Int) → mv = some v))))

def unchangedBallots (s s' : State acceptor value) : Prop :=
  s'.maxBal = s.maxBal ∧ s'.maxVBal = s.maxVBal ∧ s'.maxVVal = s.maxVVal

def updateAt {α : Type} (self : acceptor) (before after : acceptor → α) (v : α) : Prop :=
  after self = v ∧ ∀ other, other ≠ self → after other = before other

def phase1a (s s' : State acceptor value) (b : Nat) : Prop :=
  addMessage s s' (.oneA b) ∧ unchangedBallots s s'

def phase1b (s s' : State acceptor value) (a : acceptor) (b : Nat) : Prop :=
  (b : Int) > s.maxBal a ∧ s.msgs (.oneA b) ∧
  updateAt a s.maxBal s'.maxBal (b : Int) ∧
  addMessage s s' (.oneB a b (s.maxVBal a) (s.maxVVal a)) ∧
  s'.maxVBal = s.maxVBal ∧ s'.maxVVal = s.maxVVal

def phase1c (th : Theory acceptor) (s s' : State acceptor value) (b : Nat)
    (selected : value → Prop) : Prop :=
  (∀ v, selected v → ∃ q, th.isQuorum q ∧ showsSafeAt s q b v) ∧
  (∀ x, s'.msgs x ↔ s.msgs x ∨ ∃ v, selected v ∧ x = .oneC b v) ∧
  unchangedBallots s s'

def phase2a (s s' : State acceptor value) (b : Nat) (v : value) : Prop :=
  (∀ w, ¬ s.msgs (.twoA b w)) ∧ s.msgs (.oneC b v) ∧
  addMessage s s' (.twoA b v) ∧ unchangedBallots s s'

def phase2b (s s' : State acceptor value) (a : acceptor) (b : Nat) : Prop :=
  (b : Int) ≥ s.maxBal a ∧ ∃ v, s.msgs (.twoA b v) ∧
    updateAt a s.maxBal s'.maxBal (b : Int) ∧
    updateAt a s.maxVBal s'.maxVBal (b : Int) ∧
    updateAt a s.maxVVal s'.maxVVal (some v) ∧
    addMessage s s' (.twoB a b v)

def next (th : Theory acceptor) (s s' : State acceptor value) : Prop :=
  (∃ a, th.isAcceptor a ∧ ∃ b, phase1b s s' a b ∨ phase2b s s' a b) ∨
  (∃ b, phase1a s s' b ∨ (∃ selected, phase1c th s s' b selected) ∨
      (∃ v, phase2a s s' b v))

/-- The named phase alternatives of `TLANext`. -/
def namedNext (th : Theory acceptor) (s s' : State acceptor value) : Prop :=
  (∃ a b, th.isAcceptor a ∧ phase1b s s' a b) ∨
  (∃ a b, th.isAcceptor a ∧ phase2b s s' a b) ∨
  (∃ b, phase1a s s' b) ∨
  (∃ b selected, phase1c th s s' b selected) ∨
  (∃ b v, phase2a s s' b v)

/-- `PConProof_NextDef.tla`. -/
def NextDef (th : Theory acceptor) (s s' : State acceptor value) : Prop :=
  next th s s' ↔ namedNext th s s'

def system (acceptor value : Type) :
    Veil.RelationalTransitionSystem (Theory acceptor) (State acceptor value) Unit where
  assumptions th :=
    (∀ q, th.isQuorum q → ∀ a, q a → th.isAcceptor a) ∧
    (∀ q r, th.isQuorum q → th.isQuorum r → ∃ a, q a ∧ r a)
  init _ s :=
    (∀ a, s.maxBal a = -1 ∧ s.maxVBal a = -1 ∧ s.maxVVal a = none) ∧
    ∀ m, ¬ s.msgs m
  tr th s _ s' := next th s s'

def chosen (th : Theory acceptor) (s : State acceptor value) (v : value) : Prop :=
  ∃ q b, th.isQuorum q ∧ ∀ a, q a → s.msgs (.twoB a b v)

end ByzantinePCon
