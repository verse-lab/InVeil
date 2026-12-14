import VeilRefinement.Frontend

/-!
# Two descriptions of a Byzantine Paxos step

The two next-state predicates describe the same transitions on arbitrary
state pairs. The proof splits the leader action into its three phases.
-/

/-! PConProof_NextDef compares the two source action formulas on arbitrary
pre- and post-states. The operators on the TLA+ value carrier preserve that
scope, including field reads on values outside a record's domain. -/
namespace PConNextDefinition

structure Theory (raw : Type) where
  acceptor : raw → Prop
  value : raw → Prop
  quorum : raw → Prop
  integer : Int → raw
  tag : String → raw
  read : raw → String → raw
  field : raw → raw → raw
  update : raw → raw → raw → raw
  member : raw → raw → Prop
  singleton : raw → raw
  union : raw → raw → raw
  record : List (String × raw) → raw
  setOf : (raw → Prop) → raw
  le : raw → raw → Prop
  lt : raw → raw → Prop

structure State (raw : Type) where
  maxBal : raw
  maxVBal : raw
  maxVVal : raw
  msgs : raw

variable {raw : Type}

def Theory.assumptions (th : Theory raw) : Prop :=
  (∀ q a, th.quorum q → th.member a q → th.acceptor a) ∧
  (∀ q r, th.quorum q → th.quorum r → ∃ a, th.member a q ∧ th.member a r) ∧
  ¬ th.acceptor (th.integer (-1)) ∧ ∀ n : Nat, ¬ th.acceptor (th.integer n)

def sentMsg (th : Theory raw) (s : State raw) (kind : String) (ballot m : raw) : Prop :=
  th.member m s.msgs ∧ th.read m "type" = th.tag kind ∧ th.read m "bal" = ballot

def showsSafeAt (th : Theory raw) (s : State raw) (q b v : raw) : Prop :=
  let reply := fun m => sentMsg th s "1b" b m ∧ th.member (th.read m "acc") q
  (∀ a, th.member a q → ∃ m, reply m ∧ th.read m "acc" = a) ∧
  ((∀ m, reply m → th.read m "mbal" = th.integer (-1)) ∨
   ∃ m, th.member m s.msgs ∧
     m = th.record [("type", th.tag "1c"), ("bal", th.read m "bal"), ("val", v)] ∧
     ∀ r, reply r →
       th.le (th.read r "mbal") (th.read m "bal") ∧
       (th.read m "bal" = th.read r "mbal" → th.read r "mval" = v))

def ballotsUnchanged (s t : State raw) : Prop :=
  t.maxBal = s.maxBal ∧ t.maxVBal = s.maxVBal ∧ t.maxVVal = s.maxVVal

-- PlusCal's expanded acceptor and leader actions.
def acceptor (th : Theory raw) (s t : State raw) (a : raw) : Prop :=
  ∃ n : Nat, let b := th.integer n
  (th.lt (th.field s.maxBal a) b ∧
    (∃ m, sentMsg th s "1a" b m) ∧
    t.maxBal = th.update s.maxBal a b ∧
    t.msgs = th.union s.msgs (th.singleton (th.record
      [("type", th.tag "1b"), ("acc", a), ("bal", b),
       ("mbal", th.field s.maxVBal a), ("mval", th.field s.maxVVal a)])) ∧
    t.maxVBal = s.maxVBal ∧ t.maxVVal = s.maxVVal) ∨
  (th.le (th.field s.maxBal a) b ∧ ∃ m, sentMsg th s "2a" b m ∧
    t.maxBal = th.update s.maxBal a b ∧
    t.maxVBal = th.update s.maxVBal a b ∧
    t.maxVVal = th.update s.maxVVal a (th.read m "val") ∧
    t.msgs = th.union s.msgs (th.singleton (th.record
      [("type", th.tag "2b"), ("acc", a), ("bal", b), ("val", th.read m "val")])))

def leader (th : Theory raw) (s t : State raw) (b : raw) : Prop :=
  ((t.msgs = th.union s.msgs (th.singleton (th.record [("type", th.tag "1a"), ("bal", b)]))) ∨
   (∃ sel, (∀ v, th.member v sel → th.value v) ∧
     (∀ v, th.member v sel → ∃ q, th.quorum q ∧ showsSafeAt th s q b v) ∧
     t.msgs = th.union s.msgs (th.setOf fun m =>
       ∃ v, th.member v sel ∧ m = th.record [("type", th.tag "1c"), ("bal", b), ("val", v)])) ∨
   (∃ v, th.value v ∧ (∀ m, ¬ sentMsg th s "2a" b m) ∧
     th.member (th.record [("type", th.tag "1c"), ("bal", b), ("val", v)]) s.msgs ∧
     t.msgs = th.union s.msgs (th.singleton (th.record
       [("type", th.tag "2a"), ("bal", b), ("val", v)])))) ∧
  ballotsUnchanged s t

def next (th : Theory raw) (s t : State raw) : Prop :=
  (∃ a, th.acceptor a ∧ acceptor th s t a) ∨
  ∃ n : Nat, leader th s t (th.integer n)

-- The separately defined TLA actions used by TLANext.
def phase1a (th : Theory raw) (s t : State raw) (b : raw) : Prop :=
  t.msgs = th.union s.msgs (th.singleton (th.record [("type", th.tag "1a"), ("bal", b)])) ∧
  ballotsUnchanged s t

def phase1b (th : Theory raw) (s t : State raw) (a b : raw) : Prop :=
  th.lt (th.field s.maxBal a) b ∧
  (∃ m, sentMsg th s "1a" b m) ∧
  t.maxBal = th.update s.maxBal a b ∧
  t.msgs = th.union s.msgs (th.singleton (th.record
    [("type", th.tag "1b"), ("acc", a), ("bal", b),
     ("mbal", th.field s.maxVBal a), ("mval", th.field s.maxVVal a)])) ∧
  t.maxVBal = s.maxVBal ∧ t.maxVVal = s.maxVVal

def phase1c (th : Theory raw) (s t : State raw) (b sel : raw) : Prop :=
  (∀ v, th.member v sel → ∃ q, th.quorum q ∧ showsSafeAt th s q b v) ∧
  t.msgs = th.union s.msgs (th.setOf fun m =>
    ∃ v, th.member v sel ∧ m = th.record [("type", th.tag "1c"), ("bal", b), ("val", v)]) ∧
  ballotsUnchanged s t

def phase2a (th : Theory raw) (s t : State raw) (b v : raw) : Prop :=
  (∀ m, ¬ sentMsg th s "2a" b m) ∧
  th.member (th.record [("type", th.tag "1c"), ("bal", b), ("val", v)]) s.msgs ∧
  t.msgs = th.union s.msgs (th.singleton (th.record
    [("type", th.tag "2a"), ("bal", b), ("val", v)])) ∧
  ballotsUnchanged s t

def phase2b (th : Theory raw) (s t : State raw) (a b : raw) : Prop :=
  th.le (th.field s.maxBal a) b ∧ ∃ m, sentMsg th s "2a" b m ∧
  t.maxBal = th.update s.maxBal a b ∧
  t.maxVBal = th.update s.maxVBal a b ∧
  t.maxVVal = th.update s.maxVVal a (th.read m "val") ∧
  t.msgs = th.union s.msgs (th.singleton (th.record
    [("type", th.tag "2b"), ("acc", a), ("bal", b), ("val", th.read m "val")]))

def namedNext (th : Theory raw) (s t : State raw) : Prop :=
  (∃ a, th.acceptor a ∧
    ∃ n : Nat, phase1b th s t a (th.integer n) ∨ phase2b th s t a (th.integer n)) ∨
  ∃ n : Nat, let b := th.integer n
    phase1a th s t b ∨
    (∃ sel, (∀ v, th.member v sel → th.value v) ∧ phase1c th s t b sel) ∨
    (∃ v, th.value v ∧ phase2a th s t b v)

end PConNextDefinition

veil module ByzantinePConNextForm

type raw

individual anchor : Bool

#gen_state

after_init {
  anchor := false
}

action stutter {
  pure ()
}

#gen_spec

-- The source theorem supplies arbitrary states, with no Init or Next premise.
theorem_goal [NextDef]
  ∀ th : PConNextDefinition.Theory raw, th.assumptions →
    ∀ s t, PConNextDefinition.next th s t ↔ PConNextDefinition.namedNext th s t

/-! ## Equivalence of the next-state predicates -/

set_option veil.smt.trust false in
prove_theorem_goal_by [NextDef]
  unfold NextDef.ProofObligation
  intro raw _ _ th0 _
  unfold NextDef.Predicate
  generalize readFrom th0 = x
  cases x
  intro th _ s t
  simp only [PConNextDefinition.next, PConNextDefinition.namedNext, PConNextDefinition.acceptor,
    PConNextDefinition.leader, PConNextDefinition.phase1a, PConNextDefinition.phase1b,
    PConNextDefinition.phase1c, PConNextDefinition.phase2a, PConNextDefinition.phase2b]
  constructor
  · rintro (⟨a, ha, n, h⟩ | ⟨n, hl, hu⟩)
    · exact Or.inl ⟨a, ha, n, h⟩
    · refine Or.inr ⟨n, ?_⟩
      rcases hl with h | ⟨sel, h1, h2, h3⟩ | ⟨v, h1, h2, h3, h4⟩
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (Or.inl ⟨sel, h1, h2, h3, hu⟩)
      · exact Or.inr (Or.inr ⟨v, h1, h2, h3, h4, hu⟩)
  · rintro (⟨a, ha, n, h⟩ | ⟨n, ⟨h, hu⟩ | ⟨sel, h1, h2, h3, hu⟩ | ⟨v, h1, h2, h3, h4, hu⟩⟩)
    · exact Or.inl ⟨a, ha, n, h⟩
    · exact Or.inr ⟨n, Or.inl h, hu⟩
    · exact Or.inr ⟨n, Or.inr (Or.inl ⟨sel, h1, h2, h3⟩), hu⟩
    · exact Or.inr ⟨n, Or.inr (Or.inr ⟨v, h1, h2, h3, h4⟩), hu⟩

end ByzantinePConNextForm
