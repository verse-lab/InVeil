import VeilRefinement.Frontend

/-! PConProof.tla as instantiated by BPConProof.
Messages are split by tag, and the real-acceptor predicate represents the
source Acceptor subset of the shared concrete carrier. -/
veil module PConAbstract

type value
type acceptor
type ballot
type quorum

immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation member : acceptor → quorum → Bool
immutable function ballotNumber : ballot → Nat
immutable function previousNumber : Option ballot → Int

function maxBal : acceptor → Int
function maxVBal : acceptor → Option ballot
function maxVVal : acceptor → Option value
relation sent1a : ballot → Bool
relation sent1b : acceptor → ballot → Option ballot → Option value → Bool
relation sent1c : ballot → value → Bool
relation sent2a : ballot → value → Bool
relation sent2b : acceptor → ballot → value → Bool

#gen_state

-- QA for the quorum family obtained by intersecting ByzQuorum with Acceptor.
assumption [QA_subset] ∀ a q, member a q → isAcceptor a
assumption [QA_intersect] ∀ q r, ∃ a, member a q ∧ member a r
assumption [previousNone] previousNumber none = -1
assumption [previousSome] ∀ b : ballot, previousNumber (some b) = (ballotNumber b : Int)

ghost relation showsSafeAt (q : quorum) (b : ballot) (v : value) :=
  (∀ a, member a q → ∃ mb mv, sent1b a b mb mv) ∧
  ((∀ a mb mv, member a q → sent1b a b mb mv → previousNumber mb = -1) ∨
    (∃ k : ballot, sent1c k v ∧
      ∀ a mb mv, member a q → sent1b a b mb mv →
        previousNumber mb ≤ (ballotNumber k : Int) ∧
        (previousNumber mb = (ballotNumber k : Int) → mv = some v)))

after_init {
  maxBal A := (-1 : Int)
  maxVBal A := none
  maxVVal A := none
  sent1a B := false
  sent1b A B MB MV := false
  sent1c B V := false
  sent2a B V := false
  sent2b A B V := false
}

action Phase1b (self : acceptor) (b : ballot) {
  require isAcceptor self
  require (ballotNumber b : Int) > maxBal self ∧ sent1a b
  maxBal self := (ballotNumber b : Int)
  sent1b self b (maxVBal self) (maxVVal self) := true
}

action Phase2b (self : acceptor) (b : ballot) {
  require isAcceptor self
  require (ballotNumber b : Int) ≥ maxBal self
  let v : value :| sent2a b v
  maxBal self := (ballotNumber b : Int)
  maxVBal self := some b
  maxVVal self := some v
  sent2b self b v := true
}

action Leader1a (b : ballot) {
  sent1a b := true
}

action Leader1c (b : ballot) {
  let selected : value → Bool :| ∀ v, selected v → isValue v ∧ ∃ q, showsSafeAt q b v
  sent1c b V := sent1c b V || selected V
}

action Leader2a (b : ballot) (v : value) {
  require isValue v
  require ∀ w, ¬ sent2a b w
  require sent1c b v
  sent2a b v := true
}

#gen_spec
#register_module

end PConAbstract
