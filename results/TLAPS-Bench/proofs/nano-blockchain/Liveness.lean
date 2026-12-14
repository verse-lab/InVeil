import VeilChain
import ShrinkVCPremises
import VeilRefinement.Frontend
import Mathlib.Basic.Real.Basic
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

namespace NanoData

/-- Values stay in one carrier so an unspecified TLA+ lookup or CHOOSE can
    return a number, a hash, a record, or a function without a sort cast. -/
structure Operators (value : Type) where
  isFunction : value → Bool
  domain : value → value → Bool
  apply : value → value → value
  record : List (String × value) → value
  hashFunction : (value → value) → value
  choose : (value → Prop) → value
  string : String → value
  character : Char → value
  number : ℝ → value
  pair : value → value → value
  addition : value
  truth : value
  falsity : value
  toBoolean : value → Bool
  deriving Inhabited

variable {value : Type}

instance [Nonempty value] : Nonempty (Operators value) := by
  let _ : Inhabited value := ⟨Classical.choice (inferInstance : Nonempty value)⟩
  exact ⟨default⟩

def Operators.field (ops : Operators value) (record : value) (name : String) : value :=
  ops.apply record (ops.string name)

def Operators.tag (ops : Operators value) (record : value) (tag : String) : Prop :=
  ops.field record "type" = ops.string tag

def Operators.shape (ops : Operators value) (record : value) (names : List String) : Prop :=
  ops.isFunction record ∧
    ∀ key, ops.domain record key ↔ ∃ name ∈ names, key = ops.string name

def Operators.genesis (ops : Operators value) (account : value) (balance : Int) : value :=
  ops.record [("type", ops.string "genesis"), ("account", account), ("balance", ops.number balance)]

def Operators.send (ops : Operators value) (prev : value) (balance : Int) (recipient : value) :
    value :=
  ops.record [("type", ops.string "send"), ("previous", prev),
    ("balance", ops.number balance), ("destination", recipient)]

def Operators.openAccount (ops : Operators value) (account src rep : value) : value :=
  ops.record [("type", ops.string "open"), ("account", account), ("source", src), ("rep", rep)]

def Operators.receive (ops : Operators value) (prev src : value) : value :=
  ops.record [("type", ops.string "receive"), ("previous", prev), ("source", src)]

def Operators.changeRepresentative (ops : Operators value) (prev rep : value) : value :=
  ops.record [("type", ops.string "change"), ("previous", prev), ("rep", rep)]

def Operators.signed (ops : Operators value) (block hash signingKey : value) : value :=
  ops.record [("block", block),
    ("signature", ops.record [("data", hash), ("signedWith", signingKey)])]

def Operators.validBlock (ops : Operators value) (inHash inPublicKey : value → Bool)
    (genesisBalance : Int) (block : value) : Prop :=
  let field := ops.field block
  (ops.tag block "genesis" ∧ ops.shape block ["type", "account", "balance"] ∧
    inPublicKey (field "account") ∧ field "balance" = ops.number genesisBalance) ∨
  (ops.tag block "send" ∧ ops.shape block ["type", "previous", "balance", "destination"] ∧
    inHash (field "previous") ∧ inPublicKey (field "destination") ∧
    ∃ amount : Int, 0 ≤ amount ∧ amount ≤ genesisBalance ∧ field "balance" = ops.number amount) ∨
  (ops.tag block "open" ∧ ops.shape block ["type", "account", "source", "rep"] ∧
    inPublicKey (field "account") ∧ inHash (field "source") ∧ inPublicKey (field "rep")) ∨
  (ops.tag block "receive" ∧ ops.shape block ["type", "previous", "source"] ∧
    inHash (field "previous") ∧ inHash (field "source")) ∨
  (ops.tag block "change" ∧ ops.shape block ["type", "previous", "rep"] ∧
    inHash (field "previous") ∧ inPublicKey (field "rep"))

def Operators.validSigned (ops : Operators value)
    (inHash inPrivateKey inPublicKey : value → Bool) (genesisBalance : Int) (signed : value) : Prop :=
  let signature := ops.field signed "signature"
  ops.shape signed ["block", "signature"] ∧
    ops.validBlock inHash inPublicKey genesisBalance (ops.field signed "block") ∧
    ops.shape signature ["data", "signedWith"] ∧
    inHash (ops.field signature "data") ∧ inPrivateKey (ops.field signature "signedWith")

def Operators.blockAt (ops : Operators value) (ledger hash : value) : value :=
  ops.field (ops.apply ledger hash) "block"

def Operators.recursiveHashFunction (ops : Operators value) (body : value → value → value) :
    value :=
  ops.choose fun candidate => candidate = ops.hashFunction (body candidate)

def Operators.publicKeyOf [DecidableEq value] (ops : Operators value) (ledger hash : value) : value :=
  let keys := ops.recursiveHashFunction fun candidate h =>
    let b := ops.blockAt ledger h
    if ops.field b "type" = ops.string "genesis" ∨ ops.field b "type" = ops.string "open"
    then ops.field b "account"
    else ops.apply candidate (ops.field b "previous")
  ops.apply keys hash

def Operators.isReal (ops : Operators value) (x : value) : Prop :=
  ∃ n : ℝ, x = ops.number n

def Operators.infinity (ops : Operators value) : value :=
  ops.choose fun x => ¬ ops.isReal x

def Operators.minusInfinity (ops : Operators value) : value :=
  ops.choose fun x => ¬ ops.isReal x ∧ x ≠ ops.infinity

def Operators.add (ops : Operators value) (left right : value) : value :=
  ops.apply ops.addition (ops.pair left right)

def Operators.subtract (ops : Operators value) (left right : value) : value :=
  ops.choose fun result =>
    (∃ a b : ℝ, left = ops.number a ∧ right = ops.number b ∧
      result = ops.number (a - b)) ∨
    (ops.isReal left ∧ right = ops.infinity ∧ result = ops.minusInfinity) ∨
    (ops.isReal left ∧ right = ops.minusInfinity ∧ result = ops.infinity)

def Operators.le (ops : Operators value) (left right : value) : Prop :=
  let result := ops.choose fun out =>
    (∃ a b : ℝ, left = ops.number a ∧ right = ops.number b ∧
      ((a ≤ b ∧ out = ops.truth) ∨ (b < a ∧ out = ops.falsity))) ∨
    (left = ops.infinity ∧ (ops.isReal right ∨ right = ops.minusInfinity) ∧ out = ops.falsity) ∨
    ((ops.isReal left ∨ left = ops.minusInfinity) ∧ right = ops.infinity ∧ out = ops.truth) ∨
    (left = right ∧ out = ops.truth)
  ops.toBoolean result

def Operators.balanceAt (ops : Operators value) (ledger hash : value) : value :=
  let balances := ops.recursiveHashFunction fun candidate h =>
    let b := ops.blockAt ledger h
    let field := ops.field b
    let previous := ops.apply candidate (field "previous")
    let source := ops.blockAt ledger (field "source")
    let sent := ops.subtract
      (ops.apply candidate (ops.field source "previous")) (ops.field source "balance")
    ops.choose fun result =>
      (ops.tag b "open" ∧ result = sent) ∨
      (ops.tag b "send" ∧ result = field "balance") ∨
      (ops.tag b "receive" ∧ result = ops.add previous sent) ∨
      (ops.tag b "change" ∧ result = previous) ∨
      (ops.tag b "genesis" ∧ result = field "balance")
  ops.apply balances hash

def Operators.updateRow [DecidableEq value] (ops : Operators value) (row hash signed : value) :
    value :=
  ops.hashFunction fun h => if h = hash then signed else ops.apply row h

end NanoData

open NanoData

veil module Nano

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type value

immutable individual ops : Operators value
immutable relation inNode : value → Bool
immutable relation inHash : value → Bool
immutable relation inPrivateKey : value → Bool
immutable relation inPublicKey : value → Bool
immutable individual noHash : value
immutable individual noBlock : value
immutable individual emptyLedger : value
immutable function publicKeyAt : value → value → value
immutable relation signedValid : value → Bool
immutable relation isFunctionValue : value → Bool
immutable relation valueDomain : value → value → Bool
immutable function valueAt : value → value → value
immutable relation matchesSignature : value → value → value → Bool
immutable individual genesisBalance : Int
immutable individual keyPair : value
immutable individual ownership : value
immutable relation calculateHash : value → value → value → Bool

individual lastHash : value
function ledger : value → value
relation received : value → value → Bool

#gen_state

assumption [chooseWitness] ∀ (eligible : value → Prop),
  (∃ x, eligible x) → eligible (ops.choose eligible)
assumption [functionExtensional] ∀ f g, ops.isFunction f → ops.isFunction g →
  (∀ k, ops.domain f k = ops.domain g k) →
  (∀ k, ops.domain f k → ops.apply f k = ops.apply g k) → f = g
-- Function graph entries are ordinary set-theoretic values. This does not
-- constrain cycles formed by following a ledger's stored hash references.
assumption [functionValuesWellFounded] WellFounded (fun x f =>
  ops.isFunction f ∧ ∃ key, ops.domain f key ∧ (x = key ∨ x = ops.apply f key))
assumption [stringsInjective] ∀ a b : String, ops.string a = ops.string b → a = b
assumption [charactersInjective] ∀ a b : Char, ops.character a = ops.character b → a = b
assumption [numbersInjective] ∀ a b : ℝ, ops.number a = ops.number b → a = b
assumption [truthValuesDistinct] ops.truth ≠ ops.falsity
assumption [booleanCoercion] ops.toBoolean ops.truth ∧ ¬ ops.toBoolean ops.falsity
assumption [stringDomain] ∀ s : String,
  ops.isFunction (ops.string s) ∧
  ∀ key, ops.domain (ops.string s) key ↔ ∃ i : Nat, i < s.toList.length ∧
    key = ops.number ((i : ℝ) + 1)
assumption [stringRead] ∀ (s : String) (i : Nat) (c : Char), s.toList[i]? = some c →
  ops.apply (ops.string s) (ops.number ((i : ℝ) + 1)) = ops.character c
assumption [pairDomain] ∀ a b,
  ops.isFunction (ops.pair a b) ∧
  ∀ key, ops.domain (ops.pair a b) key ↔ key = ops.number 1 ∨ key = ops.number 2
assumption [pairRead] ∀ a b,
  ops.apply (ops.pair a b) (ops.number 1) = a ∧ ops.apply (ops.pair a b) (ops.number 2) = b
assumption [additionDomain] ops.isFunction ops.addition ∧
  ∀ key, ops.domain ops.addition key ↔
    ∃ a b : ℝ, key = ops.pair (ops.number a) (ops.number b)
assumption [realAddition] ∀ a b : ℝ,
  ops.add (ops.number a) (ops.number b) = ops.number (a + b)
assumption [outsideReal] ∃ a b, a ≠ b ∧ ¬ ops.isReal a ∧ ¬ ops.isReal b
assumption [hashFunctionDomain] ∀ entry : value → value,
  ops.isFunction (ops.hashFunction entry) ∧
    ∀ k, ops.domain (ops.hashFunction entry) k = inHash k
assumption [hashFunctionRead] ∀ (entry : value → value) k,
  inHash k → ops.apply (ops.hashFunction entry) k = entry k
assumption [isFunctionValueDefinition] ∀ f, isFunctionValue f ↔ ops.isFunction f
assumption [valueDomainDefinition] ∀ f k, valueDomain f k = ops.domain f k
assumption [valueAtDefinition] ∀ f k, valueAt f k = ops.apply f k
-- The initializer's constant function is represented by its graph.
-- This characterizes the same value by function extensionality.
assumption [emptyLedgerDomain] isFunctionValue emptyLedger ∧
  ∀ h, valueDomain emptyLedger h = inHash h
assumption [emptyLedgerRead] ∀ h, inHash h → valueAt emptyLedger h = noBlock
assumption [recordDomain] ∀ fields : List (String × value),
  ops.isFunction (ops.record fields) ∧
    ∀ key, ops.domain (ops.record fields) key ↔ ∃ name out, (name, out) ∈ fields ∧ key = ops.string name
assumption [recordRead] ∀ (fields : List (String × value)) name out,
  fields.lookup name = some out → ops.field (ops.record fields) name = out
assumption [signedValidDefinition] ∀ signed,
  signedValid signed ↔ ops.validSigned inHash inPrivateKey inPublicKey genesisBalance signed
assumption [noHashChoice] noHash = ops.choose (fun h => ¬ inHash h)
assumption [noHashOutside] ¬ inHash noHash
assumption [noBlockChoice] noBlock = ops.choose
  (fun b => ¬ signedValid b)
assumption [noBlockOutside] ¬ ops.validSigned inHash inPrivateKey inPublicKey genesisBalance noBlock
assumption [genesisBalanceNat] 0 ≤ genesisBalance
assumption [keyPairDomain] ops.isFunction keyPair ∧ ∀ k, ops.domain keyPair k = inPrivateKey k
assumption [keyPairRange] ∀ k, inPrivateKey k → inPublicKey (ops.apply keyPair k)
assumption [ownershipDomain] ops.isFunction ownership ∧ ∀ n, ops.domain ownership n = inNode n
assumption [ownershipRange] ∀ n, inNode n → inPrivateKey (ops.apply ownership n)

-- Name the recursive result in the theory. The equality gives the same
-- result for every input, including any failed source fixed-point choice.
assumption [publicKeyAtDefinition] ∀ ledgerValue hash,
  publicKeyAt ledgerValue hash = ops.publicKeyOf ledgerValue hash

ghost relation AccountOpen (n : value) (key : value) :=
  ∃ h, inHash h ∧ ops.apply (ledger n) h ≠ noBlock ∧
    let block := ops.blockAt (ledger n) h
    (ops.tag block "genesis" ∨ ops.tag block "open") ∧ ops.field block "account" = key

ghost relation SendReceived (n : value) (sourceHash : value) :=
  ∃ h, inHash h ∧ ops.apply (ledger n) h ≠ noBlock ∧
    let block := ops.blockAt (ledger n) h
    (ops.tag block "open" ∨ ops.tag block "receive") ∧ ops.field block "source" = sourceHash

ghost relation SendTo (n : value) (h : value) (recipient : value) :=
  ops.apply (ledger n) h ≠ noBlock ∧
    let block := ops.blockAt (ledger n) h
    ops.tag block "send" ∧ ops.field block "destination" = recipient

assumption [matchesSignatureDefinition] ∀ b expectedKey h,
  matchesSignature b expectedKey h ↔
    let signature := ops.field b "signature"
    ops.apply keyPair (ops.field signature "signedWith") = expectedKey ∧
      ops.field signature "data" = h

ghost relation ValidateSignature (b : value) (expectedKey : value) (h : value) :=
  matchesSignature b expectedKey h

ghost relation Processable (n : value) (b : value) (h : value) :=
  let block := ops.field b "block"
  let prev := ops.field block "previous"
  let src := ops.field block "source"
  let account := ops.field block "account"
  let hasPrevious := ops.apply (ledger n) prev ≠ noBlock
  let previousKey := publicKeyAt (ledger n) prev
  (ops.tag block "open" ∧ SendTo n src account ∧ ¬ AccountOpen n account ∧
    ValidateSignature b account h) ∨
  (ops.tag block "send" ∧ hasPrevious ∧
    ops.le (ops.field block "balance") (ops.balanceAt (ledger n) prev) ∧
    ValidateSignature b previousKey h) ∨
  (ops.tag block "receive" ∧ hasPrevious ∧ SendTo n src previousKey ∧
    ¬ SendReceived n src ∧ ValidateSignature b previousKey h) ∨
  (ops.tag block "change" ∧ hasPrevious ∧ ValidateSignature b previousKey h)

ghost relation TypeInvariant :=
  (inHash lastHash ∨ lastHash = noHash) ∧
  (∀ n, inNode n → isFunctionValue (ledger n) ∧
    (∀ h, valueDomain (ledger n) h = inHash h) ∧
    (∀ h, inHash h → let b := valueAt (ledger n) h
      b = noBlock ∨ signedValid b)) ∧
  (∀ n b, inNode n → received n b →
    signedValid b)

ghost relation SafetyInvariant :=
  ∀ n h, inNode n → inHash h →
    let b := valueAt (ledger n) h
    b ≠ noBlock → ValidateSignature b (publicKeyAt (ledger n) h) h

after_init {
  lastHash := noHash
  ledger N := emptyLedger
  received N B := false
}

action CreateGenesisBlock {
  require lastHash = noHash
  let signingKey : value :| inPrivateKey signingKey
  let b := ops.genesis (ops.apply keyPair signingKey) genesisBalance
  let h : value :| calculateHash b lastHash h
  let signed := ops.signed b h signingKey
  ledger N := if inNode N then ops.updateRow (ledger N) h signed else ledger N
  lastHash := h
}

action CreateOpenBlock (n : value) {
  require inNode n
  let signingKey := ops.apply ownership n
  let account := ops.apply keyPair signingKey
  let rep : value :| inPublicKey rep
  let src : value :| inHash src ∧ SendTo n src account
  let b := ops.openAccount account src rep
  let h : value :| calculateHash b lastHash h
  let signed := ops.signed b h signingKey
  received N B := received N B ∨ (inNode N ∧ B = signed)
  lastHash := h
}

action CreateSendBlock (n : value) {
  require inNode n
  let signingKey := ops.apply ownership n
  let account := ops.apply keyPair signingKey
  let prev : value :| inHash prev ∧ ops.apply (ledger n) prev ≠ noBlock ∧
    publicKeyAt (ledger n) prev = account
  let recipient : value :| inPublicKey recipient
  let amount : Int :| 0 ≤ amount ∧ amount ≤ genesisBalance ∧
    ops.le (ops.number amount) (ops.balanceAt (ledger n) prev)
  let b := ops.send prev amount recipient
  let h : value :| calculateHash b lastHash h
  let signed := ops.signed b h signingKey
  received N B := received N B ∨ (inNode N ∧ B = signed)
  lastHash := h
}

action CreateReceiveBlock (n : value) {
  require inNode n
  let signingKey := ops.apply ownership n
  let account := ops.apply keyPair signingKey
  let prev : value :| inHash prev ∧ ops.apply (ledger n) prev ≠ noBlock ∧
    publicKeyAt (ledger n) prev = account
  let src : value :| inHash src ∧ SendTo n src account
  let b := ops.receive prev src
  let h : value :| calculateHash b lastHash h
  let signed := ops.signed b h signingKey
  received N B := received N B ∨ (inNode N ∧ B = signed)
  lastHash := h
}

action CreateChangeRepBlock (n : value) {
  require inNode n
  let signingKey := ops.apply ownership n
  let account := ops.apply keyPair signingKey
  let prev : value :| inHash prev ∧ ops.apply (ledger n) prev ≠ noBlock ∧
    publicKeyAt (ledger n) prev = account
  let rep : value :| inPublicKey rep
  let b := ops.changeRepresentative prev rep
  let h : value :| calculateHash b lastHash h
  let signed := ops.signed b h signingKey
  received N B := received N B ∨ (inNode N ∧ B = signed)
  lastHash := h
}

action ProcessBlock (n : value) {
  require inNode n
  let b : value :| received n b
  let h : value :| calculateHash (ops.field b "block") lastHash h ∧ Processable n b h
  ledger n := ops.updateRow (ledger n) h b
  received n b := false
  lastHash := h
}

action stutter { pure () }

temporal (only := verify) [Safety] ⌜ TypeInvariant ∧ SafetyInvariant ⌝

-- NanoBlockchain baseline clauses.
--
-- The model declares no `safety` clause. Its only obligation is the temporal goal
-- `Safety`, the state predicate `⌜ TypeInvariant ∧ SafetyInvariant ⌝` with no `□`:
-- it is about the first position of the run and is proved from `hInit` alone.

-- Representation fact: only nodes ever hold received (pending) blocks. Every
-- Create* action adds `signed` to `received N` only under `inNode N`, ProcessBlock
-- only clears an entry, and the initializer starts with none.
invariant [received_only_at_nodes] ∀ N B, received N B → inNode N
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/nano-blockchain/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Safety]
  tclear * - hInit
  unveil_temporal
  all_goals
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEL, hELR, -⟩ := hass
    obtain ⟨hLH, hLed, hRec⟩ := hInit
    grind

end Nano
