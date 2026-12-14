import VeilRefinement.Frontend

/-! The pinned PlusCal translation and its `PCalTypeOK` invariant.
    A sparse bag lists one entry per token copy. Each node's payload
    multiplicity is kept separately. Token charges and counters are integers
    and bag indices range over the entries actually present. -/
veil module Ewd998EWD998PCalConcrete

type node
type tokenBag
enum colorT = {white, black}

immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

immutable function bagSize : tokenBag → Nat
immutable function bagNode : tokenBag → Nat → node
immutable function bagCharge : tokenBag → Nat → Int
immutable function bagColor : tokenBag → Nat → colorT
immutable individual emptyBag : tokenBag
immutable function bagInsert : tokenBag → node → Int → colorT → tokenBag
immutable function bagErase : tokenBag → Nat → tokenBag

individual tokens : tokenBag
function plMsgs : node → Nat
relation active : node → Bool
function color : node → colorT
function counter : node → Int

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

assumption [empty_size] bagSize emptyBag = 0
assumption [insert_size] ∀ (b : tokenBag) (n : node) (q : Int) (c : colorT),
  bagSize (bagInsert b n q c) = bagSize b + 1
assumption [insert_first] ∀ (b : tokenBag) (n : node) (q : Int) (c : colorT),
  bagNode (bagInsert b n q c) 0 = n ∧ bagCharge (bagInsert b n q c) 0 = q ∧
  bagColor (bagInsert b n q c) 0 = c
assumption [insert_rest] ∀ (b : tokenBag) (n : node) (q : Int) (c : colorT) (i : Nat),
  i < bagSize b →
    bagNode (bagInsert b n q c) (i + 1) = bagNode b i ∧
    bagCharge (bagInsert b n q c) (i + 1) = bagCharge b i ∧
    bagColor (bagInsert b n q c) (i + 1) = bagColor b i
assumption [erase_size] ∀ (b : tokenBag) (i : Nat),
  i < bagSize b → bagSize (bagErase b i) + 1 = bagSize b
assumption [erase_reads] ∀ (b : tokenBag) (i j : Nat),
  i < bagSize b → j < bagSize (bagErase b i) →
    bagNode (bagErase b i) j = bagNode b (if j < i then j else j + 1) ∧
    bagCharge (bagErase b i) j = bagCharge b (if j < i then j else j + 1) ∧
    bagColor (bagErase b i) j = bagColor b (if j < i then j else j + 1)

after_init {
  tokens := bagInsert emptyBag (nodeAt 0) (0 : Int) black
  plMsgs I := 0
  active I := *
  color I := black
  counter I := (0 : Int)
}

action SendPayload {
  require ∃ i dst : node, active i ∧ dst ≠ i
  let i :| active i ∧ ∃ dst : node, dst ≠ i
  let dst :| dst ≠ i
  plMsgs dst := plMsgs dst + 1
  counter i := counter i + (1 : Int)
}

action RecvPayload {
  require ∃ i : node, plMsgs i > 0
  let i :| plMsgs i > 0
  counter i := counter i - (1 : Int)
  active i := true
  color i := black
  plMsgs i := plMsgs i - 1
}

action Deactivate (i : node) {
  active i := false
}

ghost relation passable (k : Nat) :=
  bagNode tokens k ≠ nodeAt 0 ∧ ¬ active (bagNode tokens k)

action PassToken {
  require ∃ k : Nat, k < bagSize tokens ∧ passable k
  let k :| k < bagSize tokens ∧ passable k
  let i := bagNode tokens k
  let dst := nodeAt (indexOf i - 1)
  let nq := bagCharge tokens k + counter i
  let nc := if color i = black then black else bagColor tokens k
  tokens := bagInsert (bagErase tokens k) dst nq nc
  color i := white
}

ghost relation probeable (k : Nat) :=
  bagNode tokens k = nodeAt 0 ∧
  (color (nodeAt 0) = black ∨ bagCharge tokens k + counter (nodeAt 0) ≠ (0 : Int) ∨ bagColor tokens k = black)

action InitiateProbe {
  require ∃ k : Nat, k < bagSize tokens ∧ probeable k
  let k :| k < bagSize tokens ∧ probeable k
  let dst := nodeAt (numNodes - 1)
  tokens := bagInsert (bagErase tokens k) dst (0 : Int) white
  color (nodeAt 0) := white
}

-- All message kinds and field domains are enforced by the sorts. One
-- entry globally means exactly one token key with multiplicity one.
safety [PCalTypeOK] bagSize tokens = 1

action stutter { pure () }
-- EWD998 Init allows arbitrary active/color and any token position in Node.
-- The concrete initializer makes the chosen token the one at slot zero.
temporal (only := verify) [InitRefinement]
  ⌜ (∀ i : node, counter i = (0 : Int) ∧ plMsgs i = 0) ∧
     bagCharge tokens 0 = (0 : Int) ∧ bagColor tokens 0 = black ⌝

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Ewd998EWD998PCalConcrete
