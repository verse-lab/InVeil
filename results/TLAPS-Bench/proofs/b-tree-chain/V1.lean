import results.«TLAPS-Bench».proofs.«b-tree-chain».Original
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

veil module Btree_v1

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- Veil lowers `maxRecDepth` to 1024 inside a module; these actions are long.
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

-- Universes of the values that occupy node / key / value positions.
type node
type nodeSet
type key
type keySet
instantiate keySets : TLA.FinSet key keySet
open TLA (FinSet)
type val

-- `CONSTANTS Nodes, Keys, Vals, MaxOccupancy`
immutable relation isNode : node → Bool
immutable relation isKey : key → Bool
immutable relation isVal : val → Bool
immutable individual maxOcc : Nat

-- Naturals' `<` (constrained on `Keys` by `KeysAreOrdered`) and `>=`
-- (read by `KeyAtLeast` only outside `Keys`), tied together by Naturals'
-- definitions (`lt_ge_naturals`).
immutable relation klt : key → key → Bool
immutable relation kge : key → key → Bool

immutable function keysBelow : keySet → key → keySet
immutable function keysAbove : keySet → key → keySet
immutable function keysAtLeast : keySet → key → keySet
immutable function keyAt : keySet → Int → key
immutable function keyIndex : keySet → key → Int
immutable function maxCandidates : keySet → keySet
immutable function closestCandidates : keySet → key → keySet
immutable function pivotCandidates : keySet → keySet
immutable function chooseKey : keySet → key
-- The source uses extensional maps as values, including in unspecified
-- applications. These carriers reify them as first-order values.
type keyTable
type childTable
type valueTable
type nodeTable
type routeTable
type nodeStack

immutable individual emptyStack : nodeStack
immutable function pushStack : node → nodeStack → nodeStack
immutable relation stackEmpty : nodeStack → Bool
immutable function stackTop : nodeStack → node
immutable relation stackHas : node → nodeStack → Bool
immutable function stackLength : nodeStack → Nat
immutable function stackAt : nodeStack → Nat → node

immutable function storedKeys : keyTable → node → keySet
immutable function storedChild : childTable → node → key → node
immutable function storedValue : valueTable → node → key → val
immutable function storedNode : nodeTable → node → node
immutable function outsideChild : childTable → node → key → node
immutable relation outsideKeyMem : keyTable → node → key → Bool
immutable relation outsideKeysFinite : keyTable → node → Bool
immutable function outsideSplitKeys : keyTable → node → keySet
immutable function outsideKeyCount : keyTable → node → Int
immutable relation outsideLeaf : nodeSet → node → Bool
immutable function outsideValue : valueTable → node → key → val
immutable function outsideNodeMap : nodeTable → node → node

immutable individual initialKeys : keyTable
immutable individual initialChildren : childTable
immutable individual initialValues : valueTable
immutable individual initialLast : nodeTable
immutable function putKeys : keyTable → node → keySet → keyTable
immutable function putChild : childTable → node → key → node → childTable
immutable function putValue : valueTable → node → key → val → valueTable
immutable function putLast : nodeTable → node → node → nodeTable
immutable function moveValues : valueTable → node → node → keySet → keySet → valueTable
immutable function splitChildren :
  childTable → node → node → node → key → keySet → keySet → keySet → childTable

immutable relation routeLeaf : routeTable → node → Bool
immutable function routeTarget : routeTable → node → node
immutable function routeFor : nodeSet → keyTable → childTable → nodeTable → key → routeTable
immutable relation descentExists : routeTable → Bool
immutable function chosenDescent : routeTable → nodeTable
immutable function failedDescentRead : node → node
immutable function childRead : childTable → node → key → node
immutable relation keyMember : keyTable → node → key → Bool
immutable function valueRead : valueTable → node → key → val
immutable function nodeRead : nodeTable → node → node
immutable function findLeafFor : nodeSet → keyTable → childTable → nodeTable → key → node → node

immutable relation nodeMem : node → nodeSet → Bool
immutable individual allNodes : nodeSet
immutable individual outsideNodes : nodeSet
immutable individual emptyNodes : nodeSet
immutable function insertNode : nodeSet → node → nodeSet
immutable function removeNode : nodeSet → node → nodeSet
immutable function chooseNode : nodeSet → node

-- `NIL == CHOOSE x : x \notin Nodes`, in node and in value positions;
-- `MISSING == CHOOSE v : v \notin Vals`; the strings "ok", "error".
immutable individual nilN : node
immutable individual nilV : val
immutable individual missingV : val
immutable individual okV : val
immutable individual errorV : val
-- Canonical storage for the ignored payload of ArgsNil.
immutable individual unusedArgKey : key
-- Fixed applications outside the domains of NIL and the one-element tuple.
immutable individual nilArgKey : key
immutable individual nilArgValue : val
immutable function singleArgValue : key → val

-- `States`; `StatesAreDistinct` is the distinctness of the constructors.
enum stateT = {StReady, StGetValue, StFindLeafToAdd, StWhichToSplit,
               StAddToLeaf, StSplitLeaf, StSplitInner, StSplitRootLeaf,
               StSplitRootInner, StUpdateLeaf}

-- `op \in {"get", "insert", "update", NIL}`: only these literals are ever
-- written to `op`, and nothing reads it.
enum opT = {OpNil, OpGet, OpInsert, OpUpdate}

-- `args` is only ever `NIL`, `<<key>>` or `<<key, val>>`.
enum argsT = {ArgsNil, ArgsK, ArgsKV}

individual root : node
individual leaves : nodeSet
individual keys : keyTable
individual children : childTable
individual last : nodeTable
individual values : valueTable

individual focus : node
individual toSplit : nodeStack
individual opKind : opT
individual argsShape : argsT
individual argKey : key
individual argVal : val
individual ret : val
individual pcState : stateT

-- Ghost state (history): the key range of each node, its parent, the key its
-- parent points to it under, and its height.
relation inRange : node → key → Bool
function par : node → node
function pkey : node → key
function ht : node → Int

#gen_state

theory ghost relation keyAtLeast (a b : key) :=
  if isKey a ∧ isKey b then ¬ klt a b else kge a b

assumption [key_set_ext] ∀ (s t : keySet),
  (∀ k, FinSet.mem k s ↔ FinSet.mem k t) → s = t
assumption [key_empty_mem] ∀ (k : key), ¬ FinSet.mem k (FinSet.empty : keySet)
assumption [key_insert_mem] ∀ (s : keySet) x y,
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [key_card_empty] FinSet.card (FinSet.empty : keySet) = 0
assumption [key_card_insert] ∀ (s : keySet) k,
  FinSet.card (FinSet.insert k s) = FinSet.card s + if FinSet.mem k s then 0 else 1
assumption [key_card_nat] ∀ (s : keySet), 0 ≤ FinSet.card s
-- A bounded enumeration makes the cardinality exact even if the key sort is infinite.
assumption [key_index_read] ∀ (s : keySet) k,
  FinSet.mem k s →
    0 ≤ keyIndex s k ∧ keyIndex s k < FinSet.card s ∧ keyAt s (keyIndex s k) = k
assumption [key_index_write] ∀ (s : keySet) i,
  0 ≤ i → i < FinSet.card s →
    FinSet.mem (keyAt s i) s ∧ keyIndex s (keyAt s i) = i
assumption [key_below_mem] ∀ (s : keySet) p k,
  FinSet.mem k (keysBelow s p) ↔ FinSet.mem k s ∧ klt k p
assumption [key_above_mem] ∀ (s : keySet) p k,
  FinSet.mem k (keysAbove s p) ↔ FinSet.mem k s ∧ klt p k
assumption [key_at_least_mem] ∀ (s : keySet) p k,
  FinSet.mem k (keysAtLeast s p) ↔ FinSet.mem k s ∧ keyAtLeast k p

theory ghost relation isMaxOf (s : keySet) (x : key) :=
  FinSet.mem x s ∧ ∀ y, FinSet.mem y s → y ≠ x → klt y x

theory ghost relation isClosestAbove (s : keySet) (q x : key) :=
  FinSet.mem x s ∧ klt q x ∧
    ¬ ∃ y, FinSet.mem y s ∧ y ≠ x ∧ klt q y ∧ klt y x

theory ghost relation isPivotOf (s : keySet) (p : key) :=
  FinSet.mem p s ∧
    (FinSet.card (keysBelow s p) = FinSet.card (keysAbove s p) ∨
     FinSet.card (keysBelow s p) = FinSet.card (keysAbove s p) + 1)

assumption [max_candidates] ∀ (s : keySet) k,
  FinSet.mem k (maxCandidates s) ↔ isMaxOf s k
assumption [closest_candidates] ∀ (s : keySet) q k,
  FinSet.mem k (closestCandidates s q) ↔ isClosestAbove s q k
assumption [pivot_candidates] ∀ (s : keySet) k,
  FinSet.mem k (pivotCandidates s) ↔ isPivotOf s k
assumption [key_choice] ∀ (s : keySet),
  (∃ k, FinSet.mem k s) → FinSet.mem (chooseKey s) s

-- `ASSUME KeysAreOrdered == IsStrictlyTotallyOrderedUnder(<, Keys)`
assumption [keys_irreflexive] ∀ x, isKey x → ¬ klt x x
assumption [keys_antisymmetric] ∀ x y, isKey x → isKey y → klt x y → klt y x → x = y
assumption [keys_transitive] ∀ x y z, isKey x → isKey y → isKey z →
  klt x y → klt y z → klt x z
assumption [keys_total] ∀ x y, isKey x → isKey y → x ≠ y → (klt x y ∨ klt y x)
-- Naturals defines `a >= b == b \leq a` and `a < b == (a \leq b) /\ (a # b)`
-- for all values, so `a < b` iff `b >= a /\ a # b`.
assumption [lt_ge_naturals] ∀ a b, klt a b ↔ (kge b a ∧ a ≠ b)
-- `ASSUME MaxOccupancyPermitsSplitting == MaxOccupancy \in Nat /\ MaxOccupancy >= 2`
assumption [max_occupancy] maxOcc ≥ 2
-- `ASSUME NodePoolIsNonEmpty == Nodes # {}`
assumption [nodes_nonempty] ∃ n, isNode n
assumption [node_set_extensionality] ∀ (s t : nodeSet),
  (∀ n, nodeMem n s ↔ nodeMem n t) → s = t
assumption [all_nodes_membership] ∀ n, nodeMem n allNodes ↔ isNode n
assumption [outside_nodes_membership] ∀ n, nodeMem n outsideNodes ↔ ¬ isNode n
-- Reachable parent sets begin as all Nodes or empty. Free and parent sets
-- change only at the finitely many node rows updated by a transition.
assumption [empty_nodes_membership] ∀ n, ¬ nodeMem n emptyNodes
assumption [insert_node_membership] ∀ (s : nodeSet) n m,
  nodeMem m (insertNode s n) ↔ nodeMem m s ∨ m = n
assumption [remove_node_membership] ∀ (s : nodeSet) n m,
  nodeMem m (removeNode s n) ↔ nodeMem m s ∧ m ≠ n
assumption [node_set_comprehension] ∀ (p : BtreeMap node Bool),
  ∃ s : nodeSet, ∀ n, nodeMem n s ↔ p.read n
assumption [node_choice] ∀ (s : nodeSet), (∃ n, nodeMem n s) → nodeMem (chooseNode s) s
assumption [nil_choice] nilN = chooseNode outsideNodes
-- Definitions of `NIL` and `MISSING` (encoding facts).
assumption [nil_not_node] ¬ isNode nilN
assumption [missing_not_val] ¬ isVal missingV

-- Two tables with equal defined entries represent the same TLA+ function.
assumption [keys_extensional] ∀ (a b : keyTable),
  (∀ n, isNode n → storedKeys a n = storedKeys b n) → a = b
assumption [child_extensional] ∀ (a b : childTable),
  (∀ n k, isNode n → isKey k → storedChild a n k = storedChild b n k) → a = b
assumption [value_extensional] ∀ (a b : valueTable),
  (∀ n k, isNode n → isKey k → storedValue a n k = storedValue b n k) → a = b
assumption [last_extensional] ∀ (a b : nodeTable),
  (∀ n, isNode n → storedNode a n = storedNode b n) → a = b

assumption [node_table_comprehension] ∀ (f : BtreeMap node node),
  ∃ t : nodeTable, ∀ n, isNode n → storedNode t n = f.read n

assumption [keys_initial] ∀ n, isNode n → storedKeys initialKeys n = (FinSet.empty : keySet)
assumption [child_initial] ∀ n k, isNode n → isKey k → storedChild initialChildren n k = nilN
assumption [value_initial] ∀ n k, isNode n → isKey k → storedValue initialValues n k = nilV
-- Reify the source sequence with zero-based positions. The indexing laws
-- retain the head and all entries even on arbitrary prestates.
assumption [stack_empty_length] stackLength emptyStack = 0
assumption [stack_empty] ∀ s, stackEmpty s ↔ stackLength s = 0
assumption [stack_extensional] ∀ s t, stackLength s = stackLength t →
  (∀ i, i < stackLength s → stackAt s i = stackAt t i) → s = t
assumption [stack_top] ∀ s, ¬ stackEmpty s → stackTop s = stackAt s 0
assumption [stack_membership] ∀ n s, stackHas n s ↔ ∃ i, i < stackLength s ∧ stackAt s i = n
assumption [stack_push_length] ∀ n s, stackLength (pushStack n s) = stackLength s + 1
assumption [stack_push_top] ∀ n s, stackAt (pushStack n s) 0 = n
assumption [stack_push_tail] ∀ n s i, i < stackLength s → stackAt (pushStack n s) (i + 1) = stackAt s i

assumption [last_initial] ∀ n, isNode n → storedNode initialLast n = nilN

assumption [keys_update] ∀ (a : keyTable) n s m, isNode m →
  storedKeys (putKeys a n s) m = if m = n then s else storedKeys a m
assumption [child_update] ∀ (a : childTable) n k v m j, isNode m → isKey j →
  storedChild (putChild a n k v) m j = if m = n ∧ j = k then v else storedChild a m j
assumption [value_update] ∀ (a : valueTable) n k v m j, isNode m → isKey j →
  storedValue (putValue a n k v) m j = if m = n ∧ j = k then v else storedValue a m j
assumption [last_update] ∀ (a : nodeTable) n v m, isNode m →
  storedNode (putLast a n v) m = if m = n then v else storedNode a m

assumption [child_read] ∀ a n k, childRead a n k =
  if isNode n ∧ isKey k then storedChild a n k else outsideChild a n k
assumption [key_read] ∀ a n k, keyMember a n k ↔
  (if isNode n then FinSet.mem k (storedKeys a n) else outsideKeyMem a n k)
assumption [value_read] ∀ a n k, valueRead a n k =
  if isNode n ∧ isKey k then storedValue a n k else outsideValue a n k
assumption [node_read] ∀ a n, nodeRead a n =
  if isNode n then storedNode a n else outsideNodeMap a n

-- The selector encodes which CASE arm is taken where the source guards
-- overlap. Its membership matters only at keys in the finite moved set.
assumption [move_values] ∀ (a : valueTable) n1 n2 (moved selected : keySet) n k,
  isNode n → isKey k →
  storedValue (moveValues a n1 n2 moved selected) n k =
    if n = n1 ∧ n = n2 ∧ FinSet.mem k moved then
      (if FinSet.mem k selected then nilV else valueRead a n1 k)
    else if n = n1 ∧ FinSet.mem k moved then nilV
    else if n = n2 ∧ FinSet.mem k moved then valueRead a n1 k
    else storedValue a n k

assumption [split_children] ∀ (a : childTable) n1 n2 newRoot pivot
    (lower upper selected : keySet) n k, isNode n → isKey k →
  storedChild (splitChildren a n1 n2 newRoot pivot lower upper selected) n k =
    if n = newRoot ∧ k = pivot then n1
    else if n = n1 ∧ FinSet.mem k upper then
      (if ((n = n1 ∧ FinSet.mem k lower) ∨ (n = n2 ∧ FinSet.mem k upper)) ∧
          ¬ FinSet.mem k selected then childRead a n1 k else nilN)
    else if (n = n1 ∧ FinSet.mem k lower) ∨ (n = n2 ∧ FinSet.mem k upper) then
      childRead a n1 k
    else storedChild a n k

ghost relation isFree (n : node) :=
  isNode n ∧ nodeMem n leaves ∧ storedKeys keys n = (FinSet.empty : keySet)

ghost relation isParentOf (p : node) (n : node) :=
  isNode p ∧ ((∃ k, isKey k ∧ storedChild children p k = n) ∨ storedNode last p = n)

theory ghost function descentChild (ks : keyTable) (cs : childTable) (ls : nodeTable)
    (k : key) (n : node) :=
  let s := storedKeys ks n
  if s = (FinSet.empty : keySet) ∨ keyAtLeast k (chooseKey (maxCandidates s)) then
    storedNode ls n
  else childRead cs n (chooseKey (closestCandidates s k))

assumption [route_is_leaf] ∀ ls ks cs lt k n, isNode n →
  (routeLeaf (routeFor ls ks cs lt k) n ↔ nodeMem n ls)
assumption [route_equation] ∀ ls ks cs lt k n, isNode n → ¬ nodeMem n ls →
  routeTarget (routeFor ls ks cs lt k) n = descentChild ks cs lt k n

theory ghost relation solvesDescent (route : routeTable) (solution : nodeTable) :=
  ∀ n, isNode n →
    storedNode solution n = if routeLeaf route n then n else nodeRead solution (routeTarget route n)

assumption [descent_solves_equation] ∀ (route : routeTable),
  descentExists route → solvesDescent route (chosenDescent route)

assumption [descent_has_solution] ∀ (route : routeTable),
  (∃ solution, solvesDescent route solution) → descentExists route

-- TLA+ CHOOSE depends on the solution set, even for distinct routes.
assumption [descent_choice_extensional] ∀ (route1 route2 : routeTable),
  (∀ solution, solvesDescent route1 solution ↔ solvesDescent route2 solution) →
    chosenDescent route1 = chosenDescent route2

assumption [find_leaf] ∀ ls ks cs lt k r,
  findLeafFor ls ks cs lt k r =
    (let route := routeFor ls ks cs lt k
     if descentExists route then nodeRead (chosenDescent route) r else failedDescentRead r)

-- The source isLeaf function has domain Nodes regardless of the unused
-- membership bits in the representation of a leaf map.
assumption [outside_leaf_extensional] ∀ (a b : nodeSet) n,
  (∀ m, isNode m → (nodeMem m a ↔ nodeMem m b)) →
  (outsideLeaf a n ↔ outsideLeaf b n)

-- Membership, cardinality and the finite split operand observe the same
-- value when the unspecified read denotes a represented finite set.
assumption [outside_finite_keys] ∀ (a : keyTable) n,
  ¬ isNode n → outsideKeysFinite a n →
  (∀ k, outsideKeyMem a n k ↔ FinSet.mem k (outsideSplitKeys a n)) ∧
    outsideKeyCount a n = FinSet.card (outsideSplitKeys a n)

after_init {
  leaves := allNodes
  keys := initialKeys
  children := initialChildren
  last := initialLast
  values := initialValues
  -- `root = ChooseFreeNode`
  root := chooseNode allNodes
  focus := nilN
  toSplit := emptyStack
  opKind := OpNil
  argsShape := ArgsNil
  argKey := unusedArgKey
  argVal := nilV
  ret := nilV
  pcState := StReady
  inRange N K := N = chooseNode allNodes ∧ isKey K
  par N := nilN
  pkey N := unusedArgKey
  ht N := 0
}

-- `\E key \in Keys : GetReq(key)`
action GetReq (k : key) {
  require isKey k
  require pcState = StReady
  opKind := OpGet
  argsShape := ArgsK
  argKey := k
  argVal := nilV
  ret := nilV
  pcState := StGetValue
}

action GetValue {
  require pcState = StGetValue
  -- `key == args[1]`, unspecified when `args = NIL`
  let k := if argsShape = ArgsNil then nilArgKey else argKey
  let n := findLeafFor leaves keys children last k root
  -- `key \in keysOf[node]` and `valOf[node, key]`, unspecified outside the domains
  let memb :| memb = true ↔ keyMember keys n k
  let v := valueRead values n k
  ret := if memb then v else missingV
  pcState := StReady
}

-- `\E key \in Keys, val \in Vals : InsertReq(key, val)`
action InsertReq (k : key) (v : val) {
  require isKey k
  require isVal v
  require pcState = StReady
  opKind := OpInsert
  argsShape := ArgsKV
  argKey := k
  argVal := v
  ret := nilV
  pcState := StFindLeafToAdd
}

-- `\E key \in Keys, val \in Vals : UpdateReq(key, val)`
action UpdateReq (k : key) (v : val) {
  require isKey k
  require isVal v
  require pcState = StReady
  let lf := findLeafFor leaves keys children last k root
  opKind := OpUpdate
  argsShape := ArgsKV
  argKey := k
  argVal := v
  ret := nilV
  focus := lf
  pcState := StUpdateLeaf
}

action UpdateLeaf {
  require pcState = StUpdateLeaf
  let k := if argsShape = ArgsNil then nilArgKey else argKey
  let v := if argsShape = ArgsKV then argVal
           else if argsShape = ArgsK then singleArgValue argKey else nilArgValue
  let memb :| memb = true ↔ keyMember keys focus k
  -- The table update is the identity outside the source domain.
  if memb then
    values := putValue values focus k v
    ret := okV
  else
    ret := errorV
  pcState := StReady
  focus := nilN
}

action FindLeafToAdd {
  require pcState = StFindLeafToAdd
  let k := if argsShape = ArgsNil then nilArgKey else argKey
  let lf := findLeafFor leaves keys children last k root
  -- `AtMaxOccupancy(leaf)`
  let count := if isNode lf then FinSet.card (storedKeys keys lf) else outsideKeyCount keys lf
  let atMax := count = (maxOcc : Int)
  focus := lf
  toSplit := if atMax then pushStack lf emptyStack else emptyStack
  pcState := if atMax then StWhichToSplit else StAddToLeaf
}

action WhichToSplit {
  require pcState = StWhichToSplit
  -- `node == Head(toSplit)`, unspecified on `<<>>`
  let nd := stackTop toSplit
  let parents : nodeSet :| ∀ p, nodeMem p parents ↔ isParentOf p nd
  let parent := chooseNode parents
  -- `AtMaxOccupancy(parent)` and `isLeaf[node]`
  let count := if isNode parent then FinSet.card (storedKeys keys parent) else outsideKeyCount keys parent
  let pAtMax := count = (maxOcc : Int)
  let lf :| lf = true ↔ (if isNode nd then nodeMem nd leaves else outsideLeaf leaves nd)
  let splitParent := if nd = root then false else pAtMax
  toSplit := if nd = root then toSplit
             else if splitParent then pushStack parent toSplit
             else toSplit
  pcState := if nd ≠ root ∧ ¬ splitParent ∧ lf then StSplitLeaf
             else if nd ≠ root ∧ ¬ splitParent ∧ ¬ lf then StSplitInner
             else if nd = root ∧ lf then StSplitRootLeaf
             else if nd = root ∧ ¬ lf then StSplitRootInner
             else StWhichToSplit
}

action AddToLeaf {
  require pcState = StAddToLeaf
  let k := if argsShape = ArgsNil then nilArgKey else argKey
  let v := if argsShape = ArgsKV then argVal
           else if argsShape = ArgsK then singleArgValue argKey else nilArgValue
  let memb :| memb = true ↔ keyMember keys focus k
  if ¬ memb then
    ret := okV
    keys := putKeys keys focus (FinSet.insert k (storedKeys keys focus))
    values := putValue values focus k v
  else
    ret := errorV
  pcState := StReady
}

-- `n2 == ChooseFreeNode`, `newRoot == CHOOSE n \in Nodes : IsFree(n) /\ (n # n2)`;
-- Both choices use the same fixed selector as initialization and ParentOf.
action SplitRootLeaf {
  require pcState = StSplitRootLeaf
  require ∃ n m, n ≠ m ∧ isFree n ∧ isFree m
  let freeNodes : nodeSet :| ∀ n, nodeMem n freeNodes ↔ isFree n
  let n2 := chooseNode freeNodes
  let newRoot := chooseNode (removeNode freeNodes n2)
  let n1 := stackTop toSplit
  let sourceKeys := if isNode n1 then storedKeys keys n1 else outsideSplitKeys keys n1
  let pivot := chooseKey (pivotCandidates sourceKeys)
  let ins := if argsShape = ArgsNil then nilArgKey else argKey
  let selected : keySet :| ∀ k, FinSet.mem k selected → FinSet.mem k (keysAtLeast sourceKeys pivot)
  let n1Keys := keysBelow sourceKeys pivot
  let n2Keys := keysAtLeast sourceKeys pivot
  values := moveValues values n1 n2 n2Keys selected
  leaves := insertNode (removeNode leaves newRoot) n2
  keys := putKeys (putKeys (putKeys keys newRoot (FinSet.insert pivot (FinSet.empty : keySet))) n1 n1Keys) n2 n2Keys
  children := putChild children newRoot pivot n1
  last := putLast last newRoot n2
  inRange N K := if N = newRoot then inRange n1 K
                 else if N = n1 then (inRange n1 K ∧ klt K pivot)
                 else if N = n2 then (inRange n1 K ∧ ¬ klt K pivot)
                 else inRange N K
  par N := if N = n1 ∨ N = n2 then newRoot else par N
  pkey n1 := pivot
  ht newRoot := ht n1 + 1
  ht n2 := ht n1

  root := newRoot
  pcState := StAddToLeaf
  focus := if klt ins pivot then n1 else n2
}

action SplitRootInner {
  require pcState = StSplitRootInner
  require ∃ n m, n ≠ m ∧ isFree n ∧ isFree m
  let freeNodes : nodeSet :| ∀ n, nodeMem n freeNodes ↔ isFree n
  let n2 := chooseNode freeNodes
  let newRoot := chooseNode (removeNode freeNodes n2)
  let n1 := stackTop toSplit
  let sourceKeys := if isNode n1 then storedKeys keys n1 else outsideSplitKeys keys n1
  let pivot := chooseKey (pivotCandidates sourceKeys)
  let cpiv := childRead children n1 pivot
  let l1 := nodeRead last n1
  let n1Keys := keysBelow sourceKeys pivot
  let n2Keys := keysAbove sourceKeys pivot
  let selected : keySet :| ∀ k, FinSet.mem k selected → FinSet.mem k n2Keys
  leaves := removeNode (removeNode leaves newRoot) n2
  keys := putKeys (putKeys (putKeys keys newRoot (FinSet.insert pivot (FinSet.empty : keySet))) n1 n1Keys) n2 n2Keys
  children := splitChildren children n1 n2 newRoot pivot n1Keys n2Keys selected
  last := putLast (putLast (putLast last newRoot n2) n1 cpiv) n2 l1
  inRange N K := if N = newRoot then inRange n1 K
                 else if N = n1 then (inRange n1 K ∧ klt K pivot)
                 else if N = n2 then (inRange n1 K ∧ ¬ klt K pivot)
                 else inRange N K
  par N := if N = n1 ∨ N = n2 then newRoot
           else if par N = n1 ∧ (N = l1 ∨ klt pivot (pkey N)) then n2
           else par N
  pkey n1 := pivot
  ht newRoot := ht n1 + 1
  ht n2 := ht n1

  root := newRoot
  toSplit := emptyStack
  pcState := StAddToLeaf
}

-- `n2 == ChooseFreeNode`, guarded by `HasFreeNode`.
action SplitLeaf {
  require pcState = StSplitLeaf
  require ∃ n, isFree n
  let freeNodes : nodeSet :| ∀ n, nodeMem n freeNodes ↔ isFree n
  let n2 := chooseNode freeNodes
  let n1 := stackTop toSplit
  let sourceKeys := if isNode n1 then storedKeys keys n1 else outsideSplitKeys keys n1
  let pivot := chooseKey (pivotCandidates sourceKeys)
  let parents : nodeSet :| ∀ p, nodeMem p parents ↔ isParentOf p n1
  let parent := chooseNode parents
  let ins := if argsShape = ArgsNil then nilArgKey else argKey
  let parentKeyCandidates : keySet :| ∀ k,
    FinSet.mem k parentKeyCandidates ↔ keyMember keys parent k ∧ childRead children parent k = n1
  let pk := chooseKey parentKeyCandidates
  let n1Keys := keysBelow sourceKeys pivot
  let n2Keys := keysAtLeast sourceKeys pivot
  let selected : keySet :| ∀ k, FinSet.mem k selected → FinSet.mem k n2Keys
  leaves := insertNode leaves n2
  let parentKeys := FinSet.insert pivot (storedKeys keys parent)
  keys := putKeys (putKeys (putKeys keys parent parentKeys) n1 n1Keys) n2 n2Keys
  children := putChild children parent pivot n1
  if nodeRead last parent = n1 then
    last := putLast last parent n2
  else
    children := putChild children parent pk n2
  values := moveValues values n1 n2 n2Keys selected
  inRange N K := if N = n1 then (inRange n1 K ∧ klt K pivot)
                 else if N = n2 then (inRange n1 K ∧ ¬ klt K pivot)
                 else inRange N K
  par n2 := parent
  pkey n1 := pivot
  pkey n2 := pk
  ht n2 := ht n1

  pcState := StAddToLeaf
  focus := if klt ins pivot then n1 else n2
}

-- `TypeOk`, minus the conjuncts the sorts enforce (`isLeaf`, `op`, `state`).
safety [TypeOk]
  isNode root ∧
  (∀ n k, isNode n → FinSet.mem k (storedKeys keys n) → isKey k) ∧
  (∀ n k, isNode n → isKey k → (isNode (storedChild children n k) ∨ storedChild children n k = nilN)) ∧
  (∀ n, isNode n → (isNode (storedNode last n) ∨ storedNode last n = nilN)) ∧
  (∀ n k, isNode n → isKey k → (isVal (storedValue values n k) ∨ storedValue values n k = nilV)) ∧
  (isNode focus ∨ focus = nilN) ∧
  (∀ x, stackHas x toSplit → isNode x) ∧
  (isVal ret ∨ ret = okV ∨ ret = errorV ∨ ret = missingV ∨ ret = nilV)

-- `InnersMustHaveLast == \A n \in Inners : lastOf[n] # NIL`
safety [InnersMustHaveLast]
  isNode N ∧ ¬ nodeMem N leaves → storedNode last N ≠ nilN

-- `LeavesCantHaveLast == \A n \in Leaves : lastOf[n] = NIL`
safety [LeavesCantHaveLast]
  isNode N ∧ nodeMem N leaves → storedNode last N = nilN

-- `KeyOrderPreserved == \A n \in Inners : \A k \in keysOf[n] :
--                         \A kc \in keysOf[childOf[n, k]] : kc < k`
safety [KeyOrderPreserved]
  (isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N)) →
    (let child := childRead children N K
     keyMember keys child KC → klt KC K)

-- `KeysInLeavesAreUnique == \A n1, n2 \in Leaves :
--                             (keysOf[n1] \intersect keysOf[n2]) # {} => n1 = n2`
safety [KeysInLeavesAreUnique]
  (isNode N1 ∧ isNode N2 ∧ nodeMem N1 leaves ∧ nodeMem N2 leaves ∧ FinSet.mem K (storedKeys keys N1) ∧ FinSet.mem K (storedKeys keys N2)) → N1 = N2

-- lemma module DescentGeneric
section
theorem descent_list_max {α : Type} (R : α → α → Prop) : ∀ (l : List α) (P : α → Prop),
    (∀ x, P x → x ∈ l) →
    (∀ x y z, P x → P y → P z → R x y → R y z → R x z) →
    (∀ x y, P x → P y → x ≠ y → R x y ∨ R y x) →
    (∃ x, P x) → ∃ m, P m ∧ ∀ y, P y → y ≠ m → R y m
  | [], P, hl, _, _, ⟨x, hx⟩ => absurd (hl x hx) (by simp)
  | a :: t, P, hl, htr, htot, hne => by
    classical
    by_cases h' : ∃ x, P x ∧ x ≠ a
    · obtain ⟨m, ⟨hPm, hma⟩, hm⟩ := descent_list_max R t (fun x => P x ∧ x ≠ a)
        (fun x hx => by
          have := hl x hx.1
          simp only [List.mem_cons] at this
          rcases this with h | h
          · exact absurd h hx.2
          · exact h)
        (fun x y z hx hy hz => htr x y z hx.1 hy.1 hz.1)
        (fun x y hx hy => htot x y hx.1 hy.1)
        h'
      by_cases hPa : P a
      · rcases htot a m hPa hPm (Ne.symm hma) with hr | hr
        · refine ⟨m, hPm, fun y hy hym => ?_⟩
          by_cases hya : y = a
          · rw [hya]; exact hr
          · exact hm y ⟨hy, hya⟩ hym
        · refine ⟨a, hPa, fun y hy hya => ?_⟩
          by_cases hym : y = m
          · rw [hym]; exact hr
          · exact htr y m a hy hPm hPa (hm y ⟨hy, hya⟩ hym) hr
      · exact ⟨m, hPm, fun y hy hym => hm y ⟨hy, fun h => hPa (h ▸ hy)⟩ hym⟩
    · obtain ⟨x, hx⟩ := hne
      have hxa : x = a := by
        by_contra hne'
        exact h' ⟨x, hx, hne'⟩
      exact ⟨a, hxa ▸ hx, fun y hy hya => absurd ⟨y, hy, hya⟩ h'⟩

theorem descent_int_enum {α : Type} (P : α → Prop) (idx : α → Int) (f : Int → α) (c : Int)
    (h : ∀ x, P x → 0 ≤ idx x ∧ idx x < c ∧ f (idx x) = x) :
    ∃ l : List α, ∀ x, P x → x ∈ l := by
  refine ⟨(List.range c.toNat).map (fun i : Nat => f (i : Int)), fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h x hx
  rw [List.mem_map]
  refine ⟨(idx x).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · show f ((idx x).toNat : Int) = x
    rw [Int.toNat_of_nonneg h0]; exact h2

theorem descent_fix_exists {α : Type} (isN leaf : α → Bool) (tgt : α → α) (ht : α → Nat)
    (hstep : ∀ n, isN n = true → leaf n = false → isN (tgt n) = true ∧ ht (tgt n) < ht n) :
    ∃ sol : α → α, ∀ n, isN n = true → sol n = if leaf n = true then n else sol (tgt n) := by
  let f : α → α := fun x => if isN x = true ∧ leaf x = false then tgt x else x
  have hfix : ∀ x, leaf x = true → f x = x := by
    intro x hx
    show (if isN x = true ∧ leaf x = false then tgt x else x) = x
    rw [if_neg (by simp [hx])]
  have hmove : ∀ x, isN x = true → leaf x = false → f x = tgt x := by
    intro x hx hl
    show (if isN x = true ∧ leaf x = false then tgt x else x) = tgt x
    rw [if_pos ⟨hx, hl⟩]
  have reach : ∀ k n, isN n = true → ht n ≤ k → leaf (f^[k] n) = true := by
    intro k
    induction k with
    | zero =>
      intro n hn hk
      cases hl : leaf n with
      | true => exact hl
      | false =>
        have := (hstep n hn hl).2
        omega
    | succ k ih =>
      intro n hn hk
      cases hl : leaf n with
      | true => rw [Function.iterate_fixed (hfix n hl)]; exact hl
      | false =>
        obtain ⟨h1, h2⟩ := hstep n hn hl
        rw [Function.iterate_succ_apply, hmove n hn hl]
        exact ih (tgt n) h1 (by omega)
  have stab : ∀ n, isN n = true → ∀ j, ht n ≤ j → f^[j] n = f^[ht n] n := by
    intro n hn j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed (hfix _ (reach (ht n) n hn (Nat.le_refl _))) d
  refine ⟨fun n => f^[ht n] n, fun n hn => ?_⟩
  cases hl : leaf n with
  | true =>
    rw [if_pos rfl]
    exact Function.iterate_fixed (hfix n hl) _
  | false =>
    rw [if_neg (by simp)]
    obtain ⟨h1, h2⟩ := hstep n hn hl
    show f^[ht n] n = f^[ht (tgt n)] (tgt n)
    have e : ht n = (ht n - 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply, hmove n hn hl]
    exact stab (tgt n) h1 _ (by omega)

theorem descent_fix_sound {α : Type} (isN leaf : α → Bool) (tgt : α → α) (ht : α → Nat) (Inv : α → Prop)
    (hstep : ∀ n, isN n = true → leaf n = false → isN (tgt n) = true ∧ ht (tgt n) < ht n)
    (hinv : ∀ n, isN n = true → leaf n = false → Inv n → Inv (tgt n))
    (g : α → α) (hg : ∀ n, isN n = true → g n = if leaf n = true then n else g (tgt n)) :
    ∀ n, isN n = true → Inv n → isN (g n) = true ∧ leaf (g n) = true ∧ Inv (g n) := by
  suffices H : ∀ k n, ht n ≤ k → isN n = true → Inv n →
      isN (g n) = true ∧ leaf (g n) = true ∧ Inv (g n) from
    fun n => H (ht n) n (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro n hk hn hi
    cases hl : leaf n with
    | true => rw [hg n hn, if_pos hl]; exact ⟨hn, hl, hi⟩
    | false =>
      have := (hstep n hn hl).2
      omega
  | succ k ih =>
    intro n hk hn hi
    cases hl : leaf n with
    | true => rw [hg n hn, if_pos hl]; exact ⟨hn, hl, hi⟩
    | false =>
      obtain ⟨h1, h2⟩ := hstep n hn hl
      rw [hg n hn, if_neg (by simp [hl])]
      exact ih (tgt n) (by omega) h1 (hinv n hn hl hi)
end

-- lemma module PivotCount
section
theorem Pivot_enum {K S : Type} [DecidableEq K] (mem : K → S → Bool) (card : S → Int)
    (keyAt : S → Int → K) (keyIndex : S → K → Int)
    (h_read : ∀ s k, mem k s = true → 0 ≤ keyIndex s k ∧ keyIndex s k < card s ∧ keyAt s (keyIndex s k) = k)
    (h_write : ∀ s i, 0 ≤ i → i < card s → mem (keyAt s i) s = true ∧ keyIndex s (keyAt s i) = i)
    (h_nat : ∀ s, 0 ≤ card s) (t : S) :
    ∃ A : Finset K, (∀ k, k ∈ A ↔ mem k t = true) ∧ (A.card : Int) = card t := by
  refine ⟨(Finset.range (card t).toNat).image (fun i : Nat => keyAt t (i : Int)), ?_, ?_⟩
  · intro k
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (h_write t i (by omega) (by omega)).1
    · intro hk
      obtain ⟨h0, h1, h2⟩ := h_read t k hk
      refine ⟨(keyIndex t k).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h0]; exact h2
  · rw [Finset.card_image_of_injOn]
    · simp only [Finset.card_range]
      have := h_nat t
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have e1 := (h_write t i (by omega) (by omega)).2
      have e2 := (h_write t j (by omega) (by omega)).2
      have hij' : keyAt t (i : Int) = keyAt t (j : Int) := hij
      rw [hij'] at e1
      omega

theorem Pivot_split_card {K : Type} [DecidableEq K] (lt : K → K → Bool) (isKey : K → Bool)
    (h_irr : ∀ x, isKey x = true → lt x x = false)
    (h_anti : ∀ x y, isKey x = true → isKey y = true → lt x y = true → lt y x = true → x = y)
    (h_total : ∀ x y, isKey x = true → isKey y = true → ¬ x = y → lt x y = true ∨ lt y x = true)
    (A : Finset K) (hA : ∀ k ∈ A, isKey k = true) (p : K) (hp : p ∈ A) :
    (A.filter (fun k => lt k p = true)).card + (A.filter (fun k => lt p k = true)).card + 1 = A.card := by
  have h1 : (A.filter (fun k => lt k p = true)).card + (A.filter (fun k => ¬ lt k p = true)).card = A.card := by
    first
    | exact Finset.card_filter_add_card_filter_not _
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
  have h2 : A.filter (fun k => ¬ lt k p = true) = insert p (A.filter (fun k => lt p k = true)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hlt⟩
      by_cases e : k = p
      · exact Or.inl e
      · rcases h_total k p (hA k hk) (hA p hp) e with h | h
        · exact absurd h hlt
        · exact Or.inr ⟨hk, h⟩
    · rintro (rfl | ⟨hk, h⟩)
      · refine ⟨hp, ?_⟩; rw [h_irr _ (hA _ hp)]; simp
      · refine ⟨hk, fun h' => ?_⟩
        have := h_anti k p (hA k hk) (hA p hp) h' h
        subst this
        rw [h_irr _ (hA _ hk)] at h; simp at h
  have h3 : p ∉ A.filter (fun k => lt p k = true) := by
    simp only [Finset.mem_filter, not_and]
    intro _; rw [h_irr _ (hA _ hp)]; simp
  have h4 : (insert p (A.filter (fun k => lt p k = true))).card = (A.filter (fun k => lt p k = true)).card + 1 := by
    first
    | exact Finset.card_insert_of_notMem h3
    | exact Finset.card_insert_of_not_mem h3
  rw [h2, h4] at h1
  omega

theorem Pivot_rank_exists {K : Type} [DecidableEq K] (lt : K → K → Bool) (isKey : K → Bool)
    (h_irr : ∀ x, isKey x = true → lt x x = false)
    (h_trans : ∀ x y z, isKey x = true → isKey y = true → isKey z = true →
      lt x y = true → lt y z = true → lt x z = true)
    (h_total : ∀ x y, isKey x = true → isKey y = true → ¬ x = y → lt x y = true ∨ lt y x = true)
    (A : Finset K) (hA : ∀ k ∈ A, isKey k = true) (m : Nat) (hm : m < A.card) :
    ∃ p ∈ A, (A.filter (fun k => lt k p = true)).card = m := by
  let r : K → Nat := fun x => (A.filter (fun k => lt k x = true)).card
  have hlt : ∀ x ∈ A, ∀ y ∈ A, lt x y = true → r x < r y := by
    intro x hx y hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_filter]; exact ⟨hx, hxy⟩
      · simp only [Finset.mem_filter, not_and]; intro _; rw [h_irr _ (hA _ hx)]; simp
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, h_trans k x y (hA _ hk.1) (hA _ hx) (hA _ hy) hk.2 hxy⟩
  have hinj : Set.InjOn r A := by
    intro x hx y hy hxy
    by_contra hne
    rcases h_total x y (hA _ hx) (hA _ hy) hne with h | h
    · have := hlt x hx y hy h; simp only [r] at hxy this; omega
    · have := hlt y hy x hx h; simp only [r] at hxy this; omega
  have hsub : A.image r ⊆ Finset.range A.card := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    simp only [Finset.mem_range, r]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨x, hx, ?_⟩
    simp only [Finset.mem_filter, not_and]; intro _; rw [h_irr _ (hA _ hx)]; simp
  have hcard : (A.image r).card = A.card := Finset.card_image_of_injOn hinj
  have heq : A.image r = Finset.range A.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hmem : m ∈ A.image r := by rw [heq]; simpa using hm
  simp only [Finset.mem_image] at hmem
  exact hmem

theorem Pivot_card_filter {K S : Type} [DecidableEq K] (mem : K → S → Bool) (card : S → Int)
    (keyAt : S → Int → K) (keyIndex : S → K → Int)
    (h_read : ∀ s k, mem k s = true → 0 ≤ keyIndex s k ∧ keyIndex s k < card s ∧ keyAt s (keyIndex s k) = k)
    (h_write : ∀ s i, 0 ≤ i → i < card s → mem (keyAt s i) s = true ∧ keyIndex s (keyAt s i) = i)
    (h_nat : ∀ s, 0 ≤ card s) (t : S) (A : Finset K) (P : K → Prop) [DecidablePred P]
    (hA : ∀ k, mem k t = true ↔ k ∈ A ∧ P k) :
    card t = ((A.filter P).card : Int) := by
  obtain ⟨B, hB, hcB⟩ := Pivot_enum mem card keyAt keyIndex h_read h_write h_nat t
  have : B = A.filter P := by
    ext k; rw [hB, hA, Finset.mem_filter]
  rw [← hcB, this]

theorem Pivot_exists {K S : Type} [DecidableEq K] (mem : K → S → Bool) (card : S → Int)
    (keyAt : S → Int → K) (keyIndex : S → K → Int) (below above : S → K → S)
    (lt : K → K → Bool) (isKey : K → Bool)
    (h_read : ∀ s k, mem k s = true → 0 ≤ keyIndex s k ∧ keyIndex s k < card s ∧ keyAt s (keyIndex s k) = k)
    (h_write : ∀ s i, 0 ≤ i → i < card s → mem (keyAt s i) s = true ∧ keyIndex s (keyAt s i) = i)
    (h_nat : ∀ s, 0 ≤ card s)
    (h_below : ∀ s p k, mem k (below s p) = true ↔ mem k s = true ∧ lt k p = true)
    (h_above : ∀ s p k, mem k (above s p) = true ↔ mem k s = true ∧ lt p k = true)
    (h_irr : ∀ x, isKey x = true → lt x x = false)
    (h_anti : ∀ x y, isKey x = true → isKey y = true → lt x y = true → lt y x = true → x = y)
    (h_trans : ∀ x y z, isKey x = true → isKey y = true → isKey z = true →
      lt x y = true → lt y z = true → lt x z = true)
    (h_total : ∀ x y, isKey x = true → isKey y = true → ¬ x = y → lt x y = true ∨ lt y x = true)
    (s : S) (hk : ∀ k, mem k s = true → isKey k = true) (hpos : 0 < card s) :
    ∃ p, mem p s = true ∧
      (card (below s p) = card (above s p) ∨ card (below s p) = card (above s p) + 1) := by
  obtain ⟨A, hA, hcA⟩ := Pivot_enum mem card keyAt keyIndex h_read h_write h_nat s
  have hAk : ∀ k ∈ A, isKey k = true := fun k h => hk k ((hA k).1 h)
  have hB : ∀ p, card (below s p) = ((A.filter (fun k => lt k p = true)).card : Int) := fun p =>
    Pivot_card_filter mem card keyAt keyIndex h_read h_write h_nat _ A _
      (fun k => by rw [h_below, hA])
  have hC : ∀ p, card (above s p) = ((A.filter (fun k => lt p k = true)).card : Int) := fun p =>
    Pivot_card_filter mem card keyAt keyIndex h_read h_write h_nat _ A _
      (fun k => by rw [h_above, hA])
  obtain ⟨p, hp, hr⟩ := Pivot_rank_exists lt isKey h_irr h_trans h_total A hAk (A.card / 2) (by omega)
  have hs := Pivot_split_card lt isKey h_irr h_anti h_total A hAk p hp
  refine ⟨p, (hA p).1 hp, ?_⟩
  rw [hB, hC]
  omega

theorem Pivot_has_below {K S : Type} [DecidableEq K] (mem : K → S → Bool) (card : S → Int)
    (keyAt : S → Int → K) (keyIndex : S → K → Int) (below above : S → K → S)
    (lt : K → K → Bool) (isKey : K → Bool)
    (h_read : ∀ s k, mem k s = true → 0 ≤ keyIndex s k ∧ keyIndex s k < card s ∧ keyAt s (keyIndex s k) = k)
    (h_write : ∀ s i, 0 ≤ i → i < card s → mem (keyAt s i) s = true ∧ keyIndex s (keyAt s i) = i)
    (h_nat : ∀ s, 0 ≤ card s)
    (h_below : ∀ s p k, mem k (below s p) = true ↔ mem k s = true ∧ lt k p = true)
    (h_above : ∀ s p k, mem k (above s p) = true ↔ mem k s = true ∧ lt p k = true)
    (h_irr : ∀ x, isKey x = true → lt x x = false)
    (h_anti : ∀ x y, isKey x = true → isKey y = true → lt x y = true → lt y x = true → x = y)
    (h_total : ∀ x y, isKey x = true → isKey y = true → ¬ x = y → lt x y = true ∨ lt y x = true)
    (s : S) (hk : ∀ k, mem k s = true → isKey k = true) (h2 : 2 ≤ card s)
    (p : K) (hp : mem p s = true)
    (hpiv : card (below s p) = card (above s p) ∨ card (below s p) = card (above s p) + 1) :
    ∃ q, mem q s = true ∧ lt q p = true := by
  obtain ⟨A, hA, hcA⟩ := Pivot_enum mem card keyAt keyIndex h_read h_write h_nat s
  have hAk : ∀ k ∈ A, isKey k = true := fun k h => hk k ((hA k).1 h)
  have hB : card (below s p) = ((A.filter (fun k => lt k p = true)).card : Int) :=
    Pivot_card_filter mem card keyAt keyIndex h_read h_write h_nat _ A _
      (fun k => by rw [h_below, hA])
  have hC : card (above s p) = ((A.filter (fun k => lt p k = true)).card : Int) :=
    Pivot_card_filter mem card keyAt keyIndex h_read h_write h_nat _ A _
      (fun k => by rw [h_above, hA])
  have hs := Pivot_split_card lt isKey h_irr h_anti h_total A hAk p ((hA p).2 hp)
  rw [hB, hC] at hpiv
  have hpos : 0 < (A.filter (fun k => lt k p = true)).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, hA] at hq
  exact ⟨q, hq⟩
end

-- The build's draft invariant
-- Draft invariant for v1 (target fields + ghost inRange, par, pkey, ht).

-- ===== Tree shape =====

-- Inner nodes have a node as last child (stronger than InnersMustHaveLast).
invariant [inner_last_node] isNode N ∧ ¬ nodeMem N leaves → isNode (storedNode last N)

-- Each key of an inner node points to a node.
invariant [inner_child_node] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) → isNode (storedChild children N K)

-- Leaves have no child pointers.
invariant [leaf_no_child] isNode N ∧ nodeMem N leaves ∧ isKey K → storedChild children N K = nilN

-- The root is nobody's child.
invariant [root_not_child] isNode N ∧ isKey K → storedChild children N K ≠ root
invariant [root_not_last] isNode N → storedNode last N ≠ root

-- Free non-root nodes are nobody's child.
invariant [free_not_child] isNode N ∧ isKey K ∧ isFree M ∧ M ≠ root → storedChild children N K ≠ M
invariant [free_not_last] isNode N ∧ isFree M ∧ M ≠ root → storedNode last N ≠ M

-- A leaf root means every other node is free.
invariant [leaf_root_rest_free] nodeMem root leaves ∧ isNode N ∧ N ≠ root → isFree N

-- The root has no stale child pointer (SplitRootInner leaves one in the old root only).
invariant [root_no_stale] isKey K ∧ isNode (storedChild children root K) → FinSet.mem K (storedKeys keys root)

-- Distinct keys of an inner node point to distinct children, none of them the last child.
invariant [child_injective] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K1 (storedKeys keys N) ∧ FinSet.mem K2 (storedKeys keys N) ∧ storedChild children N K1 = storedChild children N K2 → K1 = K2
invariant [child_not_last] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) → storedChild children N K ≠ storedNode last N

-- ===== Ghost parent =====

-- Every pointer to a node comes from its recorded parent (stale pointers included).
invariant [child_par] isNode N ∧ isKey K ∧ isNode (storedChild children N K) → par (storedChild children N K) = N
invariant [last_par] isNode N ∧ isNode (storedNode last N) → par (storedNode last N) = N
-- Every used non-root node has an inner parent that points to it, as last child or under pkey.
invariant [par_inner] isNode N ∧ ¬ isFree N ∧ N ≠ root → isNode (par N) ∧ ¬ nodeMem (par N) leaves
invariant [par_link] isNode N ∧ ¬ isFree N ∧ N ≠ root → (storedNode last (par N) = N ∨ (FinSet.mem (pkey N) (storedKeys keys (par N)) ∧ storedChild children (par N) (pkey N) = N))
invariant [child_pkey] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) → pkey (storedChild children N K) = K

-- ===== Ghost key ranges =====

invariant [range_key] inRange N K → isKey K
invariant [root_range] isKey K → inRange root K
invariant [keys_in_range] isNode N ∧ FinSet.mem K (storedKeys keys N) → inRange N K
invariant [free_no_range] isFree N ∧ N ≠ root → ¬ inRange N K
invariant [leaf_range_disjoint] isNode L1 ∧ isNode L2 ∧ nodeMem L1 leaves ∧ nodeMem L2 leaves ∧ inRange L1 K ∧ inRange L2 K → L1 = L2
-- The range of the child under key K is the part of the parent's range below K and at or above
-- every smaller key of the parent; the last child's range is at or above every key.
invariant [child_range_down] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) ∧ inRange N X ∧ klt X K ∧ (∀ J, FinSet.mem J (storedKeys keys N) → klt J K → ¬ klt X J) → inRange (storedChild children N K) X
invariant [last_range_down] isNode N ∧ ¬ nodeMem N leaves ∧ inRange N X ∧ (∀ J, FinSet.mem J (storedKeys keys N) → ¬ klt X J) → inRange (storedNode last N) X
invariant [child_range_sub] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) ∧ inRange (storedChild children N K) X → inRange N X
invariant [child_range_lt] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) ∧ inRange (storedChild children N K) X → klt X K
invariant [child_range_ge] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) ∧ FinSet.mem J (storedKeys keys N) ∧ klt J K ∧ inRange (storedChild children N K) X → ¬ klt X J
invariant [last_range_sub] isNode N ∧ ¬ nodeMem N leaves ∧ inRange (storedNode last N) X → inRange N X
invariant [last_range_ge] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem J (storedKeys keys N) ∧ inRange (storedNode last N) X → ¬ klt X J

-- ===== Ghost height =====

invariant [ht_nonneg] (0 : Int) ≤ ht N
invariant [child_ht] isNode N ∧ ¬ nodeMem N leaves ∧ FinSet.mem K (storedKeys keys N) → ht (storedChild children N K) < ht N
invariant [last_ht] isNode N ∧ ¬ nodeMem N leaves → ht (storedNode last N) < ht N

-- ===== Requests =====

invariant [get_args] pcState = StGetValue → argsShape = ArgsK ∧ isKey argKey
invariant [insert_args] (pcState = StFindLeafToAdd ∨ pcState = StWhichToSplit ∨ pcState = StAddToLeaf ∨ pcState = StSplitLeaf ∨ pcState = StSplitInner ∨ pcState = StSplitRootLeaf ∨ pcState = StSplitRootInner ∨ pcState = StUpdateLeaf) → argsShape = ArgsKV ∧ isKey argKey ∧ isVal argVal

-- ===== Insertion focus and split stack =====

invariant [focus_range] (pcState = StWhichToSplit ∨ pcState = StAddToLeaf ∨ pcState = StSplitLeaf ∨ pcState = StSplitRootLeaf ∨ pcState = StSplitRootInner) → isNode focus ∧ nodeMem focus leaves ∧ inRange focus argKey
invariant [split_top_full] (pcState = StWhichToSplit ∨ pcState = StSplitLeaf ∨ pcState = StSplitRootLeaf ∨ pcState = StSplitRootInner) → ¬ stackEmpty toSplit ∧ isNode (stackTop toSplit) ∧ FinSet.card (storedKeys keys (stackTop toSplit)) = (maxOcc : Int)
invariant [split_leaf_top_focus] (pcState = StWhichToSplit ∨ pcState = StSplitLeaf ∨ pcState = StSplitRootLeaf) ∧ nodeMem (stackTop toSplit) leaves → stackTop toSplit = focus
invariant [split_root_top] (pcState = StSplitRootLeaf ∨ pcState = StSplitRootInner) → stackTop toSplit = root
invariant [split_leaf_not_root] pcState = StSplitLeaf → stackTop toSplit ≠ root ∧ nodeMem (stackTop toSplit) leaves
invariant [split_root_leaf_is_leaf] pcState = StSplitRootLeaf → nodeMem root leaves
invariant [split_root_inner_is_inner] pcState = StSplitRootInner → ¬ nodeMem root leaves

-- ===== Theory facts (from the assumptions alone) =====

invariant [stack_push_mem] stackHas X (pushStack N S) ↔ (X = N ∨ stackHas X S)
derive [stack_push_mem] from []
invariant [stack_empty_mem] ¬ stackHas X emptyStack
derive [stack_empty_mem] from []

-- ===== Derived single-state facts (hand proofs) =====

-- The descent reaches a leaf whose range holds the key (induction on ht; finite max/closest).
invariant [descent_ok] isKey K → (isNode (findLeafFor leaves keys children last K root) ∧ nodeMem (findLeafFor leaves keys children last K root) leaves ∧ inRange (findLeafFor leaves keys children last K root) K)
derive [descent_ok] from [TypeOk, inner_last_node, inner_child_node, root_range, child_range_down, last_range_down, ht_nonneg, child_ht, last_ht]

-- The split pivot (a median, card = maxOcc >= 2) is a key of the node with a smaller key below it.
invariant [pivot_ok] (pcState = StSplitLeaf ∨ pcState = StSplitRootLeaf ∨ pcState = StSplitRootInner) → (FinSet.mem (chooseKey (pivotCandidates (storedKeys keys (stackTop toSplit)))) (storedKeys keys (stackTop toSplit)) ∧ ∃ q, FinSet.mem q (storedKeys keys (stackTop toSplit)) ∧ klt q (chooseKey (pivotCandidates (storedKeys keys (stackTop toSplit)))))
derive [pivot_ok] from [TypeOk, split_top_full]

-- Safety clauses that follow from the range facts in one state.
derive [KeysInLeavesAreUnique] from [keys_in_range, leaf_range_disjoint]
derive [KeyOrderPreserved] from [TypeOk, inner_child_node, keys_in_range, child_range_lt]
derive [InnersMustHaveLast] from [inner_last_node]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem stack_push_mem_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@stack_push_mem ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  have hm : ∀ (n : node) (s : nodeStack), th.stackHas n s = true ↔ ∃ i < th.stackLength s, th.stackAt s i = n := by grind
  have hl : ∀ (n : node) (s : nodeStack), th.stackLength (th.pushStack n s) = th.stackLength s + 1 := by grind
  have ht : ∀ (n : node) (s : nodeStack), th.stackAt (th.pushStack n s) 0 = n := by grind
  have htl : ∀ (n : node) (s : nodeStack), ∀ i < th.stackLength s, th.stackAt (th.pushStack n s) (i + 1) = th.stackAt s i := by grind
  rw [hm, hm]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [hl] at hi
    cases i with
    | zero => left; rw [← he, ht]
    | succ j =>
      right
      have hj : j < th.stackLength S := by omega
      exact ⟨j, hj, by rw [← htl N S j hj]; exact he⟩
  · rintro (h | ⟨i, hi, he⟩)
    · exact ⟨0, by rw [hl]; omega, by rw [ht, h]⟩
    · exact ⟨i + 1, by rw [hl]; omega, by rw [htl N S i hi]; exact he⟩

@[veil]
theorem stack_empty_mem_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@stack_empty_mem ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  have hm : ∀ (n : node) (s : nodeStack), th.stackHas n s = true ↔ ∃ i < th.stackLength s, th.stackAt s i = n := by grind
  have hl : th.stackLength th.emptyStack = 0 := by grind
  cases h : th.stackHas X th.emptyStack
  · rfl
  · exfalso
    obtain ⟨i, hi, _⟩ := (hm _ _).1 h
    omega

@[veil]
theorem InnersMustHaveLast_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@inner_last_node ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
            key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
            keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
            valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
            routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
            stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@InnersMustHaveLast ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
            key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
            keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
            valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
            routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
            stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [inner_last_node]
  have hn : th.isNode th.nilN = false := by grind
  intro hN hl he
  have := h_inner_last_node N (by simp_all)
  simp_all

@[veil]
theorem KeyOrderPreserved_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@TypeOk ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
            key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
            keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
            valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
            routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
            stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@inner_child_node ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
              key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
              keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
              valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
              routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
              stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
              argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@keys_in_range ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
                key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
                keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
                valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
                routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT
                stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq
                argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@child_range_lt ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                  key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited
                  keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited
                  valueTable valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited
                  routeTable routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited
                  stateT stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT
                  argsT_dec_eq argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@KeyOrderPreserved ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                  key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited
                  keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited
                  valueTable valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited
                  routeTable routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited
                  stateT stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT
                  argsT_dec_eq argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [TypeOk, inner_child_node, keys_in_range, child_range_lt]
  have hcr : ∀ a n k, th.childRead a n k = if th.isNode n = true ∧ th.isKey k = true then th.storedChild a n k else th.outsideChild a n k := by grind
  have hkr : ∀ a n k, th.keyMember a n k = true ↔ (if th.isNode n = true then FinSet.mem k (th.storedKeys a n) = true else th.outsideKeyMem a n k = true) := by grind
  intro hN hl hK hm
  have hKk : th.isKey K = true := h_TypeOk.2.1 N K hN hK
  have hc : th.childRead st.children N K = th.storedChild st.children N K := by
    rw [hcr]; simp [hN, hKk]
  have hcn := h_inner_child_node N K hN hl hK
  rw [hc] at hm
  have := (hkr _ _ _).1 hm
  rw [if_pos hcn] at this
  exact h_child_range_lt N K KC hN hl hK (h_keys_in_range _ _ hcn this)

@[veil]
theorem pivot_ok_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@TypeOk ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
            key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
            keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
            valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
            routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
            stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@split_top_full ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
              key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
              keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
              valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
              routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
              stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
              argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@pivot_ok ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
              key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
              keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
              valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
              routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
              stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
              argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [TypeOk, split_top_full]
  classical
  intro hpc
  obtain ⟨-, hTk, -⟩ := h_TypeOk
  obtain ⟨-, hnode, hcard⟩ := h_split_top_full (Or.inr hpc)
  obtain ⟨-, -, -, -, -, h_nat, h_read, h_write, h_below, h_above, -, -, -, h_piv, h_choice, h_irr, h_anti, h_trans, h_total, -, h_max, -⟩ := has
  have hk : ∀ k, FinSet.mem k (th.storedKeys st.keys (th.stackTop st.toSplit)) = true → th.isKey k = true :=
    fun k h => hTk _ k hnode h
  have h2 : 2 ≤ FinSet.card (th.storedKeys st.keys (th.stackTop st.toSplit)) := by rw [hcard]; omega
  obtain ⟨p0, hp0, hpiv0⟩ := Pivot_exists FinSet.mem FinSet.card th.keyAt th.keyIndex th.keysBelow th.keysAbove th.klt th.isKey h_read h_write h_nat h_below h_above h_irr h_anti h_trans h_total _ hk (by omega)
  have hc := h_choice _ p0 ((h_piv _ p0).2 ⟨hp0, hpiv0⟩)
  have hc2 := (h_piv _ _).1 hc
  exact ⟨hc2.1, Pivot_has_below FinSet.mem FinSet.card th.keyAt th.keyIndex th.keysBelow th.keysAbove th.klt th.isKey h_read h_write h_nat h_below h_above h_irr h_anti h_total _ hk h2 _ hc2.1 hc2.2⟩

@[veil]
theorem descent_ok_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
          key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
          keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
          valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
          routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
          stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
          argsT_Enum ρ_sub th) →
        (@TypeOk ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
            key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
            keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
            valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
            routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
            stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@inner_last_node ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
              key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
              keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
              valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
              routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
              stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
              argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@inner_child_node ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited
                keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
                valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
                routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT
                stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq
                argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@root_range ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
                  key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
                  keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
                  valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
                  routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT
                  stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq
                  argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@child_range_down ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                    key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited
                    keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited
                    valueTable valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited
                    routeTable routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited
                    stateT stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT
                    argsT_dec_eq argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@last_range_down ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                      key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq
                      val_inhabited keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq
                      childTable_inhabited valueTable valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq
                      nodeTable_inhabited routeTable routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq
                      nodeStack_inhabited stateT stateT_dec_eq stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited
                      opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@ht_nonneg ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                        key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq
                        val_inhabited keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq
                        childTable_inhabited valueTable valueTable_dec_eq valueTable_inhabited nodeTable
                        nodeTable_dec_eq nodeTable_inhabited routeTable routeTable_dec_eq routeTable_inhabited nodeStack
                        nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq stateT_inhabited stateT_Enum opT
                        opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@child_ht ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                          key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq
                          val_inhabited keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq
                          childTable_inhabited valueTable valueTable_dec_eq valueTable_inhabited nodeTable
                          nodeTable_dec_eq nodeTable_inhabited routeTable routeTable_dec_eq routeTable_inhabited
                          nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq stateT_inhabited
                          stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
                          argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@last_ht ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                            key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq
                            val_inhabited keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq
                            childTable_inhabited valueTable valueTable_dec_eq valueTable_inhabited nodeTable
                            nodeTable_dec_eq nodeTable_inhabited routeTable routeTable_dec_eq routeTable_inhabited
                            nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq stateT_inhabited
                            stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
                            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@descent_ok ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key
                            key_dec_eq key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq
                            val_inhabited keyTable keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq
                            childTable_inhabited valueTable valueTable_dec_eq valueTable_inhabited nodeTable
                            nodeTable_dec_eq nodeTable_inhabited routeTable routeTable_dec_eq routeTable_inhabited
                            nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq stateT_inhabited
                            stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited
                            argsT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hK
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68⟩ := has
  clear a3 a4 a5 a6 a8 a9 a10 a11 a14 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a56 a57 a59 a60 a65 a67 a68
  have hmax : ∀ (s : keySet), (∀ k, FinSet.mem k s = true → th.isKey k = true) →
      (∃ x, FinSet.mem x s = true) →
      ∃ m, FinSet.mem m s = true ∧ ∀ y, FinSet.mem y s = true → y ≠ m → th.klt y m = true := by
    intro s hs hne
    obtain ⟨l, hl⟩ := descent_int_enum (fun x => FinSet.mem x s = true) (th.keyIndex s) (th.keyAt s)
      (FinSet.card s) (fun x hx => a7 s x hx)
    exact descent_list_max (fun x y => th.klt x y = true) l _ hl
      (fun x y z hx hy hz => a18 x y z (hs x hx) (hs y hy) (hs z hz))
      (fun x y hx hy => a19 x y (hs x hx) (hs y hy)) hne
  have hmin : ∀ (s : keySet) (q : key), (∀ k, FinSet.mem k s = true → th.isKey k = true) →
      (∃ y, FinSet.mem y s = true ∧ th.klt q y = true) →
      ∃ c, FinSet.mem c s = true ∧ th.klt q c = true ∧
        ∀ x, FinSet.mem x s = true → ¬ x = c → th.klt q x = true → th.klt x c = false := by
    intro s q hs hne
    obtain ⟨l, hl⟩ := descent_int_enum (fun x => FinSet.mem x s = true ∧ th.klt q x = true)
      (th.keyIndex s) (th.keyAt s) (FinSet.card s) (fun x hx => a7 s x hx.1)
    obtain ⟨c, ⟨hc, hqc⟩, hcmin⟩ := descent_list_max (fun x y => th.klt y x = true) l _ hl
      (fun x y z hx hy hz hxy hyz => a18 z y x (hs z hz.1) (hs y hy.1) (hs x hx.1) hyz hxy)
      (fun x y hx hy hxy => (a19 x y (hs x hx.1) (hs y hy.1) hxy).symm) hne
    refine ⟨c, hc, hqc, fun x hx hxc hqx => ?_⟩
    have h1 := hcmin x ⟨hx, hqx⟩ hxc
    cases h : th.klt x c
    · rfl
    · exact absurd (a17 x c (hs x hx) (hs c hc) h h1) hxc
  obtain ⟨route, hroute⟩ : ∃ r, r = th.routeFor st.leaves st.keys st.children st.last K := ⟨_, rfl⟩
  have hRL : ∀ n, th.isNode n = true → th.routeLeaf route n = th.nodeMem n st.leaves := by
    intro n hn; rw [hroute]; exact a61 _ _ _ _ _ n hn
  have hstep : ∀ n, th.isNode n = true → th.nodeMem n st.leaves = false →
      th.isNode (th.routeTarget route n) = true ∧
      (st.ht (th.routeTarget route n)).toNat < (st.ht n).toNat ∧
      (st.inRange n K = true → st.inRange (th.routeTarget route n) K = true) := by
    intro n hn hl
    have hs : ∀ k, FinSet.mem k (th.storedKeys st.keys n) = true → th.isKey k = true :=
      fun k hk => h_TypeOk.2.1 n k hn hk
    rw [hroute, a62 _ _ _ _ _ n hn hl]
    by_cases hemp : th.storedKeys st.keys n = FinSet.empty
    · rw [if_pos (Or.inl hemp)]
      refine ⟨h_inner_last_node n hn hl, ?_, fun hr => h_last_range_down n K hn hl hr (fun J hJ => ?_)⟩
      · have := h_last_ht n hn hl
        have := h_ht_nonneg (th.storedNode st.last n)
        omega
      · rw [hemp, a2] at hJ
        exact absurd hJ (by simp)
    · have hne : ∃ x, FinSet.mem x (th.storedKeys st.keys n) = true := by
        refine Classical.byContradiction fun hc => hemp (a1 _ _ fun k => ?_)
        rw [a2]
        cases h : FinSet.mem k (th.storedKeys st.keys n)
        · rfl
        · exact absurd ⟨k, h⟩ hc
      obtain ⟨m0, hm0, hm0max⟩ := hmax _ hs hne
      have hmc := a15 _ m0 ((a12 _ m0).2 ⟨hm0, hm0max⟩)
      obtain ⟨hm, hmmax⟩ := (a12 _ _).1 hmc
      have hmK := hs _ hm
      by_cases hge : th.klt K (th.chooseKey (th.maxCandidates (th.storedKeys st.keys n))) = true
      · rw [if_neg (fun h => h.elim hemp (fun h' => by rw [if_pos ⟨hK, hmK⟩] at h'; exact h' hge))]
        obtain ⟨c0, hc0, hqc0, hc0min⟩ := hmin _ K hs ⟨_, hm, hge⟩
        have hcc := a15 _ c0 ((a13 _ K c0).2 ⟨hc0, hqc0, hc0min⟩)
        obtain ⟨hc, hKc, hcmin⟩ := (a13 _ _ _).1 hcc
        rw [a55, if_pos ⟨hn, hs _ hc⟩]
        refine ⟨h_inner_child_node n _ hn hl hc, ?_,
          fun hr => h_child_range_down n _ K hn hl hc hr hKc (fun J hJ hJc => ?_)⟩
        · have := h_child_ht n _ hn hl hc
          have := h_ht_nonneg (th.storedChild st.children n
            (th.chooseKey (th.closestCandidates (th.storedKeys st.keys n) K)))
          omega
        · cases h : th.klt K J
          · rfl
          · exfalso
            have hJne : ¬ J = th.chooseKey (th.closestCandidates (th.storedKeys st.keys n) K) := by
              intro e
              rw [e, a16 _ (hs _ hc)] at hJc
              exact absurd hJc (by simp)
            have := hcmin J hJ hJne h
            rw [this] at hJc
            exact absurd hJc (by simp)
      · rw [if_pos (Or.inr (by rw [if_pos ⟨hK, hmK⟩]; exact hge))]
        refine ⟨h_inner_last_node n hn hl, ?_, fun hr => h_last_range_down n K hn hl hr (fun J hJ => ?_)⟩
        · have := h_last_ht n hn hl
          have := h_ht_nonneg (th.storedNode st.last n)
          omega
        · cases h : th.klt K J
          · rfl
          · exfalso
            by_cases hJm : J = th.chooseKey (th.maxCandidates (th.storedKeys st.keys n))
            · rw [hJm] at h; exact hge h
            · exact hge (a18 _ _ _ hK (hs J hJ) hmK h (hmmax J hJ hJm))
  have hstep' : ∀ n, th.isNode n = true → th.routeLeaf route n = false →
      th.isNode (th.routeTarget route n) = true ∧
      (fun n => (st.ht n).toNat) (th.routeTarget route n) < (fun n => (st.ht n).toNat) n := by
    intro n hn hl
    have h := hstep n hn (by rw [← hRL n hn]; exact hl)
    exact ⟨h.1, h.2.1⟩
  obtain ⟨sol, hsol⟩ := descent_fix_exists th.isNode (th.routeLeaf route) (th.routeTarget route)
    (fun n => (st.ht n).toNat) hstep'
  obtain ⟨t, htab⟩ := a38 ⟨sol⟩
  have htab' : ∀ n, th.isNode n = true → th.storedNode t n = sol n := fun n hn => htab n hn
  have hex := a64 route t (by
    intro n hn
    rw [htab' n hn, hsol n hn]
    by_cases hl : th.routeLeaf route n = true
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
      have h := hstep' n hn (by simpa using hl)
      rw [a58, if_pos h.1, htab' _ h.1])
  have hch := a63 route hex
  have hg : ∀ n, th.isNode n = true → th.storedNode (th.chosenDescent route) n =
      if th.routeLeaf route n = true then n
      else th.storedNode (th.chosenDescent route) (th.routeTarget route n) := by
    intro n hn
    rw [hch n hn]
    by_cases hl : th.routeLeaf route n = true
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl]
      have h := hstep' n hn (by simpa using hl)
      rw [a58, if_pos h.1]
  have hsound := descent_fix_sound th.isNode (th.routeLeaf route) (th.routeTarget route)
    (fun n => (st.ht n).toNat) (fun n => st.inRange n K = true) hstep'
    (fun n hn hl hi => (hstep n hn (by rw [← hRL n hn]; exact hl)).2.2 hi)
    (fun n => th.storedNode (th.chosenDescent route) n) hg st.root h_TypeOk.1 (h_root_range K hK)
  obtain ⟨h1, h2, h3⟩ := hsound
  rw [a66, ← hroute, if_pos hex, a58, if_pos h_TypeOk.1]
  refine ⟨h1, ?_, h3⟩
  rw [← hRL _ h1]
  exact h2

@[veil]
theorem SplitRootInner_child_range_down (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ]
    [SplitRootLeaf_dec_0 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_0 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [SplitRootLeaf_dec_1 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_1 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [SplitRootInner_dec_2 :
      veil_delta%
        @Btree_v1.SplitRootInner._veil_dec_type_2 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ keySets χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SplitRootInner.ext ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub SplitRootLeaf_dec_0 SplitRootLeaf_dec_1 SplitRootInner_dec_2)
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@child_range_down ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [TypeOk, child_range_down, free_not_child, root_not_child, split_root_top, split_root_inner_is_inner, split_top_full, pivot_ok, free_no_range, range_key]
  obtain ⟨-,hemp,hins,-,-,-,-,-,hbelow,habove,-,-,-,-,-,hirr,hanti,htrans,htot,-,-,-,-,-,-,-,-,hrem,-,hchoice,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hku,-,-,-,hcr,-,-,-,-,hsplit,-⟩ := has
  obtain ⟨-, hkeyk, -⟩ := h_TypeOk
  intro hpc a b hab ha1 ha2 ha3 hb1 hb2 hb3 fr hfr sel hsel N K X hN hNl hK hR hlt hJ
  have hroot := h_split_root_top (Or.inr hpc)
  have hnl := h_split_root_inner_is_inner hpc
  obtain ⟨-, hn1, -⟩ := h_split_top_full (Or.inr (Or.inr (Or.inr hpc)))
  have hpiv := h_pivot_ok (Or.inr (Or.inr hpc))
  simp only [if_pos hn1] at hsel hK hR hJ ⊢
  rw [← hroot] at h_root_not_child h_free_not_child h_free_no_range hnl
  have hn2fr := hchoice fr a ((hfr a).2 ⟨ha1, ha2, ha3⟩)
  obtain ⟨hn2n, hn2l, hn2k⟩ := (hfr _).1 hn2fr
  have hm : ∃ m, th.nodeMem m (th.removeNode fr (th.chooseNode fr)) = true := by
    by_cases h : a = th.chooseNode fr
    · exact ⟨b, (hrem _ _ _).2 ⟨(hfr b).2 ⟨hb1,hb2,hb3⟩, fun e => hab (h.trans e.symm)⟩⟩
    · exact ⟨a, (hrem _ _ _).2 ⟨(hfr a).2 ⟨ha1,ha2,ha3⟩, h⟩⟩
  obtain ⟨m, hm⟩ := hm
  have hnrr := hchoice _ m hm
  obtain ⟨hnrfr, hnr2⟩ := (hrem _ _ _).1 hnrr
  obtain ⟨hnrn, hnrl, hnrk⟩ := (hfr _).1 hnrfr
  have hp := hpiv.1
  clear hm hn2fr hnrr hnrfr hpiv hab hfr hb1 hb2 hb3 ha1 ha2 ha3
  generalize th.chooseNode fr = n2 at *
  generalize th.chooseNode (th.removeNode fr n2) = nr at *
  generalize th.chooseKey (th.pivotCandidates (th.storedKeys st.keys (th.stackTop st.toSplit))) = p at *
  generalize th.stackTop st.toSplit = n1 at *
  have hn12 : ¬ n1 = n2 := by
    intro e
    have h := hnl
    rw [e, hn2l] at h
    exact absurd h (by decide)
  have hn1r : ¬ n1 = nr := by
    intro e
    have h := hnl
    rw [e, hnrl] at h
    exact absurd h (by decide)
  generalize hlo : th.keysBelow (th.storedKeys st.keys n1) p = lo at *
  generalize hup : th.keysAbove (th.storedKeys st.keys n1) p = up at *
  have hlo' : ∀ k, FinSet.mem k lo = true ↔ FinSet.mem k (th.storedKeys st.keys n1) = true ∧ th.klt k p = true := by
    intro k; rw [← hlo]; exact hbelow _ _ _
  have hup' : ∀ k, FinSet.mem k up = true ↔ FinSet.mem k (th.storedKeys st.keys n1) = true ∧ th.klt p k = true := by
    intro k; rw [← hup]; exact habove _ _ _
  have hKey : ∀ K', FinSet.mem K' (th.storedKeys st.keys n1) = true → th.isKey K' = true := fun K' h => hkeyk n1 K' hn1 h
  have hpk := hKey p hp
  have hcne : ∀ M K', th.isNode M = true → th.isKey K' = true →
      ¬ th.storedChild st.children M K' = nr ∧ ¬ th.storedChild st.children M K' = n1 ∧ ¬ th.storedChild st.children M K' = n2 :=
    fun M K' hM hK' => ⟨h_free_not_child M K' nr hM hK' hnrn hnrl hnrk (fun e => hn1r e.symm),
      h_root_not_child M K' hM hK', h_free_not_child M K' n2 hM hK' hn2n hn2l hn2k (fun e => hn12 e.symm)⟩
  rw [hku _ _ _ _ hN, hku _ _ _ _ hN, hku _ _ _ _ hN] at hK hJ
  by_cases h2 : N = n2
  · -- upper half
    rw [if_pos h2] at hK hJ
    obtain ⟨hKkn, hpK⟩ := (hup' K).1 hK
    have hKk := hKey K hKkn
    have hX : st.inRange n1 X = true ∧ th.klt X p = false := by
      rw [if_neg (fun e => hnr2 (e.symm.trans h2)), if_neg (fun e => hn12 (e.symm.trans h2)), if_pos h2] at hR
      exact hR
    have hc : th.storedChild (th.splitChildren st.children n1 n2 nr p lo up sel) N K = th.storedChild st.children n1 K := by
      rw [hsplit _ _ _ _ _ _ _ _ N K hN hKk, if_neg (fun e => hnr2 (e.1.symm.trans h2)), if_neg (fun e => hn12 (e.1.symm.trans h2)), if_pos (Or.inr ⟨h2, hK⟩), hcr, if_pos ⟨hn1, hKk⟩]
    have hne := hcne n1 K hn1 hKk
    rw [hc, if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2]
    refine h_child_range_down n1 K X hn1 hnl hKkn hX.1 hlt ?_
    intro J hJm hJK
    have hJk := hKey J hJm
    have hXk := h_range_key _ _ hX.1
    by_cases hJp : J = p
    · rw [hJp]; exact hX.2
    · rcases htot J p hJk hpk hJp with h1 | h1
      · by_contra hne2
        have hxj : th.klt X J = true := by simpa using hne2
        have h3 := htrans X J p hXk hJk hpk hxj h1
        rw [hX.2] at h3
        exact absurd h3 (by decide)
      · exact hJ J ((hup' J).2 ⟨hJm, h1⟩) hJK
  · rw [if_neg h2] at hK hJ
    by_cases h1 : N = n1
    · -- lower half
      rw [if_pos h1] at hK hJ
      obtain ⟨hKkn, hKp⟩ := (hlo' K).1 hK
      have hKk := hKey K hKkn
      have hX : st.inRange n1 X = true := by
        rw [if_neg (fun e => hn1r (h1.symm.trans e)), if_pos h1] at hR
        exact hR.1
      have hnup : ¬ FinSet.mem K up = true := by
        intro hm
        have h5 := ((hup' K).1 hm).2
        have e := hanti p K hpk hKk h5 hKp
        rw [← e] at hKp
        rw [hirr p hpk] at hKp
        exact absurd hKp (by decide)
      have hc : th.storedChild (th.splitChildren st.children n1 n2 nr p lo up sel) N K = th.storedChild st.children n1 K := by
        rw [hsplit _ _ _ _ _ _ _ _ N K hN hKk, if_neg (fun e => hn1r (h1.symm.trans e.1)), if_neg (fun e => hnup e.2), if_pos (Or.inl ⟨h1, hK⟩), hcr, if_pos ⟨hn1, hKk⟩]
      have hne := hcne n1 K hn1 hKk
      rw [hc, if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2]
      refine h_child_range_down n1 K X hn1 hnl hKkn hX hlt ?_
      intro J hJm hJK
      have hJk := hKey J hJm
      have h6 := htrans J K p hJk hKk hpk hJK hKp
      exact hJ J ((hlo' J).2 ⟨hJm, h6⟩) hJK
    · rw [if_neg h1] at hK hJ
      by_cases h0 : N = nr
      · rw [if_pos h0] at hK hJ
        rw [if_pos h0] at hR
        have hKp : K = p := by
          rcases (hins _ _ _).1 hK with h | h
          · exact h
          · rw [hemp K] at h; exact absurd h (by decide)
        rw [hKp] at hlt
        have hc : th.storedChild (th.splitChildren st.children n1 n2 nr p lo up sel) N K = n1 := by
          rw [hsplit _ _ _ _ _ _ _ _ N K hN (hKp ▸ hpk), if_pos ⟨h0, hKp⟩]
        rw [hc, if_neg hn1r, if_pos rfl]
        exact ⟨hR, hlt⟩
      · rw [if_neg h0] at hK hJ
        rw [if_neg h0, if_neg h1, if_neg h2] at hR
        have hNl' : th.nodeMem N st.leaves = false := by
          by_contra hc
          have hc' : th.nodeMem N st.leaves = true := by simpa using hc
          have h7 : th.nodeMem N (th.removeNode (th.removeNode st.leaves nr) n2) = true :=
            (hrem _ _ _).2 ⟨(hrem _ _ _).2 ⟨hc', h0⟩, h2⟩
          rw [h7] at hNl
          exact absurd hNl (by decide)
        have hKk := hkeyk N K hN hK
        have hc : th.storedChild (th.splitChildren st.children n1 n2 nr p lo up sel) N K = th.storedChild st.children N K := by
          rw [hsplit _ _ _ _ _ _ _ _ N K hN hKk, if_neg (fun e => h0 e.1), if_neg (fun e => h1 e.1), if_neg (by rintro (e | e); exact h1 e.1; exact h2 e.1)]
        have hne := hcne N K hN hKk
        rw [hc, if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2]
        exact h_child_range_down N K X hN hNl' hK hR hlt hJ

@[veil]
theorem SplitLeaf_child_range_down (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ]
    [SplitLeaf_dec_0 :
      veil_delta%
        @Btree_v1.SplitLeaf._veil_dec_type_0 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [SplitRootLeaf_dec_1 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_1 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [WhichToSplit_dec_0 :
      veil_delta%
        @Btree_v1.WhichToSplit._veil_dec_type_0 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep]
    [SplitLeaf_dec_3 :
      veil_delta%
        @Btree_v1.SplitLeaf._veil_dec_type_3 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ keySets χ_rep]
    [SplitRootLeaf_dec_2 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_2 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ keySets χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SplitLeaf.ext ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub SplitLeaf_dec_0 SplitRootLeaf_dec_1 WhichToSplit_dec_0 SplitLeaf_dec_3
        SplitRootLeaf_dec_2)
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@child_range_down ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,a49,a50,a51,a52,a53,a54,a55,a56,a57,a58,_⟩ := has
  intro hpc x hxn hxl hxe freeNodes hfree parents hpar pkc hpkc selected hsel
  set n1 := th.stackTop st.toSplit with hn1
  set P := th.chooseNode parents with hP
  set n2 := th.chooseNode freeNodes with hn2
  have htop := h_split_top_full (Or.inr (Or.inl hpc))
  have hnr := h_split_leaf_not_root hpc
  have hpiv := h_pivot_ok (Or.inl hpc)
  obtain ⟨_, hn1n, _⟩ := htop
  simp only [hn1n, ↓reduceIte]
  set p := th.chooseKey (th.pivotCandidates (th.storedKeys st.keys n1)) with hp
  obtain ⟨hpk1, q, hq1, hqp⟩ := hpiv
  obtain ⟨hn1root, hn1leaf⟩ := hnr
  set keys' := th.putKeys (th.putKeys (th.putKeys st.keys P (FinSet.insert p (th.storedKeys st.keys P))) n1 (th.keysBelow (th.storedKeys st.keys n1) p)) n2 (th.keysAtLeast (th.storedKeys st.keys n1) p) with hk'
  have hkey : ∀ J n, th.isNode n = true → FinSet.mem J (th.storedKeys st.keys n) = true → th.isKey J = true := fun J n hn hJ => h_TypeOk.2.1 n J hn hJ
  have hpkey : th.isKey p = true := hkey p n1 hn1n hpk1
  have hqkey : th.isKey q = true := hkey q n1 hn1n hq1
  have hnf1 : ¬ th.storedKeys st.keys n1 = FinSet.empty := by
    intro he
    rw [he, a2] at hpk1
    exact absurd hpk1 (by simp)
  have hnf : th.isNode n1 = true → th.nodeMem n1 st.leaves = true → ¬ th.storedKeys st.keys n1 = FinSet.empty := fun _ _ => hnf1
  have hpi := h_par_inner n1 hn1n hnf hn1root
  have hpl := h_par_link n1 hn1n hnf hn1root
  obtain ⟨hpin, hpil⟩ := hpi
  have hPmem : th.nodeMem P parents = true := by
    apply a30 parents (st.par n1)
    rw [hpar]
    refine ⟨hpin, ?_⟩
    rcases hpl with h | ⟨hm, hc⟩
    · exact Or.inr h
    · exact Or.inl ⟨st.pkey n1, hkey _ _ hpin hm, hc⟩
  obtain ⟨hPn, hPpar0⟩ := (hpar P).1 hPmem
  have hPpar : st.par n1 = P := by
    rcases hPpar0 with ⟨k, hk, hc⟩ | hl
    · have := h_child_par P k hPn hk (by rw [hc]; exact hn1n)
      rw [hc] at this; exact this
    · have := h_last_par P hPn (by rw [hl]; exact hn1n)
      rw [hl] at this; exact this
  rw [hPpar] at hpil hpl
  have hPl : th.nodeMem P st.leaves = false := hpil
  have hn2mem : th.nodeMem n2 freeNodes = true := a30 freeNodes x ((hfree x).2 ⟨hxn, hxl, hxe⟩)
  obtain ⟨hn2n, hn2l, hn2e⟩ := (hfree n2).1 hn2mem
  have hn21 : n2 ≠ n1 := by
    intro h
    rw [h] at hn2e
    exact hnf1 hn2e
  have hn2P : n2 ≠ P := by
    intro h
    rw [h] at hn2l
    rw [hn2l] at hPl
    exact absurd hPl (by simp)
  have hn2root : n2 ≠ st.root := by
    intro h
    rw [h] at hn2l
    exact hnf1 (h_leaf_root_rest_free n1 hn2l hn1n hn1root).2.2
  have hfc : ∀ N K, th.isNode N = true → th.isKey K = true → th.storedChild st.children N K ≠ n2 :=
    fun N K hN hK => h_free_not_child N K n2 hN hK hn2n hn2l hn2e hn2root
  have hn1r : ∀ K, FinSet.mem K (th.storedKeys st.keys n1) = true → st.inRange n1 K = true :=
    fun K hK => h_keys_in_range n1 K hn1n hK
  have hPn1 : P ≠ n1 := by
    intro h
    rw [h] at hPl
    rw [hn1leaf] at hPl
    exact absurd hPl (by simp)
  have hshape : ∀ N K, th.isNode N = true → th.nodeMem N (th.insertNode st.leaves n2) = false →
      FinSet.mem K (th.storedKeys keys' N) = true →
      th.nodeMem N st.leaves = false ∧ N ≠ n1 ∧ N ≠ n2 ∧ th.isKey K = true ∧
      (N = P → (K = p ∨ FinSet.mem K (th.storedKeys st.keys P) = true)) ∧
      (N ≠ P → FinSet.mem K (th.storedKeys st.keys N) = true) := by
    intro N K hN hNl hK
    have hl : th.nodeMem N st.leaves = false := by
      by_contra hc
      have hc' : th.nodeMem N st.leaves = true := by simpa using hc
      have := (a27 st.leaves n2 N).2 (Or.inl hc')
      rw [hNl] at this; exact absurd this (by simp)
    have h2 : N ≠ n2 := by
      intro hc
      have := (a27 st.leaves n2 N).2 (Or.inr hc)
      rw [hNl] at this; exact absurd this (by simp)
    have h1 : N ≠ n1 := by
      intro hc; rw [hc] at hl; rw [hn1leaf] at hl; exact absurd hl (by simp)
    rw [hk', a51 _ _ _ _ hN, if_neg h2, a51 _ _ _ _ hN, if_neg h1, a51 _ _ _ _ hN] at hK
    by_cases hNP : N = P
    · rw [if_pos hNP, a3] at hK
      refine ⟨hl, h1, h2, ?_, fun _ => hK, fun h => absurd hNP h⟩
      rcases hK with hK | hK
      · rw [hK]; exact hpkey
      · exact hkey K P hPn hK
    · rw [if_neg hNP] at hK
      exact ⟨hl, h1, h2, hkey K N hN hK, fun h => absurd h hNP, fun _ => hK⟩
  have hmem' : ∀ N J, th.isNode N = true → N ≠ n1 → N ≠ n2 → FinSet.mem J (th.storedKeys st.keys N) = true →
      FinSet.mem J (th.storedKeys keys' N) = true := by
    intro N J hN h1 h2 hJ
    rw [hk', a51 _ _ _ _ hN, if_neg h2, a51 _ _ _ _ hN, if_neg h1, a51 _ _ _ _ hN]
    by_cases hNP : N = P
    · rw [if_pos hNP, a3]; right
      rw [hNP] at hJ; exact hJ
    · rw [if_neg hNP]; exact hJ
  have hmemp : FinSet.mem p (th.storedKeys keys' P) = true := by
    rw [hk', a51 _ _ _ _ hPn, if_neg (Ne.symm hn2P), a51 _ _ _ _ hPn, if_neg hPn1, a51 _ _ _ _ hPn, if_pos rfl, a3]
    left; rfl
  have hqr : st.inRange n1 q = true := hn1r q hq1
  have hpr : st.inRange n1 p = true := hn1r p hpk1
  have hlt_aux : ∀ J, th.isKey J = true → th.klt q J = false → th.klt J p = true := by
    intro J hJk hqJ
    by_cases e : J = p
    · rw [e] at hqJ; rw [hqJ] at hqp; exact absurd hqp (by simp)
    · rcases a19 J p hJk hpkey e with h | h
      · exact h
      · have := a18 q p J hqkey hpkey hJk hqp h
        rw [hqJ] at this; exact absurd this (by simp)
  have hlast_iff : th.nodeRead st.last P = th.storedNode st.last P := by rw [a58, if_pos hPn]
  rw [hlast_iff]
  by_cases hlast : th.storedNode st.last P = n1
  · rw [if_pos hlast]
    have hFl : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J p = true := by
      intro J hJ
      apply hlt_aux J (hkey J P hPn hJ)
      have := h_last_range_ge P J q hPn hPl hJ (by rw [hlast]; exact hqr)
      simpa using this
    intro N K X hN hNl hK hX hXK hJ
    obtain ⟨hl, h1, h2, hKk, hKP, hKN⟩ := hshape N K hN hNl hK
    rw [if_neg h1, if_neg h2] at hX
    rw [a52 _ _ _ _ _ _ hN hKk]
    by_cases hNP : N = P
    · have hXP : st.inRange P X = true := by rw [hNP] at hX; exact hX
      have hJP : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J K = true → th.klt X J = false := by
        intro J hJ' hJK
        exact hJ J (by rw [hNP]; exact hmem' P J hPn hPn1 (Ne.symm hn2P) hJ') hJK
      by_cases hKp : K = p
      · have hc : N = P ∧ K = p := ⟨hNP, hKp⟩
        rw [if_pos hc, if_pos (rfl : n1 = n1)]
        refine ⟨?_, by rw [hKp] at hXK; exact hXK⟩
        have := h_last_range_down P X hPn hPl hXP (fun J hJ' => hJP J hJ' (by rw [hKp]; exact hFl J hJ'))
        rw [hlast] at this; exact this
      · have hKP' : FinSet.mem K (th.storedKeys st.keys P) = true := (hKP hNP).resolve_left hKp
        have hnc : ¬ (N = P ∧ K = p) := fun h => hKp h.2
        rw [if_neg hnc]
        have hc1 : th.storedChild st.children N K ≠ n1 := by
          intro h
          rw [hNP] at h
          exact h_child_not_last P K hPn hPl hKP' (h.trans hlast.symm)
        have hc2 := hfc N K hN hKk
        rw [if_neg hc1, if_neg hc2, hNP]
        exact h_child_range_down P K X hPn hPl hKP' hXP hXK (fun J hJ' hJK => hJP J hJ' hJK)
    · have hKN' := hKN hNP
      rw [if_neg (fun h : N = P ∧ K = p => hNP h.1)]
      have hc1 : th.storedChild st.children N K ≠ n1 := by
        intro h
        have := h_child_par N K hN hKk (by rw [h]; exact hn1n)
        rw [h, hPpar] at this
        exact hNP this.symm
      rw [if_neg hc1, if_neg (hfc N K hN hKk)]
      exact h_child_range_down N K X hN hl hKN' hX hXK (fun J hJ' hJK => hJ J (hmem' N J hN h1 h2 hJ') hJK)
  · rw [if_neg hlast]
    obtain ⟨hpm, hpcc⟩ : FinSet.mem (st.pkey n1) (th.storedKeys st.keys P) = true ∧ th.storedChild st.children P (st.pkey n1) = n1 := by
      rcases hpl with h | h
      · exact absurd h hlast
      · exact h
    set pk := th.chooseKey pkc with hpk
    have hpkmem : FinSet.mem (st.pkey n1) pkc = true := by
      apply (hpkc _).2
      refine ⟨(a56 _ _ _).2 (by rw [if_pos hPn]; exact hpm), ?_⟩
      rw [a55, if_pos (show th.isNode P = true ∧ th.isKey (st.pkey n1) = true from ⟨hPn, hkey _ _ hPn hpm⟩)]; exact hpcc
    obtain ⟨hpkK0, hpkcr⟩ := (hpkc pk).1 (a15 pkc _ hpkmem)
    have hpkK : FinSet.mem pk (th.storedKeys st.keys P) = true := by
      have := (a56 _ _ _).1 hpkK0
      rwa [if_pos hPn] at this
    have hpkk : th.isKey pk = true := hkey pk P hPn hpkK
    have hpkc' : th.storedChild st.children P pk = n1 := by
      rw [a55, if_pos (show th.isNode P = true ∧ th.isKey pk = true from ⟨hPn, hpkk⟩)] at hpkcr; exact hpkcr
    have hpk_lt : th.klt p pk = true := h_child_range_lt P pk p hPn hPl hpkK (by rw [hpkc']; exact hpr)
    have hFk : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J pk = true → th.klt J p = true := by
      intro J hJ hJpk
      apply hlt_aux J (hkey J P hPn hJ)
      have := h_child_range_ge P pk J q hPn hPl hpkK hJ hJpk (by rw [hpkc']; exact hqr)
      simpa using this
    intro N K X hN hNl hK hX hXK hJ
    obtain ⟨hl, h1, h2, hKk, hKP, hKN⟩ := hshape N K hN hNl hK
    rw [if_neg h1, if_neg h2] at hX
    rw [a52 _ _ _ _ _ _ hN hKk, a52 _ _ _ _ _ _ hN hKk]
    by_cases hNP : N = P
    · have hXP : st.inRange P X = true := by rw [hNP] at hX; exact hX
      have hJP : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J K = true → th.klt X J = false := by
        intro J hJ' hJK
        exact hJ J (by rw [hNP]; exact hmem' P J hPn hPn1 (Ne.symm hn2P) hJ') hJK
      by_cases hKpk : K = pk
      · have hcond : N = P ∧ K = pk := ⟨hNP, hKpk⟩
        rw [if_pos hcond, if_neg hn21, if_pos (rfl : n2 = n2)]
        refine ⟨?_, ?_⟩
        · have := h_child_range_down P pk X hPn hPl hpkK hXP (by rw [hKpk] at hXK; exact hXK) (fun J hJ' hJK => hJP J hJ' (by rw [hKpk]; exact hJK))
          rw [hpkc'] at this; exact this
        · exact hJ p (by rw [hNP]; exact hmemp) (by rw [hKpk]; exact hpk_lt)
      · by_cases hKp : K = p
        · rw [if_neg (fun h : N = P ∧ K = pk => hKpk h.2), if_pos (show N = P ∧ K = p from ⟨hNP, hKp⟩), if_pos (rfl : n1 = n1)]
          have hXp : th.klt X p = true := by rw [hKp] at hXK; exact hXK
          refine ⟨?_, hXp⟩
          have hXk : th.isKey X = true := h_range_key P X hXP
          have := h_child_range_down P pk X hPn hPl hpkK hXP (a18 X p pk hXk hpkey hpkk hXp hpk_lt) (fun J hJ' hJK => hJP J hJ' (by rw [hKp]; exact hFk J hJ' hJK))
          rw [hpkc'] at this; exact this
        · have hKP' : FinSet.mem K (th.storedKeys st.keys P) = true := (hKP hNP).resolve_left hKp
          rw [if_neg (fun h : N = P ∧ K = pk => hKpk h.2), if_neg (fun h : N = P ∧ K = p => hKp h.2)]
          have hc1 : th.storedChild st.children N K ≠ n1 := by
            intro h
            rw [hNP] at h
            exact hKpk (h_child_injective P K pk hPn hPl hKP' hpkK (h.trans hpkc'.symm))
          rw [if_neg hc1, if_neg (hfc N K hN hKk), hNP]
          exact h_child_range_down P K X hPn hPl hKP' hXP hXK (fun J hJ' hJK => hJP J hJ' hJK)
    · have hKN' := hKN hNP
      rw [if_neg (fun h : N = P ∧ K = pk => hNP h.1), if_neg (fun h : N = P ∧ K = p => hNP h.1)]
      have hc1 : th.storedChild st.children N K ≠ n1 := by
        intro h
        have := h_child_par N K hN hKk (by rw [h]; exact hn1n)
        rw [h, hPpar] at this
        exact hNP this.symm
      rw [if_neg hc1, if_neg (hfc N K hN hKk)]
      exact h_child_range_down N K X hN hl hKN' hX hXK (fun J hJ' hJK => hJ J (hmem' N J hN h1 h2 hJ') hJK)

@[veil]
theorem SplitLeaf_child_range_ge (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nodeSet : Type) [nodeSet_dec_eq : DecidableEq.{1} nodeSet]
    [nodeSet_inhabited : Inhabited.{1} nodeSet] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (keySet : Type) [keySet_dec_eq : DecidableEq.{1} keySet]
    [keySet_inhabited : Inhabited.{1} keySet] [keySets : TLA.FinSet key keySet] (val : Type)
    [val_dec_eq : DecidableEq.{1} val] [val_inhabited : Inhabited.{1} val] (keyTable : Type)
    [keyTable_dec_eq : DecidableEq.{1} keyTable] [keyTable_inhabited : Inhabited.{1} keyTable] (childTable : Type)
    [childTable_dec_eq : DecidableEq.{1} childTable] [childTable_inhabited : Inhabited.{1} childTable]
    (valueTable : Type) [valueTable_dec_eq : DecidableEq.{1} valueTable]
    [valueTable_inhabited : Inhabited.{1} valueTable] (nodeTable : Type) [nodeTable_dec_eq : DecidableEq.{1} nodeTable]
    [nodeTable_inhabited : Inhabited.{1} nodeTable] (routeTable : Type) [routeTable_dec_eq : DecidableEq.{1} routeTable]
    [routeTable_inhabited : Inhabited.{1} routeTable] (nodeStack : Type) [nodeStack_dec_eq : DecidableEq.{1} nodeStack]
    [nodeStack_inhabited : Inhabited.{1} nodeStack] (stateT : Type) [stateT_dec_eq : DecidableEq.{1} stateT]
    [stateT_inhabited : Inhabited.{1} stateT] [stateT_Enum : @stateT_EnumClass stateT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (argsT : Type) [argsT_dec_eq : DecidableEq.{1} argsT] [argsT_inhabited : Inhabited.{1} argsT]
    [argsT_Enum : @argsT_EnumClass argsT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (State.Label.toCodomain node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
            nodeStack stateT opT argsT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT
          argsT)
        ρ]
    [SplitLeaf_dec_0 :
      veil_delta%
        @Btree_v1.SplitLeaf._veil_dec_type_0 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [SplitRootLeaf_dec_1 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_1 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep keySets]
    [WhichToSplit_dec_0 :
      veil_delta%
        @Btree_v1.WhichToSplit._veil_dec_type_0 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ χ_rep]
    [SplitLeaf_dec_3 :
      veil_delta%
        @Btree_v1.SplitLeaf._veil_dec_type_3 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ keySets χ_rep]
    [SplitRootLeaf_dec_2 :
      veil_delta%
        @Btree_v1.SplitRootLeaf._veil_dec_type_2 node nodeSet key keySet val keyTable childTable valueTable
          nodeTable routeTable nodeStack stateT opT argsT χ keySets χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SplitLeaf.ext ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub SplitLeaf_dec_0 SplitRootLeaf_dec_1 WhichToSplit_dec_0 SplitLeaf_dec_3
        SplitRootLeaf_dec_2)
      (@Assumptions ρ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@child_range_ge ρ σ node node_dec_eq node_inhabited nodeSet nodeSet_dec_eq nodeSet_inhabited key key_dec_eq
        key_inhabited keySet keySet_dec_eq keySet_inhabited keySets val val_dec_eq val_inhabited keyTable
        keyTable_dec_eq keyTable_inhabited childTable childTable_dec_eq childTable_inhabited valueTable
        valueTable_dec_eq valueTable_inhabited nodeTable nodeTable_dec_eq nodeTable_inhabited routeTable
        routeTable_dec_eq routeTable_inhabited nodeStack nodeStack_dec_eq nodeStack_inhabited stateT stateT_dec_eq
        stateT_inhabited stateT_Enum opT opT_dec_eq opT_inhabited opT_Enum argsT argsT_dec_eq argsT_inhabited argsT_Enum
        χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,a49,a50,a51,a52,a53,a54,a55,a56,a57,a58,_⟩ := has
  intro hpc x hxn hxl hxe freeNodes hfree parents hpar pkc hpkc selected hsel
  set n1 := th.stackTop st.toSplit with hn1
  set P := th.chooseNode parents with hP
  set n2 := th.chooseNode freeNodes with hn2
  have htop := h_split_top_full (Or.inr (Or.inl hpc))
  have hnr := h_split_leaf_not_root hpc
  have hpiv := h_pivot_ok (Or.inl hpc)
  obtain ⟨_, hn1n, _⟩ := htop
  simp only [hn1n, ↓reduceIte]
  set p := th.chooseKey (th.pivotCandidates (th.storedKeys st.keys n1)) with hp
  obtain ⟨hpk1, q, hq1, hqp⟩ := hpiv
  obtain ⟨hn1root, hn1leaf⟩ := hnr
  set keys' := th.putKeys (th.putKeys (th.putKeys st.keys P (FinSet.insert p (th.storedKeys st.keys P))) n1 (th.keysBelow (th.storedKeys st.keys n1) p)) n2 (th.keysAtLeast (th.storedKeys st.keys n1) p) with hk'
  have hkey : ∀ J n, th.isNode n = true → FinSet.mem J (th.storedKeys st.keys n) = true → th.isKey J = true := fun J n hn hJ => h_TypeOk.2.1 n J hn hJ
  have hpkey : th.isKey p = true := hkey p n1 hn1n hpk1
  have hqkey : th.isKey q = true := hkey q n1 hn1n hq1
  have hnf1 : ¬ th.storedKeys st.keys n1 = FinSet.empty := by
    intro he
    rw [he, a2] at hpk1
    exact absurd hpk1 (by simp)
  have hnf : th.isNode n1 = true → th.nodeMem n1 st.leaves = true → ¬ th.storedKeys st.keys n1 = FinSet.empty := fun _ _ => hnf1
  have hpi := h_par_inner n1 hn1n hnf hn1root
  have hpl := h_par_link n1 hn1n hnf hn1root
  obtain ⟨hpin, hpil⟩ := hpi
  have hPmem : th.nodeMem P parents = true := by
    apply a30 parents (st.par n1)
    rw [hpar]
    refine ⟨hpin, ?_⟩
    rcases hpl with h | ⟨hm, hc⟩
    · exact Or.inr h
    · exact Or.inl ⟨st.pkey n1, hkey _ _ hpin hm, hc⟩
  obtain ⟨hPn, hPpar0⟩ := (hpar P).1 hPmem
  have hPpar : st.par n1 = P := by
    rcases hPpar0 with ⟨k, hk, hc⟩ | hl
    · have := h_child_par P k hPn hk (by rw [hc]; exact hn1n)
      rw [hc] at this; exact this
    · have := h_last_par P hPn (by rw [hl]; exact hn1n)
      rw [hl] at this; exact this
  rw [hPpar] at hpil hpl
  have hPl : th.nodeMem P st.leaves = false := hpil
  have hn2mem : th.nodeMem n2 freeNodes = true := a30 freeNodes x ((hfree x).2 ⟨hxn, hxl, hxe⟩)
  obtain ⟨hn2n, hn2l, hn2e⟩ := (hfree n2).1 hn2mem
  have hn21 : n2 ≠ n1 := by
    intro h
    rw [h] at hn2e
    exact hnf1 hn2e
  have hn2P : n2 ≠ P := by
    intro h
    rw [h] at hn2l
    rw [hn2l] at hPl
    exact absurd hPl (by simp)
  have hn2root : n2 ≠ st.root := by
    intro h
    rw [h] at hn2l
    exact hnf1 (h_leaf_root_rest_free n1 hn2l hn1n hn1root).2.2
  have hfc : ∀ N K, th.isNode N = true → th.isKey K = true → th.storedChild st.children N K ≠ n2 :=
    fun N K hN hK => h_free_not_child N K n2 hN hK hn2n hn2l hn2e hn2root
  have hn1r : ∀ K, FinSet.mem K (th.storedKeys st.keys n1) = true → st.inRange n1 K = true :=
    fun K hK => h_keys_in_range n1 K hn1n hK
  have hPn1 : P ≠ n1 := by
    intro h
    rw [h] at hPl
    rw [hn1leaf] at hPl
    exact absurd hPl (by simp)
  have hshape : ∀ N K, th.isNode N = true → th.nodeMem N (th.insertNode st.leaves n2) = false →
      FinSet.mem K (th.storedKeys keys' N) = true →
      th.nodeMem N st.leaves = false ∧ N ≠ n1 ∧ N ≠ n2 ∧ th.isKey K = true ∧
      (N = P → (K = p ∨ FinSet.mem K (th.storedKeys st.keys P) = true)) ∧
      (N ≠ P → FinSet.mem K (th.storedKeys st.keys N) = true) := by
    intro N K hN hNl hK
    have hl : th.nodeMem N st.leaves = false := by
      by_contra hc
      have hc' : th.nodeMem N st.leaves = true := by simpa using hc
      have := (a27 st.leaves n2 N).2 (Or.inl hc')
      rw [hNl] at this; exact absurd this (by simp)
    have h2 : N ≠ n2 := by
      intro hc
      have := (a27 st.leaves n2 N).2 (Or.inr hc)
      rw [hNl] at this; exact absurd this (by simp)
    have h1 : N ≠ n1 := by
      intro hc; rw [hc] at hl; rw [hn1leaf] at hl; exact absurd hl (by simp)
    rw [hk', a51 _ _ _ _ hN, if_neg h2, a51 _ _ _ _ hN, if_neg h1, a51 _ _ _ _ hN] at hK
    by_cases hNP : N = P
    · rw [if_pos hNP, a3] at hK
      refine ⟨hl, h1, h2, ?_, fun _ => hK, fun h => absurd hNP h⟩
      rcases hK with hK | hK
      · rw [hK]; exact hpkey
      · exact hkey K P hPn hK
    · rw [if_neg hNP] at hK
      exact ⟨hl, h1, h2, hkey K N hN hK, fun h => absurd h hNP, fun _ => hK⟩
  have hqr : st.inRange n1 q = true := hn1r q hq1
  have hpr : st.inRange n1 p = true := hn1r p hpk1
  have hlt_aux : ∀ J, th.isKey J = true → th.klt q J = false → th.klt J p = true := by
    intro J hJk hqJ
    by_cases e : J = p
    · rw [e] at hqJ; rw [hqJ] at hqp; exact absurd hqp (by simp)
    · rcases a19 J p hJk hpkey e with h | h
      · exact h
      · have := a18 q p J hqkey hpkey hJk hqp h
        rw [hqJ] at this; exact absurd this (by simp)
  have hpp : th.klt p p = false := a16 p hpkey
  have hlast_iff : th.nodeRead st.last P = th.storedNode st.last P := by rw [a58, if_pos hPn]
  rw [hlast_iff]
  by_cases hlast : th.storedNode st.last P = n1
  · rw [if_pos hlast]
    have hFl : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J p = true := by
      intro J hJ
      apply hlt_aux J (hkey J P hPn hJ)
      have := h_last_range_ge P J q hPn hPl hJ (by rw [hlast]; exact hqr)
      simpa using this
    intro N K J X hN hNl hK hJm hJK hX
    obtain ⟨hl, h1, h2, hKk, hKP, hKN⟩ := hshape N K hN hNl hK
    obtain ⟨_, _, _, hJk, hJP, hJN⟩ := hshape N J hN hNl hJm
    rw [a52 _ _ _ _ _ _ hN hKk] at hX
    by_cases hNP : N = P
    · by_cases hKp : K = p
      · have hc : N = P ∧ K = p := ⟨hNP, hKp⟩
        rw [if_pos hc, if_pos (rfl : n1 = n1)] at hX
        rcases hJP hNP with hJp | hJ'
        · rw [hJp, hKp] at hJK; rw [hpp] at hJK; exact absurd hJK (by simp)
        · have := h_last_range_ge P J X hPn hPl hJ' (by rw [hlast]; exact hX.1)
          simpa using this
      · have hKP' : FinSet.mem K (th.storedKeys st.keys P) = true := (hKP hNP).resolve_left hKp
        have hnc : ¬ (N = P ∧ K = p) := fun h => hKp h.2
        rw [if_neg hnc] at hX
        have hc1 : th.storedChild st.children N K ≠ n1 := by
          intro h
          rw [hNP] at h
          exact h_child_not_last P K hPn hPl hKP' (h.trans hlast.symm)
        have hc2 := hfc N K hN hKk
        rw [if_neg hc1, if_neg hc2] at hX
        rcases hJP hNP with hJp | hJ'
        · rw [hJp] at hJK
          have := a18 p K p hpkey hKk hpkey hJK (hFl K hKP')
          rw [hpp] at this; exact absurd this (by simp)
        · rw [hNP] at hX
          have := h_child_range_ge P K J X hPn hPl hKP' hJ' hJK hX
          simpa using this
    · have hKN' := hKN hNP
      rw [if_neg (fun h : N = P ∧ K = p => hNP h.1)] at hX
      have hc1 : th.storedChild st.children N K ≠ n1 := by
        intro h
        have := h_child_par N K hN hKk (by rw [h]; exact hn1n)
        rw [h, hPpar] at this
        exact hNP this.symm
      rw [if_neg hc1, if_neg (hfc N K hN hKk)] at hX
      have := h_child_range_ge N K J X hN hl hKN' (hJN hNP) hJK hX
      simpa using this
  · rw [if_neg hlast]
    obtain ⟨hpm, hpcc⟩ : FinSet.mem (st.pkey n1) (th.storedKeys st.keys P) = true ∧ th.storedChild st.children P (st.pkey n1) = n1 := by
      rcases hpl with h | h
      · exact absurd h hlast
      · exact h
    set pk := th.chooseKey pkc with hpk
    have hpkmem : FinSet.mem (st.pkey n1) pkc = true := by
      apply (hpkc _).2
      refine ⟨(a56 _ _ _).2 (by rw [if_pos hPn]; exact hpm), ?_⟩
      rw [a55, if_pos (show th.isNode P = true ∧ th.isKey (st.pkey n1) = true from ⟨hPn, hkey _ _ hPn hpm⟩)]; exact hpcc
    obtain ⟨hpkK0, hpkcr⟩ := (hpkc pk).1 (a15 pkc _ hpkmem)
    have hpkK : FinSet.mem pk (th.storedKeys st.keys P) = true := by
      have := (a56 _ _ _).1 hpkK0
      rwa [if_pos hPn] at this
    have hpkk : th.isKey pk = true := hkey pk P hPn hpkK
    have hpkc' : th.storedChild st.children P pk = n1 := by
      rw [a55, if_pos (show th.isNode P = true ∧ th.isKey pk = true from ⟨hPn, hpkk⟩)] at hpkcr; exact hpkcr
    have hpk_lt : th.klt p pk = true := h_child_range_lt P pk p hPn hPl hpkK (by rw [hpkc']; exact hpr)
    have hFk : ∀ J, FinSet.mem J (th.storedKeys st.keys P) = true → th.klt J pk = true → th.klt J p = true := by
      intro J hJ hJpk
      apply hlt_aux J (hkey J P hPn hJ)
      have := h_child_range_ge P pk J q hPn hPl hpkK hJ hJpk (by rw [hpkc']; exact hqr)
      simpa using this
    intro N K J X hN hNl hK hJm hJK hX
    obtain ⟨hl, h1, h2, hKk, hKP, hKN⟩ := hshape N K hN hNl hK
    obtain ⟨_, _, _, hJk, hJP, hJN⟩ := hshape N J hN hNl hJm
    rw [a52 _ _ _ _ _ _ hN hKk, a52 _ _ _ _ _ _ hN hKk] at hX
    by_cases hNP : N = P
    · by_cases hKpk : K = pk
      · have hcond : N = P ∧ K = pk := ⟨hNP, hKpk⟩
        rw [if_pos hcond, if_neg hn21, if_pos (rfl : n2 = n2)] at hX
        rcases hJP hNP with hJp | hJ'
        · rw [hJp]; exact hX.2
        · have := h_child_range_ge P pk J X hPn hPl hpkK hJ' (by rw [hKpk] at hJK; exact hJK) (by rw [hpkc']; exact hX.1)
          simpa using this
      · by_cases hKp : K = p
        · rw [if_neg (fun h : N = P ∧ K = pk => hKpk h.2), if_pos (show N = P ∧ K = p from ⟨hNP, hKp⟩), if_pos (rfl : n1 = n1)] at hX
          rcases hJP hNP with hJp | hJ'
          · rw [hJp, hKp] at hJK; rw [hpp] at hJK; exact absurd hJK (by simp)
          · rw [hKp] at hJK
            have hJpk : th.klt J pk = true := a18 J p pk hJk hpkey hpkk hJK hpk_lt
            have := h_child_range_ge P pk J X hPn hPl hpkK hJ' hJpk (by rw [hpkc']; exact hX.1)
            simpa using this
        · have hKP' : FinSet.mem K (th.storedKeys st.keys P) = true := (hKP hNP).resolve_left hKp
          rw [if_neg (fun h : N = P ∧ K = pk => hKpk h.2), if_neg (fun h : N = P ∧ K = p => hKp h.2)] at hX
          have hc1 : th.storedChild st.children N K ≠ n1 := by
            intro h
            rw [hNP] at h
            exact hKpk (h_child_injective P K pk hPn hPl hKP' hpkK (h.trans hpkc'.symm))
          rw [if_neg hc1, if_neg (hfc N K hN hKk)] at hX
          rw [hNP] at hX
          rcases hJP hNP with hJp | hJ'
          · rw [hJp] at hJK ⊢
            have hnk : ¬ th.klt K pk = true := by
              intro hk
              have h3 := hFk K hKP' hk
              have := a18 p K p hpkey hKk hpkey hJK h3
              rw [hpp] at this; exact absurd this (by simp)
            have hpkK2 : th.klt pk K = true := by
              rcases a19 pk K hpkk hKk (fun h => hKpk h.symm) with h | h
              · exact h
              · exact absurd h hnk
            have h4 := h_child_range_ge P K pk X hPn hPl hKP' hpkK hpkK2 hX
            have h4' : th.klt X pk = false := by simpa using h4
            by_contra hcon
            have hcon' : th.klt X p = true := by simpa using hcon
            have := a18 X p pk (h_range_key P X (h_child_range_sub P K X hPn hPl hKP' hX)) hpkey hpkk hcon' hpk_lt
            rw [h4'] at this; exact absurd this (by simp)
          · have := h_child_range_ge P K J X hPn hPl hKP' hJ' hJK hX
            simpa using this
    · have hKN' := hKN hNP
      rw [if_neg (fun h : N = P ∧ K = pk => hNP h.1), if_neg (fun h : N = P ∧ K = p => hNP h.1)] at hX
      have hc1 : th.storedChild st.children N K ≠ n1 := by
        intro h
        have := h_child_par N K hN hKk (by rw [h]; exact hn1n)
        rw [h, hPpar] at this
        exact hNP this.symm
      rw [if_neg hc1, if_neg (hfc N K hN hKk)] at hX
      have := h_child_range_ge N K J X hN hl hKN' (hJN hNP) hJK hX
      simpa using this
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/b-tree-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Btree_v1
