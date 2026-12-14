import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `btreeModel.tla`
    (`Init`, `Next`) and `btreeDefs.tla` (`TypeOk` and the four structural
    properties), with the five theorems of `btree.tla`.

    The model keeps undefined reads and choices in the transition relation.

    * The sorts `node`, `key`, `val` are the universes of values that can sit
      in node, key and value positions. `Nodes`, `Keys`, `Vals` are the
      immutable predicates `isNode`, `isKey`, `isVal`; `NIL` and `MISSING`
      are immutable individuals outside `Nodes` / `Vals`. Table values
      represent the source functions on `Nodes` and `Nodes \X Keys`.
      Extensional equality on these domains gives fixed outside-domain
      applications the same arguments across different states.
    * `keysOf[n]` is an extensional finite set of keys.
    * Key and node selectors are fixed in the theory on extensional
      candidate sets, including empty sets.
    * `FindLeafNode` uses the source's fixed choice of a whole map
      satisfying the recursive equation. The failed choice has a fixed
      application when the equation has no solution. -/

/-- A total function. Quantifying over map values keeps applications first-order in SMT. -/
structure BtreeMap (α β : Type) where
  read : α → β

veil module Btree_v0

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

#gen_spec

#register_module

end Btree_v0
