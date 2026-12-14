open TLA (FinSet)

namespace BtreeKeySets

variable {key : Type} [Ord key] [Std.TransOrd key] [Std.LawfulEqOrd key] [DecidableEq key]

local instance : FinSet key (OrdList key) := TLA.FinSet.ofLawfulTSet

theorem lawful : TLA.LawfulFinSet key (OrdList key) :=
  TLA.FinSet.ofLawfulTSet_lawful

theorem mem_filter (s : OrdList key) (p : key → Bool) (k : key) :
    FinSet.mem k (TSet.filter s p) ↔ FinSet.mem k s ∧ p k := by
  change TSet.contains k (TSet.filter s p) = true ↔ TSet.contains k s = true ∧ p k = true
  rw [TSet.toList_contains_iff, TSet.toList_contains_iff]
  exact List.mem_filter

def below (lt : key → key → Bool) (s : OrdList key) (pivot : key) : OrdList key :=
  TSet.filter s fun k => lt k pivot

def above (lt : key → key → Bool) (s : OrdList key) (pivot : key) : OrdList key :=
  TSet.filter s fun k => lt pivot k

def atLeast (isKey : key → Bool) (lt ge : key → key → Bool)
    (s : OrdList key) (pivot : key) : OrdList key :=
  TSet.filter s fun k => if isKey k && isKey pivot then !lt k pivot else ge k pivot

theorem atLeast_spec (isKey : key → Bool) (lt ge : key → key → Bool)
    (s : OrdList key) (pivot k : key) :
    FinSet.mem k (atLeast isKey lt ge s pivot) ↔
      FinSet.mem k s ∧ (if isKey k ∧ isKey pivot then ¬ lt k pivot else ge k pivot) := by
  rw [atLeast, mem_filter]
  cases isKey k <;> cases isKey pivot <;> simp

section
variable [BEq key] [LawfulBEq key] [Inhabited key]

def keyIndex (s : OrdList key) (k : key) : Int :=
  (TSet.toList s).idxOf k

def keyAt (s : OrdList key) (i : Int) : key :=
  ((TSet.toList s)[i.toNat]?).getD default

theorem key_index_read (s : OrdList key) (k : key) (h : FinSet.mem k s) :
    0 ≤ keyIndex s k ∧ keyIndex s k < FinSet.card s ∧ keyAt s (keyIndex s k) = k := by
  have hm : k ∈ TSet.toList s := (TSet.toList_contains_iff k s).mp h
  have bound := List.idxOf_lt_length_of_mem hm
  change 0 ≤ (Int.ofNat ((TSet.toList s).idxOf k)) ∧
    Int.ofNat ((TSet.toList s).idxOf k) < Int.ofNat (TSet.toList s).length ∧ _
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr bound,
    by simp [keyAt, keyIndex, List.getElem?_eq_getElem bound, List.getElem_idxOf]⟩

theorem key_index_write (s : OrdList key) (i : Int) (lo : 0 ≤ i) (hi : i < FinSet.card s) :
    FinSet.mem (keyAt s i) s ∧ keyIndex s (keyAt s i) = i := by
  have bound : i.toNat < (TSet.toList s).length := by
    change i < ((TSet.toList s).length : Int) at hi
    exact Int.ofNat_lt.mp (by simpa only [Int.toNat_of_nonneg lo] using hi)
  have entries := (TLA.LawfulTSet.toList_nodup s)
  simp only [keyAt, List.getElem?_eq_getElem bound, Option.getD_some, keyIndex, entries.idxOf_getElem]
  exact ⟨(TSet.toList_contains_iff _ _).mpr (List.getElem_mem bound), Int.toNat_of_nonneg lo⟩

end

section
variable [BEq key] [LawfulBEq key]

def maxCandidates (lt : key → key → Bool) (s : OrdList key) : OrdList key :=
  TSet.filter s fun x => (TSet.toList s).all (fun y => y == x || lt y x)

theorem mem_maxCandidates (lt : key → key → Bool) (s : OrdList key) (x : key) :
    FinSet.mem x (maxCandidates lt s) ↔
      FinSet.mem x s ∧ ∀ y, FinSet.mem y s → y ≠ x → lt y x := by
  rw [maxCandidates, mem_filter]
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro all y hy ne
    exact (all y ((TSet.toList_contains_iff y s).mp hy)).resolve_left ne
  · intro all y hy
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr (all y ((TSet.toList_contains_iff y s).mpr hy) he)

def closestCandidates (lt : key → key → Bool) (s : OrdList key) (q : key) : OrdList key :=
  TSet.filter s fun x => lt q x &&
    !(TSet.toList s).any (fun y => y != x && lt q y && lt y x)

theorem mem_closestCandidates (lt : key → key → Bool) (s : OrdList key) (q x : key) :
    FinSet.mem x (closestCandidates lt s q) ↔
      FinSet.mem x s ∧ lt q x ∧
        ¬ ∃ y, FinSet.mem y s ∧ y ≠ x ∧ lt q y ∧ lt y x := by
  rw [closestCandidates, mem_filter]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    bne_iff_ne, ← TSet.toList_contains_iff, and_assoc]
  rfl

end

def pivotCandidates (lt : key → key → Bool) (s : OrdList key) : OrdList key :=
  TSet.filter s fun p =>
    let smaller := FinSet.card (below lt s p)
    let larger := FinSet.card (above lt s p)
    decide (smaller = larger ∨ smaller = larger + 1)

theorem mem_pivotCandidates (lt : key → key → Bool) (s : OrdList key) (p : key) :
    FinSet.mem p (pivotCandidates lt s) ↔
      FinSet.mem p s ∧
        (FinSet.card (below lt s p) = FinSet.card (above lt s p) ∨
         FinSet.card (below lt s p) = FinSet.card (above lt s p) + 1) := by
  rw [pivotCandidates, mem_filter]
  simp only [decide_eq_true_eq]

def chooseKey (missing : key) (s : OrdList key) : key :=
  (TSet.toList s).head?.getD missing

theorem chooseKey_mem (missing : key) (s : OrdList key) (h : ∃ k, FinSet.mem k s) :
    FinSet.mem (chooseKey missing s) s := by
  obtain ⟨k, hk⟩ := h
  change TSet.contains k s = true at hk
  have hm := (TSet.toList_contains_iff k s).mp hk
  change TSet.contains (chooseKey missing s) s = true
  rw [TSet.toList_contains_iff]
  cases hs : TSet.toList s with
  | nil => simp [hs] at hm
  | cons x xs => simp [chooseKey, hs]

end BtreeKeySets

abbrev BtreeNode (count : Nat) := Fin (count + 1)
abbrev BtreeKey (count : Nat) := Fin (count + 1)
abbrev BtreeValue := Fin 5

instance (n : Nat) : FinSet (Fin n) (OrdList (Fin n)) := TLA.FinSet.ofLawfulTSet

abbrev KeyTable (n k : Nat) := Fin n → OrdList (BtreeKey k)
abbrev ChildTable (n k : Nat) := Fin n → Fin k → BtreeNode n
abbrev ValueTable (n k : Nat) := Fin n → Fin k → BtreeValue
abbrev NodeTable (n : Nat) := Fin n → BtreeNode n
abbrev RouteTable (n : Nat) := Fin n → Option (BtreeNode n)

abbrev BtreeTheory (nodes keys : Nat) :=
  Theory (BtreeNode nodes) (OrdList (BtreeNode nodes)) (BtreeKey keys) (OrdList (BtreeKey keys))
    BtreeValue (KeyTable nodes keys) (ChildTable nodes keys) (ValueTable nodes keys)
    (NodeTable nodes) (RouteTable nodes) (List (BtreeNode nodes)) stateT_IndT opT_IndT argsT_IndT

private def configuredIsKey {keys : Nat} (k : BtreeKey keys) : Bool := k.val < keys
private def configuredLt {keys : Nat} (x y : BtreeKey keys) : Bool := x.val < y.val
private def configuredGe {keys : Nat} (x y : BtreeKey keys) : Bool := y.val ≤ x.val

private def readTable {n : Nat} {α : Type} (fallback : α)
    (table : Fin n → α) (n₀ : BtreeNode n) : α :=
  if h : n₀.val < n then table ⟨n₀.val, h⟩ else fallback

private def readMatrix {n k : Nat} {α : Type} (fallback : α)
    (table : Fin n → Fin k → α) (n₀ : BtreeNode n) (k₀ : BtreeKey k) : α :=
  if hn : n₀.val < n then readTable fallback (table ⟨n₀.val, hn⟩) k₀ else fallback

private def writeTable {n : Nat} {α : Type} (table : Fin n → α)
    (n₀ : BtreeNode n) (v : α) (n₁ : Fin n) : α :=
  if n₁.val = n₀.val then v else table n₁

private def writeMatrix {n k : Nat} {α : Type} (table : Fin n → Fin k → α)
    (n₀ : BtreeNode n) (k₀ : BtreeKey k) (v : α) (n₁ : Fin n) (k₁ : Fin k) : α :=
  if n₁.val = n₀.val ∧ k₁.val = k₀.val then v else table n₁ k₁

private def moveValueRows {n k : Nat} (a : ValueTable n k) (n1 n2 : BtreeNode n)
    (moved selected : OrdList (BtreeKey k)) (idx : Fin n) (col : Fin k) : BtreeValue :=
  let r := idx.castSucc
  let c := col.castSucc
  if r = n1 ∧ r = n2 ∧ FinSet.mem c moved then
    if FinSet.mem c selected then 1 else readMatrix 1 a n1 c
  else if r = n1 ∧ FinSet.mem c moved then 1
  else if r = n2 ∧ FinSet.mem c moved then readMatrix 1 a n1 c
  else a idx col

private def splitChildRows {n k : Nat} (a : ChildTable n k) (n1 n2 newRoot : BtreeNode n)
    (pivot : BtreeKey k) (lower upper selected : OrdList (BtreeKey k))
    (idx : Fin n) (col : Fin k) : BtreeNode n :=
  let r := idx.castSucc
  let c := col.castSucc
  if r = newRoot ∧ c = pivot then n1
  else if r = n1 ∧ FinSet.mem c upper then
    if ((r = n1 ∧ FinSet.mem c lower) ∨ (r = n2 ∧ FinSet.mem c upper)) ∧
        ¬ FinSet.mem c selected then readMatrix (Fin.last n) a n1 c else Fin.last n
  else if (r = n1 ∧ FinSet.mem c lower) ∨ (r = n2 ∧ FinSet.mem c upper) then
    readMatrix (Fin.last n) a n1 c
  else a idx col

private def buildRoute {n k : Nat} (leaves : OrdList (BtreeNode n)) (ks : KeyTable n k)
    (cs : ChildTable n k) (ls : NodeTable n) (key : BtreeKey k) (idx : Fin n) : Option (BtreeNode n) :=
  let nd := idx.castSucc
  let set := ks idx
  let maxKey := BtreeKeySets.chooseKey (Fin.last k) (BtreeKeySets.maxCandidates configuredLt set)
  let closest := BtreeKeySets.chooseKey (Fin.last k) (BtreeKeySets.closestCandidates configuredLt set key)
  if FinSet.mem nd leaves then none
  else some (if set = FinSet.empty ∨
      (if configuredIsKey key ∧ configuredIsKey maxKey then ¬ configuredLt key maxKey
       else configuredGe key maxKey) then ls idx
    else readMatrix (Fin.last n) cs nd closest)

private def descentConstraints {n : Nat} (route : RouteTable n) (solution : NodeTable n) : Prop :=
  ∀ x : Fin n,
    solution x = match route x with
      | none => x.castSucc
      | some child => readTable (Fin.last n) solution child

private instance {n : Nat} (route : RouteTable n) (result : NodeTable n) :
    Decidable (descentConstraints route result) := by
  unfold descentConstraints
  infer_instance

private def chooseFiniteDescent {n : Nat}
    (candidates : List (NodeTable n)) (route : RouteTable n) : Option (NodeTable n) :=
  candidates.find? (fun result => decide (descentConstraints route result))

-- On a terminating route every solution has the same value at the
-- start node. Bounded evaluation finds it without enumerating all maps.
private def forcedDescent {n : Nat} (route : RouteTable n) :
    Nat → BtreeNode n → Option (BtreeNode n)
  | 0, _ => none
  | fuel + 1, start =>
    if h : start.val < n then
      match route ⟨start.val, h⟩ with
      | none => some start
      | some child => forcedDescent route fuel child
    else some (Fin.last n)

private theorem forced_descent_agrees {n : Nat} (route : RouteTable n)
    (solution : NodeTable n) (valid : descentConstraints route solution)
    (fuel : Nat) (start result : BtreeNode n)
    (found : forcedDescent route fuel start = some result) :
    readTable (Fin.last n) solution start = result := by
  induction fuel generalizing start with
  | zero => simp [forcedDescent] at found
  | succ fuel ih =>
    by_cases h : start.val < n
    · have row := valid ⟨start.val, h⟩
      cases step : route ⟨start.val, h⟩ with
      | none =>
        have equal : start = result := by simpa [forcedDescent, h, step] using found
        rw [← equal]
        simpa [readTable, h, step] using row
      | some child =>
        have childFound : forcedDescent route fuel child = some result := by
          simpa [forcedDescent, h, step] using found
        simpa [readTable, h, step] using row.trans (by
          simp only [step]
          exact ih child childFound)
    · simpa [forcedDescent, h, readTable] using found

private def pickDescent {n : Nat} (route : RouteTable n) : Option (NodeTable n) :=
  let forced := fun x : Fin n => forcedDescent route (n + 1) x.castSucc
  let table := fun x => (forced x).getD (Fin.last n)
  if (∀ x, (forced x).isSome) ∧ descentConstraints route table then some table
  else chooseFiniteDescent Enumeration.allValues route

private theorem pick_descent_eq {n : Nat} (route : RouteTable n) :
    pickDescent route = chooseFiniteDescent Enumeration.allValues route := by
  unfold pickDescent
  dsimp only
  split <;> rename_i candidate
  · have valid : descentConstraints route
        (fun x => (forcedDescent route (n + 1) x.castSucc).getD (Fin.last n)) := candidate.2
    have unique (f : NodeTable n) (solves : descentConstraints route f) :
        f = fun x => (forcedDescent route (n + 1) x.castSucc).getD (Fin.last n) := by
      funext x
      obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp (candidate.1 x)
      have equal := forced_descent_agrees route f solves (n + 1) x.castSucc result found
      simpa [Fin.val_castSucc, readTable, x.isLt, found] using equal
    unfold chooseFiniteDescent
    cases found : List.find? (fun f : NodeTable n => decide (descentConstraints route f))
        Enumeration.allValues with
    | none =>
      exact False.elim ((List.find?_eq_none.mp found) _ (Enumeration.complete _) (decide_eq_true valid))
    | some f =>
      have solves := List.find?_some (p := fun f : NodeTable n => decide (descentConstraints route f)) found
      exact congrArg some (unique f (of_decide_eq_true solves)).symm
  · rfl

def btreeTheory (nodes keys : Nat) : BtreeTheory nodes keys where
  isNode n := n.val < nodes
  isKey := configuredIsKey
  isVal v := v.val = 0
  maxOcc := 2
  klt := configuredLt
  kge := configuredGe
  keysBelow := BtreeKeySets.below configuredLt
  keysAbove := BtreeKeySets.above configuredLt
  keysAtLeast := BtreeKeySets.atLeast configuredIsKey configuredLt configuredGe
  keyAt := BtreeKeySets.keyAt
  keyIndex := BtreeKeySets.keyIndex
  maxCandidates := BtreeKeySets.maxCandidates configuredLt
  closestCandidates := BtreeKeySets.closestCandidates configuredLt
  pivotCandidates := BtreeKeySets.pivotCandidates configuredLt
  chooseKey := BtreeKeySets.chooseKey (Fin.last keys)
  outsideChild _ _ _ := Fin.last nodes
  outsideKeyMem _ _ _ := false
  outsideKeysFinite _ _ := true
  outsideSplitKeys _ _ := FinSet.empty
  outsideKeyCount _ _ := 0
  outsideLeaf _ _ := false
  outsideValue _ _ _ := 1
  outsideNodeMap _ _ := Fin.last nodes
  emptyStack := []
  pushStack := List.cons
  stackEmpty := List.isEmpty
  stackTop s := s.headD (Fin.last nodes)
  stackHas elem stack := decide (elem ∈ stack)
  stackLength := List.length
  stackAt stack i := stack[i]?.getD (Fin.last nodes)
  storedKeys := readTable FinSet.empty
  storedChild := readMatrix (Fin.last nodes)
  storedValue := readMatrix 1
  storedNode := readTable (Fin.last nodes)
  childRead := readMatrix (Fin.last nodes)
  keyMember s n k := FinSet.mem k (readTable FinSet.empty s n)
  valueRead := readMatrix 1
  nodeRead := readTable (Fin.last nodes)
  initialKeys _ := FinSet.empty
  initialChildren _ _ := Fin.last nodes
  initialValues _ _ := 1
  initialLast _ := Fin.last nodes
  putKeys := writeTable
  putLast := writeTable
  putChild := writeMatrix
  putValue := writeMatrix
  moveValues := moveValueRows
  splitChildren := splitChildRows
  routeLeaf r x := (readTable none r x).isNone
  routeTarget r x := (readTable none r x).getD (Fin.last nodes)
  routeFor := buildRoute
  descentExists route := (pickDescent route).isSome
  chosenDescent route := (pickDescent route).getD (fun _ => Fin.last nodes)
  failedDescentRead _ := Fin.last nodes
  findLeafFor ls ks cs lt k r :=
    let found := pickDescent (buildRoute ls ks cs lt k)
    if found.isSome then readTable (Fin.last nodes) (found.getD (fun _ => Fin.last nodes)) r
    else Fin.last nodes
  nodeMem n s := TSet.contains n s
  allNodes := OrdList.ofList ((List.finRange nodes).map Fin.castSucc)
  outsideNodes := ⟨[Fin.last nodes], by simp⟩
  emptyNodes := FinSet.empty
  insertNode s n := FinSet.insert n s
  removeNode s n := FinSet.remove n s
  chooseNode := BtreeKeySets.chooseKey (Fin.last nodes)
  nilN := Fin.last nodes
  nilV := 1
  missingV := 2
  okV := 3
  errorV := 4
  unusedArgKey := Fin.last keys
  nilArgKey := Fin.last keys
  nilArgValue := 1
  singleArgValue _ := 1

abbrev BtreeAssumptions {nodes keys : Nat} (th : BtreeTheory nodes keys) : Prop :=
  Assumptions (ρ := BtreeTheory nodes keys) (BtreeNode nodes) (OrdList (BtreeNode nodes))
    (BtreeKey keys) (OrdList (BtreeKey keys)) BtreeValue (KeyTable nodes keys) (ChildTable nodes keys)
    (ValueTable nodes keys) (NodeTable nodes) (RouteTable nodes) (List (BtreeNode nodes)) stateT_IndT opT_IndT argsT_IndT th

private theorem descent_constraints_iff (n k : Nat) (route : RouteTable n)
    (solution : NodeTable n) :
    solvesDescent route solution (btreeTheory n k) ↔ descentConstraints route solution := by
  unfold solvesDescent descentConstraints
  dsimp [btreeTheory, readFrom]
  constructor
  · intro h x
    have step := h x.castSucc (decide_eq_true x.isLt)
    cases hs : route x <;> simpa [Fin.val_castSucc, readTable, x.isLt, hs] using step
  · intro h x hnode
    have hx : x.val < n := of_decide_eq_true hnode
    specialize h ⟨x.val, hx⟩
    cases hs : route ⟨x.val, hx⟩ <;> simpa [readTable, hx, hs] using h

private theorem btreeAssumptions (n k : Nat) (nodeCount : 0 < n) :
    BtreeAssumptions (btreeTheory n k) := by
  let keys : TLA.LawfulFinSet (BtreeKey k) (OrdList (BtreeKey k)) := TLA.FinSet.ofLawfulTSet_lawful
  let nodes : TLA.LawfulFinSet (BtreeNode n) (OrdList (BtreeNode n)) := TLA.FinSet.ofLawfulTSet_lawful
  refine ⟨?_, keys.mem_empty, fun s x y => keys.mem_insert x y s, keys.card_empty,
    fun s key => keys.card_insert key s,
    keys.card_nonneg, BtreeKeySets.key_index_read, BtreeKeySets.key_index_write, ?_, ?_,
    BtreeKeySets.atLeast_spec _ _ _, BtreeKeySets.mem_maxCandidates _,
    BtreeKeySets.mem_closestCandidates _, BtreeKeySets.mem_pivotCandidates _,
    BtreeKeySets.chooseKey_mem _, ?_, ?_, ?_, ?_, ?_, Nat.le_refl 2, ?_, ?_, ?_, ?_, nodes.mem_empty,
    ?_, ?_, ?_, BtreeKeySets.chooseKey_mem _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    exact keys.ext s t (fun x => Bool.eq_iff_iff.mpr (h x))
  · intro s p x
    exact BtreeKeySets.mem_filter s _ x
  · intro s p x
    exact BtreeKeySets.mem_filter s _ x
  · intro x
    simp [configuredLt]
  · intro x y _ _
    simp only [configuredLt, decide_eq_true_eq]
    omega
  · intro x y z _ _ _
    simp only [configuredLt, decide_eq_true_eq]
    omega
  · intro x y _ _ h
    have hvals : x.val ≠ y.val := fun equal => h (Fin.ext equal)
    simp only [configuredLt, decide_eq_true_eq]
    omega
  · intro x y
    simp only [configuredLt, configuredGe, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨Nat.le_of_lt h, fun equal => (Nat.ne_of_lt h) (congrArg Fin.val equal)⟩
    · rintro ⟨h, hne⟩
      have hvals : x.val ≠ y.val := fun equal => hne (Fin.ext equal)
      omega
  · refine ⟨0, ?_⟩
    change decide (0 < n) = true
    exact decide_eq_true nodeCount
  · intro s t h
    exact nodes.ext s t (fun x => Bool.eq_iff_iff.mpr (h x))
  · intro x
    change TSet.contains x (btreeTheory n k).allNodes = true ↔ decide (x.val < n) = true
    rw [TSet.toList_contains_iff, decide_eq_true_eq]
    change x ∈ OrdList.ofList.inner ((List.finRange n).map Fin.castSucc) ↔ x.val < n
    rw [(OrdList.ofList.inner_spec _).2, List.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.isLt
    · intro h
      exact ⟨⟨x.val, h⟩, by simp, Fin.ext rfl⟩
  · intro x
    change TSet.contains x (btreeTheory n k).outsideNodes = true ↔ ¬ decide (x.val < n) = true
    rw [TSet.toList_contains_iff, decide_eq_true_eq]
    change x ∈ ([Fin.last n] : List (BtreeNode n)) ↔ ¬ x.val < n
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact Nat.lt_irrefl n
    · intro h
      apply Fin.ext
      have within := x.isLt
      simp only [Fin.val_last]
      omega
  · intro s x y
    exact (nodes.mem_insert y x s).trans or_comm
  · intro s x y
    exact (nodes.mem_remove y x s).trans and_comm
  · intro p
    refine ⟨OrdList.ofList ((List.finRange (n + 1)).filter p.read), ?_⟩
    intro x
    change TSet.contains x (OrdList.ofList _) = true ↔ p.read x = true
    rw [TSet.toList_contains_iff]
    change x ∈ OrdList.ofList.inner ((List.finRange (n + 1)).filter p.read) ↔ _
    rw [(OrdList.ofList.inner_spec _).2, List.mem_filter]
    simp
  · change ¬ decide ((Fin.last n).val < n) = true
    simp
  · change ¬ decide ((2 : Fin 5).val = 0) = true
    decide
  · intro a b h
    funext x
    simpa [btreeTheory, readTable, x.isLt] using h x.castSucc (decide_eq_true x.isLt)
  · intro a b h
    funext x y
    simpa [btreeTheory, readMatrix, readTable, x.isLt, y.isLt] using
      h x.castSucc y.castSucc (decide_eq_true x.isLt) (decide_eq_true y.isLt)
  · intro a b h
    funext x y
    simpa [btreeTheory, readMatrix, readTable, x.isLt, y.isLt] using
      h x.castSucc y.castSucc (decide_eq_true x.isLt) (decide_eq_true y.isLt)
  · intro a b h
    funext x
    simpa [btreeTheory, readTable, x.isLt] using h x.castSucc (decide_eq_true x.isLt)
  · intro f
    refine ⟨fun i => f.read i.castSucc, ?_⟩
    intro x hx
    simp [btreeTheory, readTable, of_decide_eq_true hx]
  · intro x hx
    simp [readTable, of_decide_eq_true hx]
  · intro x y hx hy
    simp [readMatrix, readTable, of_decide_eq_true hx, of_decide_eq_true hy]
  · intro x y hx hy
    simp [readMatrix, readTable, of_decide_eq_true hx, of_decide_eq_true hy]
  · rfl
  · intro s
    cases s <;> simp
  · intro s t size entries
    apply List.ext_getElem size
    intro i h₁ h₂
    simpa [btreeTheory, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using entries i h₁
  · intro s h
    cases s <;> simp_all
  · intro x s
    simp only [decide_eq_true_eq, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨i, h, by simp [h]⟩
    · rintro ⟨i, h, get⟩
      exact ⟨i, h, by simpa [h] using get⟩
  · intro n s
    rfl
  · intro n s
    rfl
  · intro n s i h
    rfl
  · intro x hx
    simp [readTable, of_decide_eq_true hx]
  · intro a x s y hy
    simp [readTable, writeTable, of_decide_eq_true hy, Fin.ext_iff]
  · intro a x i v y j hy hj
    simp [readMatrix, readTable, writeMatrix, of_decide_eq_true hy,
      of_decide_eq_true hj, Fin.ext_iff]
  · intro a x i v y j hy hj
    simp [readMatrix, readTable, writeMatrix, of_decide_eq_true hy,
      of_decide_eq_true hj, Fin.ext_iff]
  · intro a x v y hy
    simp [readTable, writeTable, of_decide_eq_true hy, Fin.ext_iff]
  · intro a x y
    by_cases hx : x.val < n <;> by_cases hy : y.val < k <;>
      simp [configuredIsKey, readMatrix, readTable, hx, hy]
  · intro a x y
    by_cases hx : x.val < n <;> simp [readTable, hx, keys.mem_empty]
  · intro a x y
    by_cases hx : x.val < n <;> by_cases hy : y.val < k <;>
      simp [configuredIsKey, readMatrix, readTable, hx, hy]
  · intro a x
    by_cases hx : x.val < n <;> simp [readTable, hx]
  · intro a n1 n2 moved selected x y hx hy
    simp [readMatrix, readTable, moveValueRows, of_decide_eq_true hx, of_decide_eq_true hy]
  · intro a n1 n2 newRoot pivot lower upper selected x y hx hy
    simp [readMatrix, readTable, splitChildRows, of_decide_eq_true hx, of_decide_eq_true hy]
  · intro leaves ks cs ls key x hx
    simp [readTable, buildRoute, FinSet.mem, of_decide_eq_true hx]
  · intro leaves ks cs ls key x hx hn
    simp [readMatrix, readTable, buildRoute, descentChild, readFrom, keyAtLeast,
      configuredIsKey, FinSet.mem, of_decide_eq_true hx] at hn ⊢
    simp [hn]
  · intro route hex
    change (pickDescent route).isSome at hex
    rw [pick_descent_eq] at hex
    apply (descent_constraints_iff n k route _).mpr
    change descentConstraints route ((pickDescent route).getD _)
    rw [pick_descent_eq]
    cases chosen : chooseFiniteDescent Enumeration.allValues route with
    | none => simp [chosen] at hex
    | some result =>
      change (List.find? (fun f : NodeTable n => decide (descentConstraints route f)) Enumeration.allValues)
        = some result at chosen
      have h := List.find?_some (p := fun f : NodeTable n => decide (descentConstraints route f)) chosen
      simpa [btreeTheory, chooseFiniteDescent, chosen] using
        (of_decide_eq_true h : descentConstraints route result)
  · intro route ⟨result, solves⟩
    have h := decide_eq_true ((descent_constraints_iff n k route result).mp solves)
    change (pickDescent route).isSome = true
    rw [pick_descent_eq]
    unfold chooseFiniteDescent
    cases hsearch : List.find? (fun f : NodeTable n => decide (descentConstraints route f))
        Enumeration.allValues with
    | none =>
      exact False.elim ((List.find?_eq_none.mp hsearch) result (Enumeration.complete result) h)
    | some r => rfl
  · intro r1 r2 equiv
    have same : chooseFiniteDescent Enumeration.allValues r1 =
        chooseFiniteDescent Enumeration.allValues r2 := by
      unfold chooseFiniteDescent
      congr 1
      funext entry
      exact Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact (descent_constraints_iff n k r1 entry).symm.trans
          ((equiv entry).trans (descent_constraints_iff n k r2 entry)))
    change (pickDescent r1).getD _ = (pickDescent r2).getD _
    rw [pick_descent_eq, pick_descent_eq, same]
  · intro leaves ks cs ls key root
    rfl
  · intro a b x _
    exact Iff.rfl
  · intro a x _ _
    refine ⟨fun y => ⟨?_, ?_⟩, keys.card_empty.symm⟩
    · intro h
      exact (Bool.false_ne_true h).elim
    · intro h
      exact (keys.mem_empty y h).elim


def configuredTheory : BtreeTheory 3 2 := btreeTheory 3 2
def wideTheory : BtreeTheory 6 4 := btreeTheory 6 4

abbrev wideSorts : Instantiation :=
  { node := Fin 7, nodeSet := OrdList (Fin 7)
    key := Fin 5, keySet := OrdList (Fin 5), val := BtreeValue
    keyTable := KeyTable 6 4, childTable := ChildTable 6 4, valueTable := ValueTable 6 4
    nodeTable := NodeTable 6, routeTable := RouteTable 6, nodeStack := List (Fin 7) }

theorem configuredAssumptions : BtreeAssumptions configuredTheory :=
  btreeAssumptions 3 2 (by decide)

theorem wideAssumptions : BtreeAssumptions wideTheory :=
  btreeAssumptions 6 4 (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (BtreeAssumptions configuredTheory) :=
  ⟨configuredAssumptions⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (BtreeAssumptions wideTheory) :=
  ⟨wideAssumptions⟩

private def boundedIndexDecision (bound : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, 0 ≤ i → i < bound → p i) := by
  refine decidable_of_iff (∀ n : Fin bound.toNat, p (n.val : Int)) ?_
  constructor
  · intro all i nonnegative within
    have index : i.toNat < bound.toNat := by omega
    simpa [Int.toNat_of_nonneg nonnegative] using all ⟨i.toNat, index⟩
  · intro covers n
    have within := n.isLt
    exact covers n.val (by omega) (by omega)

instance {n k : Nat} (th : BtreeTheory n k) : Decidable (key_index_write th) := by
  change Decidable (∀ (s : OrdList (BtreeKey k)) (i : Int), 0 ≤ i → i < FinSet.card s →
    FinSet.mem (th.keyAt s i) s ∧ th.keyIndex s (th.keyAt s i) = i)
  letI (s : OrdList (BtreeKey k)) := boundedIndexDecision (FinSet.card s)
    (fun i => FinSet.mem (th.keyAt s i) s ∧ th.keyIndex s (th.keyAt s i) = i)
  infer_instance
