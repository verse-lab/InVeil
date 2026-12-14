/-! Executable support for `HotStuff.lean`. The validation profile (`instance.toml`) is the TLC run
    `reference/tlc/MC_p2b5r4.cfg`: blocks `Fin 5` (TLC's b1..b5), nodes `Fin 2` (n1 correct, n2
    faulty), the quorums the sets of nodes containing n1 (`CQuorum`), and the functions in
    [Blocks -> Blocks] vectors `Vector (Fin 5) 5`. The four-block instances (`MC_n4b4r4.cfg`) take
    nodes `Fin 4`, node 3 the faulty one, and the quorums every set of at least three nodes
    (`Quorum (Fin 4)`). `AncestorOf` is the reflexive-transitive closure of the vector's function,
    decided by following parents at most `n` times. -/

/-- TLC's `Rounds <- MCRounds`, `MCRounds == -1..MaxRound` with `MaxRound = 4`: the rounds
`Propose` may give a block in the finite run. -/
def roundsWindow : List Int := [-1, 0, 1, 2, 3, 4]

/-- The choice of `r \in Rounds` in `Propose`, taken over `roundsWindow`. The list is partial
(`PartialCandidates`): it holds exactly the rounds of `roundsWindow` that satisfy the choice, so the
search makes the choices TLC makes with `Rounds` overridden, and no others. -/
instance (priority := high + 300) proposeRoundCandidates (lo : Int) :
    MultiExtractor.PartialCandidates (fun r : Int => (r ≥ 0 ∨ r = -1) ∧ r > lo) where
  find _ := roundsWindow.filter fun r => decide ((r ≥ 0 ∨ r = -1) ∧ r > lo)
  find_then x h := by simpa using (List.mem_filter.mp h).2

/-- `CNodes = {n1, n2, n3}`: nodes 0, 1 and 2; node 3 is `FNodes = {n4}`. -/
def cnodes4 (n : Fin 4) : Bool := decide (n.val < 3)

/-- `CNodes = {n1, ..., n4}`, `FNodes = {}` (`reference/tlc/MC_n4f0b4r3.cfg`'s nodes). -/
def cnodesAll (_ : Fin 4) : Bool := true

namespace ParentMaps

/-! Functions `Fin n → Fin n` as vectors, and their reflexive-transitive closure. -/

variable {n : Nat}

abbrev PMap (n : Nat) := Vector (Fin n) n

/-- The checker hashes states: a vector hashes as its array. -/
instance : Hashable (PMap n) := ⟨fun m => hash m.toArray⟩

/-- `m[c]`. -/
def get (m : PMap n) (c : Fin n) : Fin n := m[c]
/-- `[m EXCEPT ![b] = p]`. -/
def set (m : PMap n) (b p : Fin n) : PMap n := m.set b p
/-- `[b \in Blocks |-> b]`. -/
def identity : PMap n := Vector.ofFn id

/-- `b` is reached from `c` by `k` steps of `m`, for some `k`: Tree.tla's `Ancestor(b, c)`. -/
def Reach (m : PMap n) (b c : Fin n) : Prop := ∃ k : Nat, (get m)^[k] c = b

/-- The executable test: some `k ≤ n` reaches `b`. -/
def ancestorOf (m : PMap n) (b c : Fin n) : Bool :=
  (List.range (n + 1)).any fun k => decide ((get m)^[k] c = b)

/-- Pigeonhole: a block reached from `c` is reached within `n` steps. -/
theorem reach_bounded (f : Fin n → Fin n) (b c : Fin n) (k : Nat) (h : f^[k] c = b) :
    ∃ k' ≤ n, f^[k'] c = b := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ n
    · exact ⟨k, hk, h⟩
    · -- Among f^[0] c, ..., f^[n] c two coincide: f^[i] c = f^[j] c with i < j ≤ n.
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => f^[i.val] c) hcard
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · -- i < j: f^[k] c = f^[k - (j - i)] c
        have hjk : j.val ≤ k := by omega
        have : f^[k] c = f^[k - (j.val - i.val)] c := by
          have e1 : k = (k - j.val) + j.val := by omega
          have e2 : k - (j.val - i.val) = (k - j.val) + i.val := by omega
          rw [e1, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← e2]
          congr 1; omega
        exact ih _ (by omega) (this ▸ h)
      · have hjk : i.val ≤ k := by omega
        have : f^[k] c = f^[k - (i.val - j.val)] c := by
          have e1 : k = (k - i.val) + i.val := by omega
          have e2 : k - (i.val - j.val) = (k - i.val) + j.val := by omega
          rw [e1, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← e2]
          congr 1; omega
        exact ih _ (by omega) (this ▸ h)

theorem ancestorOf_iff (m : PMap n) (b c : Fin n) : ancestorOf m b c = true ↔ Reach m b c := by
  unfold ancestorOf Reach
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
    exact ⟨k, of_decide_eq_true hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k', hk', h'⟩ := reach_bounded _ b c k hk
    exact List.any_eq_true.mpr ⟨k', List.mem_range.mpr (by omega), decide_eq_true h'⟩

theorem get_set_same (m : PMap n) (b p : Fin n) : get (set m b p) b = p := by
  simp [get, set]

theorem get_set_other (m : PMap n) (b p c : Fin n) (h : c ≠ b) : get (set m b p) c = get m c := by
  have hv : (b : Nat) ≠ c := fun e => h (Fin.ext e.symm)
  simp [get, set, hv]

theorem get_identity (b : Fin n) : get identity b = b := by
  simp [get, identity]

theorem reach_unfold (m : PMap n) (b c : Fin n) : Reach m b c ↔ b = c ∨ Reach m b (get m c) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk.symm
    | succ k => exact Or.inr ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  · rintro (h | ⟨k, hk⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem iterate_root (f : Fin n → Fin n) (c : Fin n) (h : f c = c) (k : Nat) : f^[k] c = c :=
  Function.iterate_fixed h k

theorem reach_root (m : PMap n) (b c : Fin n) (h : get m c = c) : Reach m b c ↔ b = c := by
  constructor
  · rintro ⟨k, hk⟩
    rw [iterate_root _ c h k] at hk
    exact hk.symm
  · rintro rfl
    exact ⟨0, rfl⟩

theorem reach_trans (m : PMap n) (a b c : Fin n) (h1 : Reach m a b) (h2 : Reach m b c) :
    Reach m a c := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k1 + k2, Function.iterate_add_apply _ _ _ _⟩

/-- While the walk from `c` in `m` avoids `b`, it is the same walk in `[m EXCEPT ![b] = p]`. -/
theorem iterate_set_of_avoid (m : PMap n) (b p c : Fin n) (j : Nat)
    (h : ∀ i < j, (get m)^[i] c ≠ b) : ∀ i ≤ j, (get (set m b p))^[i] c = (get m)^[i] c := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact get_set_other _ _ _ _ (h i (by omega))

theorem reach_set_other (m : PMap n) (b p x c : Fin n) (h : ¬ Reach m b c) :
    Reach (set m b p) x c ↔ Reach m x c := by
  have hall : ∀ i, (get (set m b p))^[i] c = (get m)^[i] c := fun i =>
    iterate_set_of_avoid m b p c (i + 1) (fun i' _ he => h ⟨i', he⟩) i (by omega)
  simp only [Reach, hall]

theorem reach_set_root (m : PMap n) (b p x c : Fin n) (hb : get m b = b) :
    Reach (set m b p) x c ↔ Reach m x c ∨ (Reach m b c ∧ Reach (set m b p) x p) := by
  by_cases hbc : Reach m b c
  · classical
    -- j: the first step at which the walk from c in m reaches b.
    let j := Nat.find hbc
    have hj : (get m)^[j] c = b := Nat.find_spec hbc
    have hbefore : ∀ i < j, (get m)^[i] c ≠ b := fun i hi => Nat.find_min hbc hi
    have hsame := iterate_set_of_avoid m b p c j hbefore
    have hjp : (get (set m b p))^[j + 1] c = p := by
      rw [Function.iterate_succ_apply', hsame j le_rfl, hj, get_set_same]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hkj : k ≤ j
      · exact Or.inl ⟨k, by rw [← hsame k hkj]; exact hk⟩
      · refine Or.inr ⟨hbc, k - (j + 1), ?_⟩
        have hk' : (get (set m b p))^[k - (j + 1)] ((get (set m b p))^[j + 1] c) = x := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hk
        rw [hjp] at hk'; exact hk'
    · rintro (⟨k, hk⟩ | ⟨_, ⟨k, hk⟩⟩)
      · by_cases hkj : k ≤ j
        · exact ⟨k, by rw [hsame k hkj]; exact hk⟩
        · -- past b the walk in m stays at b, so x = b, reached at step j in the new map.
          have hx : (get m)^[k] c = b := by
            have : k = (k - j) + j := by omega
            rw [this, Function.iterate_add_apply, hj, iterate_root _ b hb]
          refine ⟨j, ?_⟩
          rw [hsame j le_rfl, hj, ← hx, hk]
      · refine ⟨k + (j + 1), ?_⟩
        rw [Function.iterate_add_apply, hjp, hk]
  · rw [reach_set_other m b p x c hbc]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hbc)⟩

end ParentMaps

/-- The functions in [Blocks -> Blocks] for four blocks. -/
abbrev ParentMap4 := ParentMaps.PMap 4
/-- The functions in [Blocks -> Blocks] for five blocks. -/
abbrev ParentMap5 := ParentMaps.PMap 5

open ParentMaps in
abbrev ConfiguredTheory := Theory (Fin 4) (Fin 4) (Quorum (Fin 4)) (PMap 4)

open ParentMaps in
/-- The theory of the four-block instances (`CNodes` given), with `gen` block 0. -/
abbrev theoryOf (cnodes : Fin 4 → Bool) : ConfiguredTheory :=
  { CNodes := cnodes, gen := 0, get := get, set := set, identity := identity,
    AncestorOf := ancestorOf }

/-- `MC_n4b4r4.cfg`: `CNodes = {n1, n2, n3}`, `FNodes = {n4}`. -/
abbrev n4b4r4Theory : ConfiguredTheory := theoryOf cnodes4
/-- `CNodes = {n1, ..., n4}`, `FNodes = {}`, rounds -1..4. -/
abbrev n4f0b4r4Theory : ConfiguredTheory := theoryOf cnodesAll

/-- The instance satisfies the model's assumptions. -/
theorem assumptions_n4b4r4 :
    Assumptions (ρ := ConfiguredTheory) (Fin 4) (Fin 4) (Quorum (Fin 4)) ParentMap4 n4b4r4Theory := by
  refine ⟨by decide, by decide, ParentMaps.get_set_same, ParentMaps.get_set_other,
    ParentMaps.get_identity, ?_, ?_, ?_, ?_, ?_⟩
  · intro m b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_unfold m b c
  · intro m b c h; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_root m b c h
  · intro m a b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_trans m a b c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_other m b p x c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_root m b p x c

theorem assumptions_n4f0b4r4 :
    Assumptions (ρ := ConfiguredTheory) (Fin 4) (Fin 4) (Quorum (Fin 4)) ParentMap4 n4f0b4r4Theory := by
  refine ⟨by decide, by decide, ParentMaps.get_set_same, ParentMaps.get_set_other,
    ParentMaps.get_identity, ?_, ?_, ?_, ?_, ?_⟩
  · intro m b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_unfold m b c
  · intro m b c h; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_root m b c h
  · intro m a b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_trans m a b c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_other m b p x c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_root m b p x c

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 4) (Fin 4) (Quorum (Fin 4)) ParentMap4 n4b4r4Theory) :=
  ⟨assumptions_n4b4r4⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 4) (Fin 4) (Quorum (Fin 4)) ParentMap4 n4f0b4r4Theory) :=
  ⟨assumptions_n4f0b4r4⟩

/-- The quorums of `MC_p2b5r4.cfg`, the sets of nodes containing the correct n1 (node 0):
quorum 0 is {n1} and quorum 1 is {n1, n2}. -/
abbrev CQuorum := Fin 2

/-- Membership of node `n` (n1 = 0, n2 = 1) in a `CQuorum`. -/
def cquorumMem (q : CQuorum) (n : Fin 2) : Prop := n.val = 0 ∨ q.val = 1

instance cquorumMembership : Membership (Fin 2) CQuorum := ⟨cquorumMem⟩

instance (n : Fin 2) (q : CQuorum) : Decidable (n ∈ q) :=
  inferInstanceAs (Decidable (n.val = 0 ∨ q.val = 1))

/-- `CNodes = {n1}`, `FNodes = {n2}`. -/
def cnodes1 (n : Fin 2) : Bool := decide (n.val = 0)

open ParentMaps in
abbrev ConfiguredTheoryP2B5 := Theory (Fin 5) (Fin 2) CQuorum (PMap 5)

open ParentMaps in
/-- The theory of `MC_p2b5r4.cfg`, with `gen` block 0. -/
abbrev p2b5r4Theory : ConfiguredTheoryP2B5 :=
  { CNodes := cnodes1, gen := 0, get := get, set := set, identity := identity,
    AncestorOf := ancestorOf }

theorem assumptions_p2b5r4 :
    Assumptions (ρ := ConfiguredTheoryP2B5) (Fin 5) (Fin 2) CQuorum ParentMap5 p2b5r4Theory := by
  refine ⟨by decide, by decide, ParentMaps.get_set_same, ParentMaps.get_set_other,
    ParentMaps.get_identity, ?_, ?_, ?_, ?_, ?_⟩
  · intro m b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_unfold m b c
  · intro m b c h; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_root m b c h
  · intro m a b c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_trans m a b c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_other m b p x c
  · intro m b p x c; simp only [ParentMaps.ancestorOf_iff]; exact ParentMaps.reach_set_root m b p x c

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheoryP2B5) (Fin 5) (Fin 2) CQuorum ParentMap5 p2b5r4Theory) :=
  ⟨assumptions_p2b5r4⟩
