import VeilRefinement.Frontend
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find

namespace MisraReachabilityEncoding

/-- The source's nonempty sequence of adjacent nodes. -/
def IsPathFromTo {α : Type} (edge : α → α → Prop) (path : List α) (source target : α) : Prop :=
  path ≠ [] ∧ path.head? = some source ∧ path.getLast? = some target ∧
    ∀ (i : Nat) (h : i + 1 < path.length),
      edge (path[i]'(Nat.lt_of_succ_lt h)) path[i + 1]

theorem existsPath_iff_reflTransGen {α : Type} {edge : α → α → Prop} {source target : α} :
    (∃ path, IsPathFromTo edge path source target) ↔ Relation.ReflTransGen edge source target := by
  constructor
  · rintro ⟨path, hne, hsource, htarget, hadjacent⟩
    have hchain : List.IsChain edge path := List.isChain_iff_getElem.mpr hadjacent
    have hp := List.relationReflTransGen_of_exists_isChain path hchain hne
    rw [List.head?_eq_some_head hne] at hsource
    rw [List.getLast?_eq_some_getLast hne] at htarget
    cases hsource
    cases htarget
    exact hp
  · intro h
    obtain ⟨path, hne, hchain, hsource, htarget⟩ :=
      List.exists_isChain_ne_nil_of_relationReflTransGen h
    exact ⟨path, hne, by simp [List.head?_eq_some_head hne, hsource],
      by simp [List.getLast?_eq_some_getLast hne, htarget],
      List.isChain_iff_getElem.mp hchain⟩

/-- The abstract immutable reachability predicate is exactly the source's
    quantified finite-path predicate. -/
theorem reachable_iff_existsPath {α : Type} {edge : α → α → Prop} {root : α}
    {reachable : α → Prop} {distance : α → Nat}
    (root_reachable : reachable root)
    (closed : ∀ x y, reachable x → edge x y → reachable y)
    (predecessor : ∀ y, reachable y → y ≠ root →
      ∃ x, reachable x ∧ edge x y ∧ distance x < distance y) (target : α) :
    reachable target ↔ ∃ path, IsPathFromTo edge path root target := by
  rw [existsPath_iff_reflTransGen]
  constructor
  · intro ht
    induction target using (measure distance).wf.induction with
    | h target ih =>
      by_cases h : target = root
      · subst target
        exact .refl
      · obtain ⟨x, hx, edge_xy, shorter⟩ := predecessor target ht h
        exact .tail (ih x shorter hx) edge_xy
  · intro h
    induction h with
    | refl => exact root_reachable
    | tail _ e ih => exact closed _ _ ih e

private inductive ReachesIn {α : Type} (edge : α → α → Prop) (root : α) : Nat → α → Prop
  | root : ReachesIn edge root 0 root
  | step {length x y} : ReachesIn edge root length x → edge x y → ReachesIn edge root (length + 1) y

private theorem reachesIn_iff_reflTransGen {α : Type} {edge : α → α → Prop} {root target : α} :
    (∃ length, ReachesIn edge root length target) ↔ Relation.ReflTransGen edge root target := by
  constructor
  · rintro ⟨_, h⟩
    induction h with
    | root => exact .refl
    | step _ e ih => exact .tail ih e
  · intro h
    induction h with
    | refl => exact ⟨0, .root⟩
    | tail _ e ih =>
      obtain ⟨length, hlength⟩ := ih
      exact ⟨length + 1, .step hlength e⟩

/-- The rank assumptions are satisfiable for every source graph. Choose the
    minimum number of edges of a path from the root and use zero outside its
    reachable set. -/
theorem exists_distance {α : Type} (edge : α → α → Prop) (root : α) :
    ∃ distance : α → Nat,
      ∀ y, (∃ path, IsPathFromTo edge path root y) → y ≠ root →
        ∃ x, (∃ path, IsPathFromTo edge path root x) ∧ edge x y ∧ distance x < distance y := by
  classical
  let distance (node : α) : Nat :=
    if h : ∃ length, ReachesIn edge root length node then Nat.find h else 0
  refine ⟨distance, ?_⟩
  intro y hy hy_ne
  have exists_length := reachesIn_iff_reflTransGen.mpr (existsPath_iff_reflTransGen.mp hy)
  have shortest : ReachesIn edge root (distance y) y := by
    simpa only [distance, dite_eq_left exists_length] using Nat.find_spec exists_length
  generalize distance y = length at shortest
  cases shortest with
  | root => exact (hy_ne rfl).elim
  | @step predecessor_length x _ hlength hxy =>
    have exists_predecessor_length : ∃ length, ReachesIn edge root length x :=
      ⟨predecessor_length, hlength⟩
    refine ⟨x, existsPath_iff_reflTransGen.mpr
      (reachesIn_iff_reflTransGen.mp exists_predecessor_length), hxy, ?_⟩
    have hmin := Nat.find_min' exists_predecessor_length hlength
    simp only [distance, dite_eq_left exists_predecessor_length]
    omega

end MisraReachabilityEncoding

#print axioms MisraReachabilityEncoding.reachable_iff_existsPath
#print axioms MisraReachabilityEncoding.exists_distance
