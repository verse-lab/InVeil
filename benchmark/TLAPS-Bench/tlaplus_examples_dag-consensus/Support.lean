-- Finite executable interpretation.
namespace SailfishExecutableDag

open TLA (FinSet)

abbrev NodeRound (N : Type) := N × Nat
abbrev RoundEdge (N : Type) := NodeRound N × NodeRound N

structure SparseDag (N : Type) [Ord N] where
  genesis : Bool
  vertices : OrdList (NodeRound N)
  genesisEdges : OrdList (NodeRound N)
  outgoingGenesis : OrdList (NodeRound N)
  genesisLoop : Bool
  roundEdges : OrdList (RoundEdge N)
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

variable {N : Type} [Ord N] [Std.TransOrd N] [Std.LawfulEqOrd N] [DecidableEq N]

local instance {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    FinSet α (OrdList α) := TLA.FinSet.ofLawfulTSet

def initial : SparseDag N := ⟨true, FinSet.empty, FinSet.empty, FinSet.empty, false, FinSet.empty⟩

def hasVertex (g : SparseDag N) (n : N) (r : Nat) : Bool :=
  FinSet.mem (n, r) g.vertices

def hasGenesisEdge (g : SparseDag N) (n : N) (r : Nat) : Bool :=
  FinSet.mem (n, r) g.genesisEdges

def fromGenesis (g : SparseDag N) (n : N) (r : Nat) : Bool :=
  FinSet.mem (n, r) g.outgoingGenesis

def hasEdge (g : SparseDag N) (src : N) (fromRound : Nat) (dst : N) (toRound : Nat) : Bool :=
  FinSet.mem ((src, fromRound), (dst, toRound)) g.roundEdges

def start (g : SparseDag N) (self : N) : SparseDag N :=
  { g with vertices := FinSet.insert (self, 1) g.vertices,
           genesisEdges := FinSet.insert (self, 1) g.genesisEdges }

def advance (g : SparseDag N) (self : N) (r : Nat) (delivered : OrdList N) : SparseDag N :=
  { g with vertices := FinSet.insert (self, r) g.vertices,
           roundEdges := (TSet.toList delivered).foldl
             (fun edges child => FinSet.insert ((self, r), (child, r - 1)) edges) g.roundEdges }

theorem ext (g h : SparseDag N) (genesis : g.genesis ↔ h.genesis)
    (vertices : ∀ n r, hasVertex g n r ↔ hasVertex h n r)
    (genesisEdges : ∀ n r, hasGenesisEdge g n r ↔ hasGenesisEdge h n r)
    (outgoingGenesis : ∀ n r, fromGenesis g n r ↔ fromGenesis h n r)
    (genesisLoop : g.genesisLoop ↔ h.genesisLoop)
    (edges : ∀ n r m k, hasEdge g n r m k ↔ hasEdge h n r m k) : g = h := by
  have gEq := Bool.eq_iff_iff.mpr genesis
  have vEq := TLA.FinSet.ofLawfulTSet_lawful.ext g.vertices h.vertices
    (fun (n, r) => Bool.eq_iff_iff.mpr (vertices n r))
  have geEq := TLA.FinSet.ofLawfulTSet_lawful.ext g.genesisEdges h.genesisEdges
    (fun (n, r) => Bool.eq_iff_iff.mpr (genesisEdges n r))
  have ogEq := TLA.FinSet.ofLawfulTSet_lawful.ext g.outgoingGenesis h.outgoingGenesis
    (fun (n, r) => Bool.eq_iff_iff.mpr (outgoingGenesis n r))
  have glEq := Bool.eq_iff_iff.mpr genesisLoop
  have eEq := TLA.FinSet.ofLawfulTSet_lawful.ext g.roundEdges h.roundEdges
    (fun ((n, r), (m, k)) => Bool.eq_iff_iff.mpr (edges n r m k))
  cases g
  cases h
  congr

theorem initial_spec : (initial (N := N)).genesis ∧
    (∀ n r, ¬ hasVertex (initial (N := N)) n r ∧ ¬ hasGenesisEdge (initial (N := N)) n r) ∧
    (∀ n r m k, ¬ hasEdge (initial (N := N)) n r m k) ∧
    (∀ n r, ¬ fromGenesis (initial (N := N)) n r) ∧ ¬ (initial (N := N)).genesisLoop := by
  refine ⟨rfl, fun n r => ⟨?_, ?_⟩, (fun n r m k => ?_), (fun n r => ?_), by simp [initial]⟩
  · exact TLA.FinSet.ofLawfulTSet_lawful.mem_empty (n, r)
  · exact TLA.FinSet.ofLawfulTSet_lawful.mem_empty (n, r)
  · exact TLA.FinSet.ofLawfulTSet_lawful.mem_empty ((n, r), (m, k))
  · exact TLA.FinSet.ofLawfulTSet_lawful.mem_empty (n, r)

theorem start_vertex (g : SparseDag N) (self n : N) (r : Nat) :
    hasVertex (start g self) n r ↔ hasVertex g n r ∨ (n = self ∧ r = 1) := by
  exact (TLA.FinSet.ofLawfulTSet_lawful.mem_insert (n, r) (self, 1) g.vertices).trans
    (by rw [Prod.mk.injEq]; exact or_comm)

theorem start_edge (g : SparseDag N) (self n : N) (r : Nat) :
    hasGenesisEdge (start g self) n r ↔ hasGenesisEdge g n r ∨ (n = self ∧ r = 1) := by
  exact (TLA.FinSet.ofLawfulTSet_lawful.mem_insert (n, r) (self, 1) g.genesisEdges).trans
    (by rw [Prod.mk.injEq]; exact or_comm)

theorem advance_vertex (g : SparseDag N) (self : N) (r : Nat) (d : OrdList N) (n : N) (k : Nat) :
    hasVertex (advance g self r d) n k ↔ hasVertex g n k ∨ (n = self ∧ k = r) := by
  exact (TLA.FinSet.ofLawfulTSet_lawful.mem_insert (n, k) (self, r) g.vertices).trans
    (by rw [Prod.mk.injEq]; exact or_comm)

private theorem mem_insert_delivered (self : N) (r : Nat) (children : List N)
    (es : OrdList (RoundEdge N)) (e : RoundEdge N) :
    FinSet.mem e (children.foldl
      (fun edges child => FinSet.insert ((self, r), (child, r - 1)) edges) es) ↔
    FinSet.mem e es ∨ ∃ child ∈ children, e = ((self, r), (child, r - 1)) := by
  induction children generalizing es with
  | nil => simp
  | cons child children ih =>
    rw [List.foldl_cons, ih, TLA.FinSet.ofLawfulTSet_lawful.mem_insert]
    constructor
    · rintro ((same | old) | ⟨c, hc, same⟩)
      · exact Or.inr ⟨child, by simp, same⟩
      · exact Or.inl old
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, same⟩
    · rintro (old | ⟨c, hc, same⟩)
      · exact Or.inl (Or.inr old)
      · rcases List.mem_cons.mp hc with rfl | other
        · exact Or.inl (Or.inl same)
        · exact Or.inr ⟨c, other, same⟩

theorem advance_edge (g : SparseDag N) (self : N) (r : Nat) (d : OrdList N)
    (n : N) (i : Nat) (m : N) (j : Nat) :
    hasEdge (advance g self r d) n i m j ↔
      hasEdge g n i m j ∨ (n = self ∧ i = r ∧ j = r - 1 ∧ TSet.contains m d) := by
  rw [hasEdge, advance, mem_insert_delivered]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, hc, same⟩
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨⟨hn, hi⟩, hc', hj⟩
    subst c
    exact ⟨hn, hi, hj, (TSet.toList_contains_iff _ _).mpr hc⟩
  · rintro ⟨rfl, rfl, rfl, hc⟩
    exact ⟨m, (TSet.toList_contains_iff _ _).mp hc, rfl⟩

def CheckedType (g : SparseDag N) : Prop :=
  (∀ (nr : NodeRound N), nr ∈ g.vertices.val →
    nr.2 ≠ 0 ∧ (g.genesis ∧ hasGenesisEdge g nr.1 nr.2 → nr.2 = 1) ∧
    ∀ (mk : NodeRound N), mk ∈ g.vertices.val →
        hasEdge g nr.1 nr.2 mk.1 mk.2 → mk.2 + 1 = nr.2) ∧
  (∀ (nr : NodeRound N), nr ∈ g.genesisEdges.val → hasVertex g nr.1 nr.2 ∧ g.genesis) ∧
  (∀ (edge : RoundEdge N), edge ∈ g.roundEdges.val →
      hasVertex g edge.1.1 edge.1.2 ∧ hasVertex g edge.2.1 edge.2.2) ∧
  (∀ (nr : NodeRound N), nr ∈ g.outgoingGenesis.val → g.genesis ∧ hasVertex g nr.1 nr.2) ∧
  (g.genesisLoop → g.genesis)

instance (g : SparseDag N) : Decidable (CheckedType g) := by
  unfold CheckedType
  infer_instance

theorem checkedType_iff (g : SparseDag N) :
    CheckedType g ↔
    (∀ n r, hasVertex g n r → r ≠ 0 ∧ (g.genesis ∧ hasGenesisEdge g n r → r = 1) ∧
      (∀ m k, hasVertex g m k ∧ hasEdge g n r m k → k + 1 = r)) ∧
    (∀ n r, hasGenesisEdge g n r → hasVertex g n r ∧ g.genesis) ∧
    (∀ n r m k, hasEdge g n r m k → hasVertex g n r ∧ hasVertex g m k) ∧
    (∀ n r, fromGenesis g n r → g.genesis ∧ hasVertex g n r) ∧
    (g.genesisLoop → g.genesis) := by
  have vertices (n : N) (r : Nat) : hasVertex g n r ↔ (n,r) ∈ g.vertices.val :=
    TSet.toList_contains_iff (n,r) g.vertices
  have starts (n : N) (r : Nat) : hasGenesisEdge g n r ↔ (n,r) ∈ g.genesisEdges.val :=
    TSet.toList_contains_iff (n,r) g.genesisEdges
  have edges (n m : N) (r k : Nat) : hasEdge g n r m k ↔ ((n,r),(m,k)) ∈ g.roundEdges.val :=
    TSet.toList_contains_iff ((n,r),(m,k)) g.roundEdges
  have incoming (n : N) (r : Nat) : fromGenesis g n r ↔ (n,r) ∈ g.outgoingGenesis.val :=
    TSet.toList_contains_iff (n,r) g.outgoingGenesis
  constructor
  · rintro ⟨vv, gg, ee, ii, loop⟩
    refine ⟨?_, ?_, ?_, ?_, loop⟩
    · intro n r existsV
      obtain ⟨positive, one, lower⟩ := vv (n,r) ((vertices n r).mp existsV)
      exact ⟨positive, one, fun m k pair => lower (m,k) ((vertices m k).mp pair.1) pair.2⟩
    · intro n r existsE
      exact gg (n,r) ((starts n r).mp existsE)
    · intro n r m k existsE
      exact ee ((n,r),(m,k)) ((edges n m r k).mp existsE)
    · intro n r existsE
      exact ii (n,r) ((incoming n r).mp existsE)
  · rintro ⟨vv, gg, ee, ii, loop⟩
    refine ⟨?_, ?_, ?_, ?_, loop⟩
    · intro (n,r) inside
      obtain ⟨positive, one, lower⟩ := vv n r ((vertices n r).mpr inside)
      exact ⟨positive, one, fun (m,k) inSet has => lower m k ⟨(vertices m k).mpr inSet, has⟩⟩
    · intro (n,r) inside
      exact gg n r ((starts n r).mpr inside)
    · intro ((n,r),(m,k)) inside
      exact ee n r m k ((edges n m r k).mpr inside)
    · intro (n,r) inside
      exact ii n r ((incoming n r).mpr inside)

end SailfishExecutableDag

namespace SailfishFiniteClosure

variable {V : Type} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] [DecidableEq V]

def ClosedIn (vertices : OrdList V) (edge : V → V → Prop) (s : OrdList V) : Prop :=
  ∀ a ∈ TSet.toList s, ∀ b ∈ TSet.toList vertices, edge a b → b ∈ TSet.toList s

instance (vertices : OrdList V) (edge : V → V → Prop) [DecidableRel edge] (s : OrdList V) :
    Decidable (ClosedIn vertices edge s) := by
  unfold ClosedIn
  infer_instance

def descendantsWithRoot (vertices : OrdList V) (edge : V → V → Prop)
    [DecidableRel edge] (root : V) : OrdList V :=
  TSet.filter vertices fun x => decide
    (∀ s ∈ vertices.sublists, root ∈ TSet.toList s → ClosedIn vertices edge s → x ∈ TSet.toList s)

private theorem filter_mem (xs : OrdList V) (p : V → Bool) (x : V) :
    x ∈ TSet.toList (TSet.filter xs p) ↔ x ∈ TSet.toList xs ∧ p x := by
  exact List.mem_filter

theorem mem_descendantsWithRoot (vertices : OrdList V) (edge : V → V → Prop)
    [DecidableRel edge] (root x : V) (root_mem : root ∈ TSet.toList vertices)
    (edge_target : ∀ a b, edge a b → b ∈ TSet.toList vertices) :
    x ∈ TSet.toList (descendantsWithRoot vertices edge root) ↔
      (∀ s : OrdList V, root ∈ TSet.toList s →
        (∀ a b, a ∈ TSet.toList s → edge a b → b ∈ TSet.toList s) → x ∈ TSet.toList s) := by
  simp only [descendantsWithRoot, filter_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨_, common⟩ s root_mem_s closed
    let bounded := TSet.filter vertices fun a => TSet.contains a s
    have in_bounded (a : V) :
        a ∈ TSet.toList bounded ↔ a ∈ TSet.toList vertices ∧ a ∈ TSet.toList s := by
      simp only [bounded, filter_mem, TSet.toList_contains_iff]
    have subset : bounded ∈ vertices.sublists := by
      change bounded ∈ TSet.subsets vertices
      apply (TSet.subsets_iff bounded vertices).mpr
      intro a ha
      rw [TSet.toList_contains_iff] at ha ⊢
      exact ((in_bounded a).mp ha).1
    have root_bounded := (in_bounded root).mpr ⟨root_mem, root_mem_s⟩
    have closed_bounded : ClosedIn vertices edge bounded := by
      intro a ha b hb hab
      exact (in_bounded b).mpr ⟨hb, closed a b ((in_bounded a).mp ha).2 hab⟩
    exact ((in_bounded x).mp (common bounded subset root_bounded closed_bounded)).2
  · intro common
    have x_mem : x ∈ TSet.toList vertices :=
      common vertices root_mem (fun a b _ hab => edge_target a b hab)
    refine ⟨x_mem, ?_⟩
    intro s _ root_s closed
    exact common s root_s (fun a b ha hab => closed a ha b (edge_target a b hab) hab)

end SailfishFiniteClosure

namespace SailfishExecutableOrdering

variable {V : Type} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] [DecidableEq V]

def choose (fallback : V) (s : OrdList V) : V :=
  s.val.head?.getD fallback

def order (s : OrdList V) : List V := s.val.reverse

theorem choose_mem (fallback : V) (s : OrdList V) (h : ∃ x, TSet.contains x s) :
    TSet.contains (choose fallback s) s := by
  obtain ⟨x, hx⟩ := h
  rw [TSet.toList_contains_iff] at hx ⊢
  change x ∈ s.val at hx
  change choose fallback s ∈ s.val
  cases hs : s.val with
  | nil => simp [hs] at hx
  | cons first rest => simp [choose, hs]

theorem order_eq (fallback : V) (s : OrdList V) (q : List V) :
    q = order s ↔
      ((¬ ∃ x, TSet.contains x s) ∧ q = []) ∨
      ((∃ x, TSet.contains x s) ∧
        ∃ earlier, earlier = order (TSet.remove (choose fallback s) s) ∧
          q = earlier ++ [choose fallback s]) := by
  cases hs : s.val with
  | nil =>
    have hEmpty : ¬ ∃ x, TSet.contains x s := by
      rintro ⟨x,hx⟩
      rw [TSet.toList_contains_iff] at hx
      change x ∈ s.val at hx
      simp [hs] at hx
    simp [order, hs, hEmpty]
  | cons h tail =>
    have hMem : ∃ x, TSet.contains x s := by
      refine ⟨h, (TSet.toList_contains_iff _ _).mpr ?_⟩
      change h ∈ s.val
      simp [hs]
    have hChoose : choose fallback s = h := by simp [choose, hs]
    have hRemove : (TSet.remove (choose fallback s) s).val = tail := by
      change OrdList.sortedRemove (choose fallback s) s.val = tail
      rw [hChoose, hs]
      simp [OrdList.sortedRemove, Std.ReflOrd.compare_self]
    rw [hChoose] at hRemove
    simp [order, hs, hMem, hChoose, hRemove, List.reverse_cons]

end SailfishExecutableOrdering

namespace SailfishExecutableLinearization

variable {V : Type}

structure Rule (V : Type) where
  present : V → Bool
  genesis : V
  previous : V → V
  middle : V → List V

inductive Derivation (rule : Rule V) : V → List V → List V → Prop where
  | genesis (here : rule.present rule.genesis) :
      Derivation rule rule.genesis [rule.genesis] []
  | step {v trail q} (here : rule.present v) (other : v ≠ rule.genesis) :
      Derivation rule (rule.previous v) trail q →
      Derivation rule v (v :: trail) (q ++ rule.middle v ++ [v])

theorem Derivation.deterministic {rule : Rule V} {v : V} {path₁ q₁ path₂ q₂ : List V}
    (one : Derivation rule v path₁ q₁) (two : Derivation rule v path₂ q₂) :
    path₁ = path₂ ∧ q₁ = q₂ := by
  induction one generalizing path₂ q₂ with
  | genesis _ =>
    cases two with
    | genesis _ => exact ⟨rfl, rfl⟩
    | step _ other _ => exact (other rfl).elim
  | step _ other _ ih =>
    cases two with
    | genesis _ => exact (other rfl).elim
    | step _ _ inner =>
      obtain ⟨rfl,rfl⟩ := ih inner
      exact ⟨rfl,rfl⟩

theorem Derivation.outputAtMost {rule : Rule V} {v target : V} {path q : List V}
    (run : Derivation rule v path q) (member : target ∈ path) :
    ∃ trail log, Derivation rule target trail log ∧ log.length ≤ q.length := by
  induction run with
  | genesis here =>
    have same : target = rule.genesis := List.mem_singleton.mp member
    subst target
    exact ⟨_, _, .genesis here, Nat.le_refl _⟩
  | @step v trail q here other step ih =>
    rcases List.mem_cons.mp member with same | deeper
    · subst target
      exact ⟨_, _, .step here other step, Nat.le_refl _⟩
    · obtain ⟨walk, log, run, shorter⟩ := ih deeper
      refine ⟨walk, log, run, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem Derivation.pathNodup {rule : Rule V} {v : V} {path q : List V}
    (run : Derivation rule v path q) : path.Nodup := by
  induction run with
  | genesis _ => simp
  | @step v trail q here other rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro repeated
    obtain ⟨walk, log, prior, short⟩ := rest.outputAtMost repeated
    have thisStep := Derivation.step here other rest
    have lengthEq := congrArg List.length (thisStep.deterministic prior).2
    simp only [List.length_append, List.length_cons, List.length_nil] at lengthEq
    omega

theorem Derivation.pathPresent {rule : Rule V} {v : V} {path q : List V}
    (run : Derivation rule v path q) : ∀ u ∈ path, rule.present u := by
  induction run with
  | genesis here => simpa using here
  | @step v _ _ here _ _ ih =>
    intro u member
    rcases List.mem_cons.mp member with same | earlier
    · simpa [same] using here
    · exact ih u earlier

theorem Derivation.pathBound {rule : Rule V} {v : V} {path q : List V}
    (run : Derivation rule v path q) (vertices : List V)
    (covered : ∀ u, rule.present u → u ∈ vertices) : path.length ≤ vertices.length := by
  apply List.Subperm.length_le
  apply List.subperm_of_subset run.pathNodup
  exact fun u member => covered u (run.pathPresent u member)

variable [DecidableEq V]

def execute (rule : Rule V) : Nat → V → Option (List V × List V)
  | 0, _ => none
  | budget + 1, v =>
    if rule.present v then
      if v = rule.genesis then some ([v], []) else
        (execute rule budget (rule.previous v)).map fun (trail, log) =>
          (v :: trail, log ++ rule.middle v ++ [v])
    else none

theorem executes_of_derivation {rule : Rule V} {v : V} {path q : List V}
    (run : Derivation rule v path q) (fuel : Nat) (enough : path.length ≤ fuel) :
    execute rule fuel v = some (path, q) := by
  induction run generalizing fuel with
  | genesis here =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp [execute, here]
  | @step v trail q here other _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp [execute, here, other, ih fuel (by simpa using enough)]

theorem derivation_of_executes (rule : Rule V) (fuel : Nat) (v : V) (path q : List V)
    (out : execute rule fuel v = some (path, q)) : Derivation rule v path q := by
  induction fuel generalizing v path q with
  | zero => simp [execute] at out
  | succ fuel ih =>
    by_cases here : rule.present v
    · by_cases atGenesis : v = rule.genesis
      · subst v
        simp [execute, here] at out
        rcases out with ⟨rfl, rfl⟩
        exact .genesis here
      · rw [execute, if_pos here, if_neg atGenesis] at out
        cases begun : execute rule fuel (rule.previous v) with
        | none => simp [begun] at out
        | some earlier =>
          obtain ⟨trail, log⟩ := earlier
          rw [begun] at out
          change some (v :: trail, log ++ rule.middle v ++ [v]) = some (path, q) at out
          have pair := Option.some.inj out
          cases pair
          exact .step here atGenesis (ih _ _ _ begun)
    · simp [execute, here] at out

theorem finite_execute_iff (rule : Rule V) (vertices : List V)
    (covered : ∀ u, rule.present u → u ∈ vertices) (v : V) (path q : List V) :
    execute rule vertices.length v = some (path, q) ↔ Derivation rule v path q := by
  exact ⟨derivation_of_executes rule _ _ _ _, fun run =>
    executes_of_derivation run _ (run.pathBound vertices covered)⟩

end SailfishExecutableLinearization

namespace SailfishOperational

open SailfishExecutableDag (SparseDag)

abbrev VertexCode (N : Type) := Option (N × Nat)
abbrev VertexSet (N : Type) [Ord N] := OrdList (VertexCode N)

def encode {N : Type} : Vertex N → VertexCode N
  | .genesis => none
  | .mk n r => some (n, r)

def decode {N : Type} : VertexCode N → Vertex N
  | none => .genesis
  | some (n, r) => .mk n r

@[simp] theorem encode_decode {N : Type} (v : VertexCode N) : encode (decode v) = v := by
  cases v with
  | none => rfl
  | some p => cases p; rfl

@[simp] theorem decode_encode {N : Type} (v : Vertex N) : decode (encode v) = v := by
  cases v <;> rfl

variable {N : Type} [Ord N] [Std.TransOrd N] [Std.LawfulEqOrd N] [DecidableEq N]

def present (g : SparseDag N) : VertexCode N → Bool
  | none => g.genesis
  | some (n, r) => SailfishExecutableDag.hasVertex g n r

def arc (g : SparseDag N) : VertexCode N → VertexCode N → Bool
  | none, none => g.genesisLoop
  | none, some (n, r) => SailfishExecutableDag.fromGenesis g n r
  | some (n, r), none => SailfishExecutableDag.hasGenesisEdge g n r
  | some (n, r), some (m, k) => SailfishExecutableDag.hasEdge g n r m k

def child (g : SparseDag N) (v w : VertexCode N) : Bool :=
  present g w && arc g v w

def vertices (g : SparseDag N) : VertexSet N :=
  OrdList.ofList ((if g.genesis then [none] else []) ++ g.vertices.val.map some)

def subdag (g : SparseDag N) (v : Vertex N) : VertexSet N :=
  let adj : VertexCode N → VertexCode N → Prop := fun a b => child g a b = true
  haveI : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (_ = true))
  SailfishFiniteClosure.descendantsWithRoot (TSet.insert (encode v) (vertices g)) adj (encode v)

def round : VertexCode N → Nat
  | none => 0
  | some (_, r) => r

def leaderOf (leader : Nat → N) : VertexCode N → Bool
  | none => true
  | some (n, r) => decide (0 < r ∧ n = leader r)

def previousRound (leader : Nat → N) (noneMax : Nat) (g : SparseDag N) (v : Vertex N) : Nat :=
  let candidates := (subdag g v).val.filter fun x => leaderOf leader x && decide (round x < round (encode v))
  (candidates.map round).max?.getD noneMax

def previousCandidates (leader : Nat → N) (noneMax : Nat) (g : SparseDag N) (v : Vertex N) : VertexSet N :=
  TSet.filter (subdag g v) fun x => leaderOf leader x && decide (round x = previousRound leader noneMax g v)

def selectVertex (fallback : VertexCode N) (s : VertexSet N) : Vertex N :=
  decode (SailfishExecutableOrdering.choose fallback s)

def previous (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N)
    (g : SparseDag N) (v : Vertex N) : Vertex N :=
  selectVertex fallback (previousCandidates leader noneMax g v)

def remaining (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N)
    (g : SparseDag N) (v : Vertex N) : VertexSet N :=
  TSet.remove (encode v) (TSet.diff (subdag g v) (subdag g (previous leader noneMax fallback g v)))

def reverseOrder (s : VertexSet N) : List (Vertex N) :=
  (SailfishExecutableOrdering.order s).map decode

def rules (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N) (g : SparseDag N) :
    SailfishExecutableLinearization.Rule (Vertex N) where
  present v := present g (encode v)
  genesis := .genesis
  previous := previous leader noneMax fallback g
  middle v := reverseOrder (remaining leader noneMax fallback g v)

deriving instance DecidableEq, Repr for Vertex

def solve (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N)
    (g : SparseDag N) (v : Vertex N) : Option (List (Vertex N)) :=
  (SailfishExecutableLinearization.execute
    (rules leader noneMax fallback g) (vertices g).val.length v).map Prod.snd

end SailfishOperational

namespace SailfishOperational

open SailfishExecutableDag (SparseDag)
open SailfishExecutableLinearization (Derivation execute)

variable {N : Type} [Ord N] [Std.TransOrd N] [Std.LawfulEqOrd N] [DecidableEq N]

theorem vertices_spec (g : SparseDag N) (c : VertexCode N) :
    c ∈ (vertices g).val ↔ present g c := by
  change c ∈ OrdList.ofList.inner ((if g.genesis then [none] else []) ++ g.vertices.val.map some) ↔ _
  rw [(OrdList.ofList.inner_spec _).2, List.mem_append, List.mem_map]
  cases c with
  | none =>
    cases h : g.genesis <;> simp [h, present]
  | some p =>
    cases p with
    | mk n r =>
      have inSet := TSet.toList_contains_iff (n,r) g.vertices
      change (TSet.contains (n,r) g.vertices = true ↔ (n,r) ∈ g.vertices.val) at inSet
      have same : SailfishExecutableDag.hasVertex g n r = TSet.contains (n,r) g.vertices := rfl
      cases h : g.genesis <;> simpa [h, present, same] using inSet.symm

theorem subdag_spec (g : SparseDag N) (v x : Vertex N) :
    TSet.contains (encode x) (subdag g v) ↔
      (∀ s : VertexSet N, TSet.contains (encode v) s →
        (∀ a b : VertexCode N, TSet.contains a s → child g a b → TSet.contains b s) →
        TSet.contains (encode x) s) := by
  simp only [TSet.toList_contains_iff]
  unfold subdag
  apply SailfishFiniteClosure.mem_descendantsWithRoot
  · exact (TSet.toList_contains_iff _ _).mp (TSet.contains_insert_self _ _)
  · intro a b edge
    have both : present g b = true ∧ arc g a b = true := by
      simpa only [child, Bool.and_eq_true] using edge
    have hb : TSet.contains b (vertices g) :=
      (TSet.toList_contains_iff b (vertices g)).mpr ((vertices_spec g b).mpr both.1)
    by_cases same : b = encode v
    · subst b
      exact (TSet.toList_contains_iff _ _).mp (TSet.contains_insert_self _ _)
    · exact (TSet.toList_contains_iff _ _).mp
        ((TSet.contains_insert_other b (encode v) (vertices g) same).symm ▸ hb)

theorem solve_spec (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N)
    (g : SparseDag N) (v : Vertex N) (q : List (Vertex N)) :
    solve leader noneMax fallback g v = some q ↔
      ∃ path, Derivation (rules leader noneMax fallback g) v path q := by
  let available := (vertices g).val.map decode
  have coverage (vertex : Vertex N) (h : (rules leader noneMax fallback g).present vertex) :
      vertex ∈ available := by
    exact List.mem_map.mpr ⟨encode vertex, (vertices_spec g _).mpr h, decode_encode _⟩
  have sizeEq : available.length = (vertices g).val.length := by simp [available]
  constructor
  · intro h
    cases result : execute (rules leader noneMax fallback g) (vertices g).val.length v with
    | none => simp [solve, result] at h
    | some pair =>
      obtain ⟨trail, log⟩ := pair
      have same : log = q := by simpa [solve, result] using h
      subst log
      apply Exists.intro trail
      exact (SailfishExecutableLinearization.finite_execute_iff _ available coverage _ _ _).mp
        (by simpa only [sizeEq] using result)
  · rintro ⟨trail, run⟩
    have result := (SailfishExecutableLinearization.finite_execute_iff _ available coverage _ _ _).mpr run
    simpa [solve, sizeEq, result] using congrArg (Option.map Prod.snd) result

end SailfishOperational

namespace SailfishOperational

open SailfishExecutableDag (SparseDag)
open SailfishExecutableLinearization (Derivation)
variable {N : Type} [Ord N] [Std.TransOrd N] [Std.LawfulEqOrd N] [DecidableEq N]

theorem previousRound_spec (leader : Nat → N) (noneMax : Nat) (g : SparseDag N) (v : Vertex N) :
    let earlier (r : Nat) :=
      ∃ x : VertexCode N, x ∈ (subdag g v).val ∧ leaderOf leader x ∧
        round x < round (encode v) ∧ round x = r
    let greatest (r : Nat) := earlier r ∧ ∀ k, earlier k → k ≤ r
    ((∃ r, greatest r) → greatest (previousRound leader noneMax g v)) ∧
    (¬ (∃ r, greatest r) → previousRound leader noneMax g v = noneMax) := by
  dsimp only
  let rounds := ((subdag g v).val.filter
    fun x => leaderOf leader x && decide (round x < round (encode v))).map round
  have mem (r : Nat) : r ∈ rounds ↔
      ∃ x : VertexCode N, x ∈ (subdag g v).val ∧ leaderOf leader x ∧
        round x < round (encode v) ∧ round x = r := by
    simp only [rounds, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx, valid, below⟩, hr⟩
      exact ⟨x, hx, valid, below, hr⟩
    · rintro ⟨x, hx, valid, below, hr⟩
      exact ⟨x, ⟨hx, valid, below⟩, hr⟩
  simp only [← mem]
  change ((∃ r, r ∈ rounds ∧ ∀ k, k ∈ rounds → k ≤ r) →
      rounds.max?.getD noneMax ∈ rounds ∧ ∀ k, k ∈ rounds → k ≤ rounds.max?.getD noneMax) ∧
    (¬ (∃ r, r ∈ rounds ∧ ∀ k, k ∈ rounds → k ≤ r) → rounds.max?.getD noneMax = noneMax)
  cases h : rounds.max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp h
    simp [empty]
  | some r =>
    have top := List.max?_eq_some_iff.mp h
    exact ⟨fun _ => top, fun absent => (absent ⟨r, top⟩).elim⟩

theorem solve_step (leader : Nat → N) (noneMax : Nat) (fallback : VertexCode N)
    (g : SparseDag N) (v : Vertex N) (q : List (Vertex N)) :
    solve leader noneMax fallback g v = some q ↔
    present g (encode v) ∧
      ((v = Vertex.genesis ∧ q = []) ∨
        (v ≠ Vertex.genesis ∧
          ∃ earlierLog, solve leader noneMax fallback g (previous leader noneMax fallback g v) = some earlierLog ∧
            q = earlierLog ++ reverseOrder (remaining leader noneMax fallback g v) ++ [v])) := by
  rw [solve_spec]
  constructor
  · rintro ⟨trail, h⟩
    cases h with
    | genesis here => exact ⟨here, .inl ⟨rfl,rfl⟩⟩
    | step here fresh step =>
      exact ⟨here, .inr ⟨fresh, _, (solve_spec _ _ _ _ _ _).mpr ⟨_, step⟩, rfl⟩⟩
  · rintro ⟨here, ⟨rfl,rfl⟩ | ⟨fresh,earlierLog,prior,rfl⟩⟩
    · exact ⟨_, .genesis here⟩
    · obtain ⟨trail, step⟩ := (solve_spec _ _ _ _ _ _).mp prior
      exact ⟨_, .step here fresh step⟩

end SailfishOperational

namespace SailfishOperational

open SailfishExecutableDag (SparseDag)

abbrev Node := Fin 2
abbrev SetOfNodes := OrdList Node
abbrev Graph := SparseDag Node
abbrev SetOfVertices := VertexSet Node
abbrev SailfishTheory := Theory Node SetOfNodes Graph SetOfVertices Unit

instance : TLA.FinSet Node SetOfNodes := TLA.FinSet.ofLawfulTSet

def leader (_ : Nat) : Node := 0

def configuredTheory : SailfishTheory where
  nodeCount := 2
  nodeIndex := Fin.val
  allNodes := OrdList.ofList [0, 1]
  byz := OrdList.ofList [1]
  maxR := 4
  isQuorum s := TSet.contains 0 s
  isBlocking s := TSet.contains 0 s
  leader := leader
  gst := 1
  initialDag := SailfishExecutableDag.initial
  hasGenesis := SparseDag.genesis
  hasVertex := SailfishExecutableDag.hasVertex
  hasGenesisEdge := SailfishExecutableDag.hasGenesisEdge
  fromGenesis := SailfishExecutableDag.fromGenesis
  genesisLoop := SparseDag.genesisLoop
  hasEdge := SailfishExecutableDag.hasEdge
  dagWellTyped g := decide (SailfishExecutableDag.CheckedType g)
  startDag := SailfishExecutableDag.start
  advanceDag := SailfishExecutableDag.advance
  vertexMem v s := TSet.contains (encode v) s
  emptyVertices := TSet.empty
  insertVertex s v := TSet.insert (encode v) s
  removeVertex s v := TSet.remove (encode v) s
  chooseVertex := selectVertex none
  subdagVertices := subdag
  useDescendantEquations _ := false
  descendantDomain _ _ := TSet.empty
  childrenOfSet _ _ := TSet.empty
  descendants _ _ _ := TSet.empty
  previousRound := previousRound leader 0
  emptyMaximum := 0
  previousCandidates := previousCandidates leader 0
  remainingVertices := remaining leader 0 none
  orderGraph s q := decide (q = reverseOrder s)
  linearGraph g v q := decide (solve leader 0 none g v = some q)
  orderValue := reverseOrder
  linearAt g _ v := (solve leader 0 none g v).getD []
  chosenLinear _ := ()
  linearValue g v := (solve leader 0 none g v).getD []

end SailfishOperational

namespace SailfishOperational

abbrev ConfiguredAssumptions (th : SailfishTheory) : Prop :=
  Assumptions (ρ := SailfishTheory) Node SetOfNodes Graph SetOfVertices Unit th

theorem configured_dagVertex (g : Graph) (v : Vertex Node) :
    dagVertex g v configuredTheory ↔ present g (encode v) := by
  cases v <;> simp [dagVertex, configuredTheory, present, encode, readFrom]

theorem configured_dagArc (g : Graph) (v w : Vertex Node) :
    dagArc g v w configuredTheory ↔ arc g (encode v) (encode w) := by
  cases v <;> cases w <;> simp [dagArc, configuredTheory, arc, encode, readFrom]

theorem configured_dagChildEdge (g : Graph) (v w : Vertex Node) :
    dagChildEdge g v w configuredTheory ↔ child g (encode v) (encode w) := by
  cases v <;> cases w <;> simp [dagChildEdge, dagVertex, dagArc, child, present, arc, encode, configuredTheory, readFrom]

theorem configured_hasRound (v : Vertex Node) (r : Nat) :
    hasRound v r configuredTheory ↔ round (encode v) = r := by
  cases v <;> simp [hasRound, round, encode, eq_comm]

theorem configured_isLeaderVertex (v : Vertex Node) :
    isLeaderVertex v configuredTheory ↔ leaderOf leader (encode v) := by
  cases v <;> simp [isLeaderVertex, leaderOf, configuredTheory, encode, and_comm, readFrom]

end SailfishOperational

namespace SailfishOperational

open SailfishExecutableDag (SparseDag)

private theorem encode_inj (x y : Vertex Node) : encode x = encode y ↔ x = y :=
  ⟨fun h => by simpa only [decode_encode] using congrArg decode h, congrArg encode⟩

private theorem subdag_closed_law (g : Graph) (v x : Vertex Node) :
    TSet.contains (encode x) (subdag g v) ↔
      ∀ s : SetOfVertices, TSet.contains (encode v) s →
        (∀ p q : Vertex Node, TSet.contains (encode p) s →
          dagChildEdge g p q configuredTheory → TSet.contains (encode q) s) →
        TSet.contains (encode x) s := by
  rw [subdag_spec]
  constructor
  · intro full s root closure
    apply full s root
    intro p q hp hEdge
    have hD : dagChildEdge g (decode p) (decode q) configuredTheory :=
      (configured_dagChildEdge g _ _).mpr (by simpa only [encode_decode] using hEdge)
    simpa only [encode_decode] using closure (decode p) (decode q) (by simpa only [encode_decode] using hp) hD
  · intro full s root closure
    apply full s root
    intro p q hp hEdge
    exact closure _ _ hp ((configured_dagChildEdge g p q).mp hEdge)

private theorem earlier_law (g : Graph) (v : Vertex Node) (r : Nat) :
    hasEarlierLeaderRound g v r configuredTheory ↔
      ∃ x : VertexCode Node, x ∈ (subdag g v).val ∧ leaderOf leader x ∧
        round x < round (encode v) ∧ round x = r := by
  change (∃ bound x, hasRound v bound configuredTheory ∧ r < bound ∧
    TSet.contains (encode x) (subdag g v) ∧ isLeaderVertex x configuredTheory ∧ hasRound x r configuredTheory) ↔ _
  simp only [configured_hasRound, configured_isLeaderVertex, TSet.toList_contains_iff]
  constructor
  · rintro ⟨_, x, rfl, hr, hx, hl, rfl⟩
    exact ⟨encode x, hx, hl, hr, rfl⟩
  · rintro ⟨x, hx, hl, hr, rfl⟩
    exact ⟨round (encode v), decode x, rfl, hr, by change encode (decode x) ∈ (subdag g v).val; simpa only [encode_decode] using hx,
      by simpa only [encode_decode] using hl, by simp⟩

private theorem order_law (s : SetOfVertices) (q : List (Vertex Node)) :
    q = reverseOrder s ↔
      ((¬ ∃ x : Vertex Node, TSet.contains (encode x) s) ∧ q = []) ∨
      ((∃ x : Vertex Node, TSet.contains (encode x) s) ∧
        ∃ earlier : List (Vertex Node),
          earlier = reverseOrder (TSet.remove (encode (selectVertex none s)) s) ∧
          q = earlier ++ [selectVertex none s]) := by
  have hasMember : (∃ x : Vertex Node, TSet.contains (encode x) s) ↔
      ∃ x : VertexCode Node, TSet.contains x s := by
    constructor
    · rintro ⟨x,h⟩; exact ⟨encode x,h⟩
    · rintro ⟨x,h⟩; exact ⟨decode x, by simpa only [encode_decode] using h⟩
  obtain empty | entries := (SailfishExecutableOrdering.order_eq none s (SailfishExecutableOrdering.order s)).mp rfl
  · simp [hasMember, empty.1, reverseOrder, empty.2]
  · obtain ⟨yes, rest, hrest, whole⟩ := entries
    have ordered : reverseOrder s =
        reverseOrder (TSet.remove (encode (selectVertex none s)) s) ++ [selectVertex none s] := by
      unfold reverseOrder selectVertex
      simpa only [List.map_append, List.map_cons, List.map_nil, hrest, encode_decode] using congrArg (List.map decode) whole
    simp [hasMember, yes, ordered]

local instance : TLA.FinSet (VertexCode Node) SetOfVertices := TLA.FinSet.ofLawfulTSet

private theorem zero_not_byzantine : TSet.contains (0 : Node) (OrdList.ofList ([1] : List Node)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have member := (TSet.toList_contains_iff _ _).mp yes
  change (0 : Node) ∈ OrdList.ofList.inner [1] at member
  rw [(OrdList.ofList.inner_spec _).2] at member
  exact (by decide : (0 : Node) ∉ ([1] : List Node)) member

theorem configuredAssumptions : ConfiguredAssumptions configuredTheory := by
  let vertexLaws : TLA.LawfulTSet (VertexCode Node) SetOfVertices := inferInstance
  let nodeRoundExt := SailfishExecutableDag.ext (N := Node)
  refine ⟨TLA.FinSet.ofLawfulTSet_lawful.mem_diff, (fun n => n.isLt), (fun _ _ => Fin.ext), ?_, (by decide), ?_, ?_, ?_,
    (fun _ _ b q => ⟨0,b,q⟩), nodeRoundExt, SailfishExecutableDag.initial_spec,
    (fun _ _ => Iff.rfl), SailfishExecutableDag.start_vertex, SailfishExecutableDag.start_edge,
    (fun _ _ _ _ _ _ => Iff.rfl), (fun _ _ => ⟨fun _ _ => Iff.rfl, Iff.rfl⟩),
    (fun _ _ _ _ => Iff.rfl),
    SailfishExecutableDag.advance_vertex, (fun _ _ _ _ _ _ => Iff.rfl), SailfishExecutableDag.advance_edge,
    (fun _ _ _ _ => ⟨fun _ _ => Iff.rfl, Iff.rfl⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    change TSet.contains n (OrdList.ofList ([0,1] : List Node)) = true
    rw [TSet.toList_contains_iff]
    change n ∈ OrdList.ofList.inner ([0,1] : List Node)
    rw [(OrdList.ofList.inner_spec _).2]
    revert n
    decide
  · change TSet.contains (0 : Node) (TSet.diff (OrdList.ofList ([0,1] : List Node))
      (OrdList.ofList ([1] : List Node))) = true
    rw [TSet.contains_diff, zero_not_byzantine]
    simp only [Bool.not_false, Bool.and_true]
    rw [TSet.toList_contains_iff]
    change (0 : Node) ∈ OrdList.ofList.inner [0,1]
    rw [(OrdList.ofList.inner_spec _).2]
    decide
  · intro q s subset q0
    exact subset 0 q0
  · intro q q0
    change TSet.contains 0 (TSet.diff q (OrdList.ofList ([1] : List Node))) = true
    change TSet.contains 0 q = true at q0
    rw [TSet.contains_diff, q0, zero_not_byzantine]
    decide
  · intro g
    change decide (SailfishExecutableDag.CheckedType g) = true ↔ _
    rw [decide_eq_true_eq]
    exact SailfishExecutableDag.checkedType_iff g
  · intro s t h
    exact vertexLaws.ext s t fun c =>
      Bool.eq_iff_iff.mpr (by simpa only [encode_decode] using h (decode c))
  · intro x
    change ¬ TSet.contains (encode x) (TSet.empty : SetOfVertices) = true
    simp [TSet.empty_contains]
  · intro s x y
    let laws : TLA.LawfulFinSet (VertexCode Node) SetOfVertices :=
      @TLA.FinSet.ofLawfulTSet_lawful _ _ _ _
    have h := laws.mem_insert (encode x) (encode y) s
    change (TSet.contains (encode x) (TSet.insert (encode y) s) ↔
      encode x = encode y ∨ TSet.contains (encode x) s) at h
    change (TSet.contains (encode x) (TSet.insert (encode y) s) ↔
      TSet.contains (encode x) s ∨ x = y)
    simpa only [encode_inj, or_comm] using h
  · intro s x y
    let laws : TLA.LawfulFinSet (VertexCode Node) SetOfVertices :=
      @TLA.FinSet.ofLawfulTSet_lawful _ _ _ _
    have h := laws.mem_remove (encode x) (encode y) s
    change (TSet.contains (encode x) (TSet.remove (encode y) s) ↔
      encode x ≠ encode y ∧ TSet.contains (encode x) s) at h
    change (TSet.contains (encode x) (TSet.remove (encode y) s) ↔
      TSet.contains (encode x) s ∧ x ≠ y)
    simpa only [ne_eq, encode_inj, and_comm] using h
  · intro s nonempty
    change TSet.contains (encode (selectVertex none s)) s = true
    simp only [selectVertex, encode_decode]
    exact SailfishExecutableOrdering.choose_mem none s
      (by obtain ⟨x,h⟩ := nonempty; exact ⟨encode x,h⟩)
  · intro g v x _
    exact subdag_closed_law g v x
  · intro g v
    change ((∃ r, greatestEarlier g v r configuredTheory) →
       greatestEarlier g v (previousRound leader 0 g v) configuredTheory) ∧
        (¬ (∃ r, greatestEarlier g v r configuredTheory) → previousRound leader 0 g v = 0)
    have matchEarlier (r : Nat) : greatestEarlier g v r configuredTheory ↔
        ((∃ x : VertexCode Node, x ∈ (subdag g v).val ∧ leaderOf leader x ∧
          round x < round (encode v) ∧ round x = r) ∧
          ∀ k, (∃ x : VertexCode Node, x ∈ (subdag g v).val ∧ leaderOf leader x ∧
            round x < round (encode v) ∧ round x = k) → k ≤ r) := by
      change (hasEarlierLeaderRound g v r configuredTheory ∧
        ∀ k, hasEarlierLeaderRound g v k configuredTheory → k ≤ r) ↔ _
      simp only [earlier_law]
    simpa only [matchEarlier] using previousRound_spec leader 0 g v
  · intro g v x
    change (TSet.contains (encode x) (previousCandidates leader 0 g v) ↔
      TSet.contains (encode x) (subdag g v) ∧ isLeaderVertex x configuredTheory ∧
        hasRound x (previousRound leader 0 g v) configuredTheory)
    simp only [configured_isLeaderVertex, configured_hasRound, TSet.toList_contains_iff]
    change (encode x ∈ (subdag g v).val.filter
      (fun c => leaderOf leader c && decide (round c = previousRound leader 0 g v))) ↔ _
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  · intro g v x
    change TSet.contains (encode x) (remaining leader 0 none g v) ↔
      TSet.contains (encode x) (subdag g v) ∧
        ¬ TSet.contains (encode x) (subdag g (previous leader 0 none g v)) ∧ x ≠ v
    let laws : TLA.LawfulFinSet (VertexCode Node) SetOfVertices :=
      @TLA.FinSet.ofLawfulTSet_lawful _ _ _ _
    have h := laws.mem_remove (encode x) (encode v)
      (TSet.diff (subdag g v) (subdag g (previous leader 0 none g v)))
    change (TSet.contains (encode x) (TSet.remove (encode v)
      (TSet.diff (subdag g v) (subdag g (previous leader 0 none g v)))) ↔
      encode x ≠ encode v ∧ TSet.contains (encode x)
        (TSet.diff (subdag g v) (subdag g (previous leader 0 none g v)))) at h
    simpa only [remaining, TSet.contains_diff, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, encode_inj, and_assoc, and_comm,
      and_left_comm] using h
  · intro s q
    change (decide (q = reverseOrder s) = true ↔
      ((¬ ∃ x : Vertex Node, TSet.contains (encode x) s) ∧ q = []) ∨
      ((∃ x : Vertex Node, TSet.contains (encode x) s) ∧
        ∃ earlier : List (Vertex Node), decide (earlier =
          reverseOrder (TSet.remove (encode (selectVertex none s)) s)) = true ∧
          q = earlier ++ [selectVertex none s]))
    simpa only [decide_eq_true_eq] using order_law s q
  · intro s _
    exact decide_eq_true rfl
  · intro g v q
    change decide (solve leader 0 none g v = some q) = true ↔
      dagVertex g v configuredTheory ∧
        ((v = Vertex.genesis ∧ q = []) ∨
        (v ≠ Vertex.genesis ∧ ∃ earlier middle : List (Vertex Node),
          decide (solve leader 0 none g (previous leader 0 none g v) = some earlier) = true ∧
          decide (middle = reverseOrder (remaining leader 0 none g v)) = true ∧
          q = earlier ++ middle ++ [v]))
    simp only [decide_eq_true_eq, configured_dagVertex]
    rw [solve_step leader 0 none g v q]
    aesop
  · intro g total
    refine ⟨(), ?_⟩
    intro v hv
    obtain ⟨q, hq⟩ := total v hv
    change decide (solve leader 0 none g v = some q) = true at hq
    rw [decide_eq_true_eq] at hq
    change (solve leader 0 none g v).getD [] =
      if v = .genesis then [] else
        (solve leader 0 none g (previous leader 0 none g v)).getD [] ++
          reverseOrder (remaining leader 0 none g v) ++ [v]
    rw [hq]
    have step := (solve_step leader 0 none g v q).mp hq
    rcases step.2 with ⟨genesis, rfl⟩ | ⟨notGenesis, earlier, previous, rfl⟩
    · simp [genesis]
    · simp [notGenesis, previous]
  · rintro g ⟨⟨⟩, solves⟩
    exact solves
  · intro g v _
    rfl
  · intro g v x enabled
    change false = true at enabled
    contradiction
  · intro g s x enabled
    change false = true at enabled
    contradiction
  · intro g v s x enabled
    change false = true at enabled
    contradiction
  · intro g v x enabled
    change false = true at enabled
    contradiction

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions configuredTheory) :=
  ⟨configuredAssumptions⟩

end SailfishOperational

instance (priority := high) boundedRoundCandidates (bound : Nat) (p : Nat → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun r : Nat => 1 ≤ r ∧ r ≤ bound ∧ p r) where
  find := fun () => (List.range (bound + 1)).filter
    (fun r => decide (1 ≤ r ∧ r ≤ bound ∧ p r))
  find_iff := by
    intro r
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.2.1, h⟩⟩

instance boundedPositiveForall (bound : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (∀ r : Nat, 1 ≤ r → r ≤ bound → p r) := by
  refine decidable_of_iff (∀ r : Fin (bound + 1), 1 ≤ r.val → p r.val) ?_
  constructor
  · intro h r hr within
    exact h ⟨r, Nat.lt_succ_of_le within⟩ hr
  · intro h r hr
    exact h r.val hr (Nat.le_of_lt_succ r.isLt)

instance boundedNatForall (bound : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (∀ i : Nat, i < bound → p i) := by
  refine decidable_of_iff (∀ i : Fin bound, p i.val) ?_
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i.val i.isLt

instance existsListPosition {V : Type} [DecidableEq V] (xs : List V) (x : V) :
    Decidable (∃ i : Nat, xs[i]? = some x) :=
  decidable_of_iff (x ∈ xs) List.mem_iff_getElem?
