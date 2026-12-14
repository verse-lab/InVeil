-- Compiler-only replacement for LeanDag's history traversal. The equality is
-- kernel-checked against the pinned definition before the reference is run.
def referenceWalk (blk : BlockId → Block Validator BlockId Payload) :
    ℕ → Finset BlockId → Finset BlockId
  | 0, roots => roots
  | n + 1, roots => roots ∪ referenceWalk blk n (roots.biUnion (fun b => (blk b).refs))

theorem referenceWalk_eq (blk : BlockId → Block Validator BlockId Payload)
    (n : ℕ) (roots : Finset BlockId) :
    referenceWalk blk n roots = roots.biUnion (historyUptoFrom blk n) := by
  induction n generalizing roots with
  | zero =>
    ext i
    simp [referenceWalk, historyUptoFrom_zero, Finset.mem_biUnion]
  | succ n ih =>
    ext i
    simp only [referenceWalk, ih, historyUptoFrom_succ, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_insert]
    constructor
    · rintro (hi | ⟨p, ⟨b, hb, hp⟩, hi⟩)
      · exact ⟨i, hi, Or.inl rfl⟩
      · exact ⟨b, hb, Or.inr ⟨p, hp, hi⟩⟩
    · rintro ⟨b, hb, rfl | ⟨p, hp, hi⟩⟩
      · exact Or.inl hb
      · exact Or.inr ⟨p, ⟨b, hb, hp⟩, hi⟩

def referenceFastHistory (blk : BlockId → Block Validator BlockId Payload)
    (n : ℕ) (b : BlockId) : Finset BlockId :=
  referenceWalk blk n {b}

@[csimp] theorem historyUptoFrom_eq_referenceFastHistory :
    @historyUptoFrom = @referenceFastHistory := by
  funext Validator BlockId Payload inst blk n b
  simp [referenceFastHistory, referenceWalk_eq]
