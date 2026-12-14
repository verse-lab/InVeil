open MissionariesAndCannibalsProof

section
variable {α : Type} [DecidableEq α] [Veil.Enumeration α]

-- Extraction type-checks candidates before specializing the person sort.
local instance : Fintype α :=
  Fintype.ofList Veil.Enumeration.allValues Veil.Enumeration.complete

def subsetCard (s : α → Bool) : Nat := Fintype.card { x : α // s x = true }

private theorem exactSubsetCard (s : α → Bool) (n : Nat) :
    cardIs s n ↔ subsetCard s = n := by
  constructor
  · rintro ⟨f, hRange, hUnique, hCover⟩
    let embed (x : { a : α // s a = true }) : Fin n :=
      ⟨f x.val, hRange x.val x.property⟩
    have hInjective : Function.Injective embed := by
      intro x y h
      apply Subtype.ext
      exact hUnique x.val y.val x.property y.property (congrArg Fin.val h)
    have hSurjective : Function.Surjective embed := by
      intro k
      obtain ⟨x, hx, hfx⟩ := hCover k.val k.isLt
      exact ⟨⟨x, hx⟩, Fin.ext hfx⟩
    simpa [subsetCard] using
      Fintype.card_congr (Equiv.ofBijective embed ⟨hInjective, hSurjective⟩)
  · intro h
    let e : _root_.Equiv { x : α // s x = true } (Fin n) := Fintype.equivFinOfCardEq h
    let f (x : α) : Nat := if hx : s x = true then (e ⟨x, hx⟩).val else 0
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      simp [f, hx]
    · intro x y hx hy hxy
      have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext (by simpa [f, hx, hy] using hxy)
      exact congrArg Subtype.val (e.injective he)
    · intro k hk
      let x := e.symm (⟨k, hk⟩ : Fin n)
      have he : e x = (⟨k, hk⟩ : Fin n) := e.apply_symm_apply _
      exact ⟨x.val, x.property, by simpa [f, x.property] using congrArg Fin.val he⟩

private theorem finiteConfiguredSubset (s : α → Bool) : isFinite s :=
  ⟨subsetCard s, (exactSubsetCard s _).mpr rfl⟩

instance (s : α → Bool) : Decidable (cardInOneTwo s) :=
  decidable_of_iff (subsetCard s = 1 ∨ subsetCard s = 2) (by
    simp [cardInOneTwo, exactSubsetCard, finiteConfiguredSubset])

instance (a b : α → Bool) : Decidable (cardLe a b) :=
  decidable_of_iff (subsetCard a ≤ subsetCard b) (by
    simp [cardLe, exactSubsetCard, finiteConfiguredSubset])

instance (cannibal missionary s : α → Bool) : Decidable (isSafe cannibal missionary s) :=
  inferInstanceAs (Decidable
    ((∀ x, s x → cannibal x) ∨
      cardLe (fun x => s x && cannibal x) (fun x => s x && missionary x)))

instance (bank : α → Bool) (passengers : α → Bool) :
    Decidable ((∀ person, passengers person → bank person) ∧ cardInOneTwo passengers) :=
  inferInstance

end

def configuredTheory : Theory (Fin 6) bankT_IndT where
  missionary x := x.val < 3
  cannibal x := 3 ≤ x.val

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 6) bankT_IndT) (Fin 6) bankT_IndT configuredTheory := by
  trivial
