/-! Decision procedures that let the finite search evaluate the given clauses as written.
They add no state, transition or assumption. Each instance decides one quantifier shape of the
clauses by an equivalent finite one and proves the equivalence, except `boundedNatExists`, which
answers only `true` (with a witness it found) and otherwise stops the search. -/
namespace GivenFiniteChecks
open Veil Veil.NotNecessarilyFinmapLikeUpdates

section Logs
variable {σ ε γ Lq : Type}

/-- `∀ L ∈ HRLogs : P L`, with `HRLogs` the servers' logs and the entries of the two histories. -/
instance (priority := high + 400) logsForall (f : σ → Lq) (H : ε → Prop) (g : ε → Lq)
    (H' : γ → Prop) (h : γ → Lq) (P : Lq → Prop)
    [Decidable (∀ s, P (f s))] [Decidable (∀ e, H e → P (g e))] [Decidable (∀ c, H' c → P (h c))] :
    Decidable (∀ L, ((∃ s, L = f s) ∨ (∃ e, H e ∧ L = g e) ∨ (∃ c, H' c ∧ L = h c)) → P L) :=
  decidable_of_iff ((∀ s, P (f s)) ∧ (∀ e, H e → P (g e)) ∧ (∀ c, H' c → P (h c))) (by
    constructor
    · rintro ⟨h1, h2, h3⟩ L (⟨s, rfl⟩ | ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact h1 s
      · exact h2 e he
      · exact h3 c hc
    · intro hL
      exact ⟨fun s => hL _ (Or.inl ⟨s, rfl⟩), fun e he => hL _ (Or.inr (Or.inl ⟨e, he, rfl⟩)),
        fun c hc => hL _ (Or.inr (Or.inr ⟨c, hc, rfl⟩))⟩)
end Logs

section InPE
variable {Lq α μ : Type}

/-- `∀ x, HRInPE(n, x) → P x`: the entry at `n` of each log in `HRLogs` (`Logs`), and the entry of
each `AppendEntriesRequest` that lands at `n`. -/
instance (priority := high + 400) inPEForall (Logs : Lq → Prop) (len : Lq → Int) (nth : Lq → Int → α)
    (cnt : μ → Int) (K : μ → Prop) (ent : μ → Lq) (prev : μ → Int) (n : Int) (P : α → Prop)
    [Decidable (∀ L, Logs L → 1 ≤ n → n ≤ len L → P (nth L n))]
    [Decidable (∀ m, 0 < cnt m → K m → ∀ j : Int, 1 ≤ j → j ≤ len (ent m) → n = prev m + j →
      P (nth (ent m) j))] :
    Decidable (∀ x, ((∃ L, Logs L ∧ 1 ≤ n ∧ n ≤ len L ∧ nth L n = x) ∨
        (∃ m, 0 < cnt m ∧ K m ∧ ∃ j : Int, 1 ≤ j ∧ j ≤ len (ent m) ∧ n = prev m + j ∧ nth (ent m) j = x)) →
      P x) :=
  decidable_of_iff ((∀ L, Logs L → 1 ≤ n → n ≤ len L → P (nth L n)) ∧
      (∀ m, 0 < cnt m → K m → ∀ j : Int, 1 ≤ j → j ≤ len (ent m) → n = prev m + j → P (nth (ent m) j))) (by
    constructor
    · rintro ⟨h1, h2⟩ x (⟨L, hL, h1n, hn, rfl⟩ | ⟨m, hm, hk, j, hj1, hj, hnj, rfl⟩)
      · exact h1 L hL h1n hn
      · exact h2 m hm hk j hj1 hj hnj
    · intro h
      exact ⟨fun L hL h1n hn => h _ (Or.inl ⟨L, hL, h1n, hn, rfl⟩),
        fun m hm hk j hj1 hj hnj => h _ (Or.inr ⟨m, hm, hk, j, hj1, hj, hnj, rfl⟩)⟩)

/-- `∀ n ∈ Nat, ∀ x, HRInPE(n, x) → R n x`: every position `n` that holds an entry is the index
of that entry in a log of `HRLogs` or the landing index of an `AppendEntriesRequest`'s entry. -/
instance (priority := high + 400) inPEForallNat (Logs : Lq → Prop) (len : Lq → Int) (nth : Lq → Int → α)
    (cnt : μ → Int) (K : μ → Prop) (ent : μ → Lq) (prev : μ → Int) (R : Int → α → Prop)
    [Decidable (∀ L, Logs L → ∀ k : Int, 1 ≤ k → k ≤ len L → R k (nth L k))]
    [Decidable (∀ m, 0 < cnt m → K m → ∀ j : Int, 1 ≤ j → j ≤ len (ent m) → 0 ≤ prev m + j →
      R (prev m + j) (nth (ent m) j))] :
    Decidable (∀ n : Int, 0 ≤ n → ∀ x, ((∃ L, Logs L ∧ 1 ≤ n ∧ n ≤ len L ∧ nth L n = x) ∨
        (∃ m, 0 < cnt m ∧ K m ∧ ∃ j : Int, 1 ≤ j ∧ j ≤ len (ent m) ∧ n = prev m + j ∧ nth (ent m) j = x)) →
      R n x) :=
  decidable_of_iff ((∀ L, Logs L → ∀ k : Int, 1 ≤ k → k ≤ len L → R k (nth L k)) ∧
      (∀ m, 0 < cnt m → K m → ∀ j : Int, 1 ≤ j → j ≤ len (ent m) → 0 ≤ prev m + j →
        R (prev m + j) (nth (ent m) j))) (by
    constructor
    · rintro ⟨h1, h2⟩ n h0 x (⟨L, hL, h1n, hn, rfl⟩ | ⟨m, hm, hk, j, hj1, hj, rfl, rfl⟩)
      · exact h1 L hL n h1n hn
      · exact h2 m hm hk j hj1 hj h0
    · intro h
      exact ⟨fun L hL k h1k hk => h k (by omega) _ (Or.inl ⟨L, hL, h1k, hk, rfl⟩),
        fun m hm hk j hj1 hj h0 => h _ h0 _ (Or.inr ⟨m, hm, hk, j, hj1, hj, rfl, rfl⟩)⟩)
end InPE

section Terms
variable {μ : Type}

/-- `∀ T ∈ Nat, HRVFSent(v, T, c) → Q T`: `T` is a granting response's term or `c`'s current term. -/
instance (priority := high + 400) vfSentForallNat (cnt : μ → Int) (A : μ → Prop) (t : μ → Int)
    (B C : Prop) (u : Int) (Q : Int → Prop)
    [Decidable (∀ m, 0 < cnt m → A m → 0 ≤ t m → Q (t m))] [Decidable (B → C → 0 ≤ u → Q u)] :
    Decidable (∀ T : Int, 0 ≤ T → ((∃ m, 0 < cnt m ∧ A m ∧ t m = T) ∨ (B ∧ u = T ∧ C)) → Q T) :=
  decidable_of_iff ((∀ m, 0 < cnt m → A m → 0 ≤ t m → Q (t m)) ∧ (B → C → 0 ≤ u → Q u)) (by
    constructor
    · rintro ⟨h1, h2⟩ T h0 (⟨m, hm, ha, rfl⟩ | ⟨hb, rfl, hc⟩)
      · exact h1 m hm ha h0
      · exact h2 hb hc h0
    · intro h
      exact ⟨fun m hm ha h0 => h _ h0 (Or.inl ⟨m, hm, ha, rfl⟩), fun hb hc h0 => h _ h0 (Or.inr ⟨hb, rfl, hc⟩)⟩)

/-- `∀ T ∈ Nat, HRVF(v, T, c) → Q T`: `HRVFSent`'s two terms, or the pending vote's term. -/
instance (priority := high + 400) vfForallNat (cnt : μ → Int) (A : μ → Prop) (t : μ → Int)
    (B C : Prop) (u : Int) (D E : Prop) (w : Int) (Q : Int → Prop)
    [Decidable (∀ m, 0 < cnt m → A m → 0 ≤ t m → Q (t m))] [Decidable (B → C → 0 ≤ u → Q u)]
    [Decidable (D → E → 0 ≤ w → Q w)] :
    Decidable (∀ T : Int, 0 ≤ T →
      (((∃ m, 0 < cnt m ∧ A m ∧ t m = T) ∨ (B ∧ u = T ∧ C)) ∨ (D ∧ E ∧ w = T)) → Q T) :=
  decidable_of_iff ((∀ m, 0 < cnt m → A m → 0 ≤ t m → Q (t m)) ∧ (B → C → 0 ≤ u → Q u) ∧
      (D → E → 0 ≤ w → Q w)) (by
    constructor
    · rintro ⟨h1, h2, h3⟩ T h0 ((⟨m, hm, ha, rfl⟩ | ⟨hb, rfl, hc⟩) | ⟨hd, he, rfl⟩)
      · exact h1 m hm ha h0
      · exact h2 hb hc h0
      · exact h3 hd he h0
    · intro h
      exact ⟨fun m hm ha h0 => h _ h0 (Or.inl (Or.inl ⟨m, hm, ha, rfl⟩)),
        fun hb hc h0 => h _ h0 (Or.inl (Or.inr ⟨hb, rfl, hc⟩)),
        fun hd he h0 => h _ h0 (Or.inr ⟨hd, he, rfl⟩)⟩)
end Terms

section Stored
variable {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- `∃ r, h r ∧ P r` for a history `h`: `decStoredHistory` on `¬ P`. -/
instance (priority := high + 400) existsStoredHistory (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeSet α cmp) [α] Bool) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ r, HybridFinmapLike.get e fc r = true ∧ P r) :=
  decidable_of_iff (¬ ∀ r, HybridFinmapLike.get e fc r = true → ¬ P r) (by
    constructor
    · intro h; exact Classical.byContradiction fun hn => h fun r hr hp => hn ⟨r, hr, hp⟩
    · rintro ⟨r, hr, hp⟩ h; exact h r hr hp)

/-- `∃ m, 0 < f m ∧ P m` for a message count map `f`: `decStoredPositive` on `¬ P`. -/
instance (priority := high + 400) existsStoredPositive (e : Veil.Equiv (Veil.IteratedProd [α]) α)
    (fc : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ m, 0 < HybridFinmapLike.get e fc m ∧ P m) :=
  decidable_of_iff (¬ ∀ m, 0 < HybridFinmapLike.get e fc m → ¬ P m) (by
    constructor
    · intro h; exact Classical.byContradiction fun hn => h fun m hm hp => hn ⟨m, hm, hp⟩
    · rintro ⟨m, hm, hp⟩ h; exact h m hm hp)
end Stored

/-! `HRCaseB`'s `∃ p ∈ Nat` past the commit's last index. Positions past every entry the state
holds are interchangeable there (no `HRInPE` premise holds at them, and the election bound only
prefers smaller `p`), so a witness exists iff one exists at most one past the largest such
position. The search looks for one in the next `pBound` positions; it answers `true` only with a
witness it found, and stops the search when there is none in that window, without answering. -/
def pBound : Int := 16

unsafe def unboundedCaseImpl (p : Prop) : Decidable p :=
  have : Inhabited (Decidable p) := ⟨unsafeCast (isFalse id : Decidable False)⟩
  panic! "given clauses: no HRCaseB position within pBound past the commit; the check is not done"

@[implemented_by unboundedCaseImpl]
def unboundedCase (p : Prop) : Decidable p := Classical.propDecidable p

def window (b : Int) : List Int := (List.range pBound.toNat).map fun (k : Nat) => b + 1 + (k : Int)

theorem mem_window (b x : Int) (h : x ∈ window b) : b < x := by
  simp only [window, List.mem_map, List.mem_range] at h
  obtain ⟨k, _, rfl⟩ := h
  omega

instance (priority := high + 400) boundedNatExists (b : Int) (R : Int → Prop) [DecidablePred R] :
    Decidable (∃ p : Int, 0 ≤ p ∧ b < p ∧ R p) :=
  if h : ∃ p ∈ window b, 0 ≤ p ∧ R p then
    isTrue (by obtain ⟨p, hp, h0, hr⟩ := h; exact ⟨p, h0, mem_window b p hp, hr⟩)
  else unboundedCase _

end GivenFiniteChecks
