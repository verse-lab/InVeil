/-!
# TLA+ `Sequences`, first-order

`TSeq α σ`: TLA+'s sequences over `α` as a sort `σ` with first-order
operations, for `instantiate s : TSeq α σ` in a Veil module, and the laws that
fix them as TLA+ does (`LawfulTSeq`). A model states the laws it uses as its
own `assumption`s.
SMT sees an uninterpreted sort,
functions and the model's laws; with `prove_on_instantiation { σ := List α }` a
hand proof sees `List` (`listSeq` below), and Lean's `List` library applies.

The operations are TLA+'s, 1-based with `Int` indices as in TLA+:

| TLA+ | here |
| --- | --- |
| `<<>>` | `empty` |
| `Len(s)` | `len s` |
| `s[i]` | `nth s i` |
| `Append(s, e)` | `append s e` |
| `s \o t` | `concat s t` |
| `Head(s)`, `Tail(s)` | `head s`, `tail s` |
| `SubSeq(s, m, n)` | `subSeq s m n` |

The laws fix each operation's result where TLA+ defines it and nowhere else:
`s[i]` only for `i ∈ 1..Len(s)`, `Head` and `Tail` only of a non-empty
sequence. `SubSeq(s, m, n)` is TLA+'s definition for any `m` and `n`: length
`Max(0, n - m + 1)` (two laws, without `max`, which SMT cannot take), `i`-th entry `s[m + i - 1]`, which TLA+ leaves
unspecified when that index is outside `1..Len(s)`. A proof from the
laws therefore holds for TLA+'s sequences, whatever an implementation returns
where TLA+ does not say.

`listSeq` returns `default` at an index outside `1..Len(s)`, and builds
`SubSeq` entry by entry from `s[i]`, so the laws hold on `List` (`listLawful`). A hand proof on
`List` could depend on that choice, which TLA+ does not make; a protocol that
never reads past a sequence's end does not.
-/

namespace TLA

/-- TLA+ sequences over `α`: the operations only (see the module doc). -/
class TSeq (α : outParam Type) (σ : Type) where
  empty : σ
  len : σ → Int
  nth : σ → Int → α
  append : σ → α → σ
  concat : σ → σ → σ
  head : σ → α
  tail : σ → σ
  subSeq : σ → Int → Int → σ

open TSeq in
/-- The laws of TLA+'s sequences for `TSeq`'s operations. A model does not
instantiate it: it states the laws it uses as its own `assumption`s, so the
SMT query keeps the model's form (see the module doc); `LawfulTSeq` proves
them for an instance (`listLawful`), as a model's witness needs. -/
class LawfulTSeq (α : outParam Type) (σ : Type) [TSeq α σ] : Prop where
  len_nonneg : ∀ s : σ, 0 ≤ len s
  len_empty : len (empty : σ) = 0
  len_append : ∀ (s : σ) (e : α), len (append s e) = len s + 1
  nth_append_lt : ∀ (s : σ) (e : α) (i : Int), 1 ≤ i → i ≤ len s → nth (append s e) i = nth s i
  nth_append_last : ∀ (s : σ) (e : α), nth (append s e) (len s + 1) = e
  len_concat : ∀ s t : σ, len (concat s t) = len s + len t
  nth_concat_left : ∀ (s t : σ) (i : Int), 1 ≤ i → i ≤ len s → nth (concat s t) i = nth s i
  nth_concat_right : ∀ (s t : σ) (i : Int), len s < i → i ≤ len s + len t →
    nth (concat s t) i = nth t (i - len s)
  head_eq : ∀ s : σ, 0 < len s → head s = nth s 1
  len_tail : ∀ s : σ, 0 < len s → len (tail s) = len s - 1
  nth_tail : ∀ (s : σ) (i : Int), 0 < len s → 1 ≤ i → i ≤ len s - 1 → nth (tail s) i = nth s (i + 1)
  /-- TLA+: `SubSeq(s, m, n) == [i \in 1..(1+n-m) |-> s[i+m-1]]`, for any `m` and `n`:
  its length is `Max(0, n - m + 1)`, stated in two laws because SMT cannot take `max`
  (a hypothesis with it is left out of the query). -/
  len_subSeq : ∀ (s : σ) (m n : Int), 0 ≤ n - m + 1 → len (subSeq s m n) = n - m + 1
  len_subSeq_empty : ∀ (s : σ) (m n : Int), n - m + 1 < 0 → len (subSeq s m n) = 0
  nth_subSeq : ∀ (s : σ) (m n i : Int), 1 ≤ i → i ≤ n - m + 1 →
    nth (subSeq s m n) i = nth s (m + i - 1)
  /-- A sequence is its length and its entries (TLA+: a function on `1..Len(s)`). -/
  ext : ∀ s t : σ, len s = len t → (∀ i : Int, 1 ≤ i → i ≤ len s → nth s i = nth t i) → s = t

/-- Reindex the elements of an abstract sequence while retaining its carrier. -/
@[instance_reducible] def TSeq.transport {α β σ : Type} (seq : TSeq α σ)
    (f : α → β) (g : β → α) : TSeq β σ where
  empty := seq.empty
  len := seq.len
  nth s i := f (seq.nth s i)
  append s x := seq.append s (g x)
  concat := seq.concat
  head s := f (seq.head s)
  tail := seq.tail
  subSeq := seq.subSeq

section
variable {α β σ : Type} (seq : TSeq α σ) (f : α → β) (g : β → α)

theorem TSeq.transport_empty : @TSeq.empty β σ (seq.transport f g) = seq.empty := rfl
theorem TSeq.transport_len (s : σ) : @TSeq.len β σ (seq.transport f g) s = seq.len s := rfl
theorem TSeq.transport_nth (s : σ) (i : Int) :
    @TSeq.nth β σ (seq.transport f g) s i = f (seq.nth s i) := rfl
theorem TSeq.transport_append (s : σ) (x : β) :
    @TSeq.append β σ (seq.transport f g) s x = seq.append s (g x) := rfl
theorem TSeq.transport_concat (s t : σ) :
    @TSeq.concat β σ (seq.transport f g) s t = seq.concat s t := rfl
theorem TSeq.transport_head (s : σ) : @TSeq.head β σ (seq.transport f g) s = f (seq.head s) := rfl
theorem TSeq.transport_tail (s : σ) : @TSeq.tail β σ (seq.transport f g) s = seq.tail s := rfl
theorem TSeq.transport_subSeq (s : σ) (lo hi : Int) :
    @TSeq.subSeq β σ (seq.transport f g) s lo hi = seq.subSeq s lo hi := rfl
end

theorem LawfulTSeq.transport {α β σ : Type} {seq : TSeq α σ} (law : @LawfulTSeq α σ seq)
    (f : α → β) (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) :
    @LawfulTSeq β σ (seq.transport f g) := by
  letI := seq.transport f g
  exact
    { len_nonneg := law.len_nonneg
      len_empty := law.len_empty
      len_append := fun s x => law.len_append s (g x)
      nth_append_lt := fun s x i hi hlen => congrArg f (law.nth_append_lt s (g x) i hi hlen)
      nth_append_last := fun s x => (congrArg f (law.nth_append_last s (g x))).trans (fg x)
      len_concat := law.len_concat
      nth_concat_left := fun s t i hi hlen => congrArg f (law.nth_concat_left s t i hi hlen)
      nth_concat_right := fun s t i hi hlen => congrArg f (law.nth_concat_right s t i hi hlen)
      head_eq := fun s h => congrArg f (law.head_eq s h)
      len_tail := law.len_tail
      nth_tail := fun s i h hi hlen => congrArg f (law.nth_tail s i h hi hlen)
      len_subSeq := law.len_subSeq
      len_subSeq_empty := law.len_subSeq_empty
      nth_subSeq := fun s m n i hi hlen => congrArg f (law.nth_subSeq s m n i hi hlen)
      ext := fun s t hlen h =>
        law.ext s t hlen fun i hi hbound => by
          have eq := h i hi hbound
          change f (seq.nth s i) = f (seq.nth t i) at eq
          simpa only [gf] using congrArg g eq }

/-- `s[i]` on lists: the entry at `i - 1`, `default` outside `1..Len(s)`. -/
def listNth {α : Type} [Inhabited α] (l : List α) (i : Int) : α :=
  if 1 ≤ i then l.getD (i - 1).toNat default else default

theorem listNth_of_pos {α : Type} [Inhabited α] (l : List α) {i : Int} (h : 1 ≤ i) :
    listNth l i = l.getD (i - 1).toNat default := by simp [listNth, h]

/-- `SubSeq` on lists, entry by entry: `[i \in 1..(1+n-m) |-> s[i+m-1]]`. -/
def listSubSeq {α : Type} [Inhabited α] (l : List α) (m n : Int) : List α :=
  (List.range (n - m + 1).toNat).map fun (j : Nat) => listNth l (m + j)

/-- `List α` is a `TSeq`: `s[i]` is the entry at `i - 1`. -/
instance listSeq {α : Type} [Inhabited α] : TSeq α (List α) where
  empty := []
  len l := l.length
  nth l i := listNth l i
  append l e := l ++ [e]
  concat l m := l ++ m
  head l := l.headD default
  tail l := l.tail
  subSeq l m n := listSubSeq l m n

/-- The default for a list interpretation after renaming an abstract element type. -/
class ListSeqDefault (α : Type) where
  value : α

theorem listMap_ite {α β : Type} (f : α → β) (p : Prop) {_ : Decidable p} (s t : List α) :
    (if p then s.map f else t.map f) = (if p then s else t).map f := by
  split <;> rfl

section
variable {α β : Type} [Inhabited α] (f : α → β)

theorem listSeq_map_len (s : List α) :
    @TSeq.len β (List β) (@listSeq β ⟨f default⟩) (s.map f) = TSeq.len s := by
  change (↑(s.map f).length : Int) = ↑s.length
  rw [List.length_map]

theorem listSeq_map_nth (s : List α) (i : Int) :
    @TSeq.nth β (List β) (@listSeq β ⟨f default⟩) (s.map f) i = f (TSeq.nth s i) := by
  change @listNth β ⟨f default⟩ (s.map f) i = f (listNth s i)
  simp only [listNth, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · cases s[(i - 1).toNat]? <;> rfl
  · rfl

theorem listSeq_map_append (s : List α) (x : α) :
    @TSeq.append β (List β) (@listSeq β ⟨f default⟩) (s.map f) (f x) = (TSeq.append s x).map f := by
  change s.map f ++ [f x] = (s ++ [x]).map f
  rw [List.map_append]
  rfl

theorem listSeq_map_append_of_rightInverse {g : β → α} (fg : ∀ x, f (g x) = x)
    (s : List α) (x : β) :
    @TSeq.append β (List β) (@listSeq β ⟨f default⟩) (s.map f) x = (TSeq.append s (g x)).map f := by
  simpa only [fg] using listSeq_map_append f s (g x)

theorem listSeq_map_concat (s t : List α) :
    @TSeq.concat β (List β) (@listSeq β ⟨f default⟩) (s.map f) (t.map f) = (TSeq.concat s t).map f :=
  List.map_append.symm

theorem listSeq_map_head (s : List α) :
    @TSeq.head β (List β) (@listSeq β ⟨f default⟩) (s.map f) = f (TSeq.head s) := by
  cases s <;> rfl

theorem listSeq_map_tail (s : List α) :
    @TSeq.tail β (List β) (@listSeq β ⟨f default⟩) (s.map f) = (TSeq.tail s).map f := by
  cases s <;> rfl

theorem listSeq_map_subSeq (s : List α) (lo hi : Int) :
    @TSeq.subSeq β (List β) (@listSeq β ⟨f default⟩) (s.map f) lo hi = (TSeq.subSeq s lo hi).map f := by
  change @listSubSeq β ⟨f default⟩ (s.map f) lo hi = (listSubSeq s lo hi).map f
  simp only [listSubSeq, List.map_map, Function.comp_def]
  congr 1
  funext j
  exact listSeq_map_nth f s (lo + j)

end

section
variable {α : Type} [Inhabited α]
@[simp] theorem list_empty : (TSeq.empty : List α) = [] := rfl
@[simp] theorem list_len (l : List α) : TSeq.len l = (l.length : Int) := rfl
@[simp] theorem list_nth (l : List α) (i : Int) : TSeq.nth l i = listNth l i := rfl
@[simp] theorem list_append (l : List α) (e : α) : TSeq.append l e = l ++ [e] := rfl
@[simp] theorem list_concat (l m : List α) : TSeq.concat l m = l ++ m := rfl
@[simp] theorem list_head (l : List α) : TSeq.head l = l.headD default := rfl
@[simp] theorem list_tail (l : List α) : TSeq.tail l = l.tail := rfl
@[simp] theorem list_subSeq (l : List α) (m n : Int) : TSeq.subSeq l m n = listSubSeq l m n := rfl
end

/-- `List`'s operations satisfy the laws. -/
instance listLawful {α : Type} [Inhabited α] : LawfulTSeq α (List α) where
  len_nonneg l := by simp
  len_empty := by simp
  len_append l e := by simp
  nth_append_lt l e i h1 h2 := by
    try simp only [list_len] at *
    have h : (i - 1).toNat < l.length := by omega
    show listNth (l ++ [e]) i = listNth l i
    rw [listNth_of_pos _ h1, listNth_of_pos _ h1, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  nth_append_last l e := by
    try simp only [list_len] at *
    show listNth (l ++ [e]) (l.length + 1) = e
    rw [listNth_of_pos _ (by omega)]
    simp [List.getD_eq_getElem?_getD]
  len_concat l m := by simp
  nth_concat_left l m i h1 h2 := by
    try simp only [list_len] at *
    have h : (i - 1).toNat < l.length := by omega
    show listNth (l ++ m) i = listNth l i
    rw [listNth_of_pos _ h1, listNth_of_pos _ h1, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  nth_concat_right l m i h1 h2 := by
    try simp only [list_len] at *
    have hge : l.length ≤ (i - 1).toNat := by omega
    have e : (i - 1).toNat - l.length = (i - ↑l.length - 1).toNat := by omega
    show listNth (l ++ m) i = listNth m (i - l.length)
    rw [listNth_of_pos _ (by omega), listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right hge, e]
  head_eq l h := by
    try simp only [list_len] at *
    show l.headD default = listNth l 1
    rw [listNth_of_pos _ (by omega)]
    cases l with
    | nil => simp at h
    | cons x xs => simp [List.getD_eq_getElem?_getD]
  len_tail l h := by
    try simp only [list_len] at *
    cases l with
    | nil => simp at h
    | cons x xs => simp
  nth_tail l i h h1 h2 := by
    try simp only [list_len] at *
    show listNth l.tail i = listNth l (i + 1)
    rw [listNth_of_pos _ h1, listNth_of_pos _ (by omega)]
    cases l with
    | nil => simp at h
    | cons x xs =>
      have e : (i + 1 - 1).toNat = (i - 1).toNat + 1 := by omega
      show xs.getD (i - 1).toNat default = (x :: xs).getD (i + 1 - 1).toNat default
      rw [e, List.getD_cons_succ]
  len_subSeq l m n h := by
    try simp only [list_len] at *
    show ((listSubSeq l m n).length : Int) = n - m + 1
    simp only [listSubSeq, List.length_map, List.length_range]
    omega
  len_subSeq_empty l m n h := by
    try simp only [list_len] at *
    show ((listSubSeq l m n).length : Int) = 0
    simp only [listSubSeq, List.length_map, List.length_range]
    omega
  nth_subSeq l m n i h1 h2 := by
    try simp only [list_len] at *
    show listNth (listSubSeq l m n) i = listNth l (m + i - 1)
    have hk : (i - 1).toNat < (n - m + 1).toNat := by omega
    rw [listNth_of_pos _ h1, List.getD_eq_getElem?_getD, listSubSeq, List.getElem?_map,
      List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  ext l m hlen h := by
    try simp only [list_len] at *
    apply List.ext_getElem?
    intro k
    have hl : l.length = m.length := by omega
    by_cases hk : k < l.length
    · have := h (k + 1) (by omega) (by omega)
      change listNth l (k + 1) = listNth m (k + 1) at this
      rw [listNth_of_pos _ (by omega), listNth_of_pos _ (by omega)] at this
      have e : ((k : Int) + 1 - 1).toNat = k := by omega
      simp only [List.getD_eq_getElem?_getD, e] at this
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hl ▸ hk)] at *
      simpa using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Within the list, `SubSeq` is plain take/drop. -/
theorem listSeq_subSeq_of_le {α : Type} [Inhabited α] (l : List α) (m n : Int)
    (h1 : 1 ≤ m) (h2 : n ≤ l.length) :
    TSeq.subSeq l m n = (l.drop (m - 1).toNat).take (n - m + 1).toNat := by
  show listSubSeq l m n = _
  apply List.ext_getElem?
  intro k
  simp only [listSubSeq, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < (n - m + 1).toNat
  · rw [List.getElem?_range hk]
    simp only [hk, ite_true]
    simp only [Option.map_some]
    rw [listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD]
    have e : (m + ↑k - 1).toNat = (m - 1).toNat + k := by omega
    have hin : (m - 1).toNat + k < l.length := by omega
    rw [e, List.getElem?_eq_getElem hin]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hk)]
    simp [hk]

end TLA
