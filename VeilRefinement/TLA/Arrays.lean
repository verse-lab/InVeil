/-! Zero-based arrays with integer indices.
Slices use half-open integer intervals and read every requested entry, including
out-of-domain indices. The concrete instance takes that interpretation as a
parameter so equal arrays always agree, including on out-of-domain reads. -/

namespace TLA

class TArray (α : outParam Type) (σ : Type) where
  len : σ → Int
  get : σ → Int → α
  set : σ → Int → α → σ
  replicate : Int → α → σ
  slice : σ → Int → Int → σ
  concat : σ → σ → σ

class ArrayOutside (α : Type) where
  read : Array α → Int → α

def arrayRead (outside : Array α → Int → α) (a : Array α) (i : Int) : α :=
  if h : 0 ≤ i ∧ i.toNat < a.size then a[i.toNat] else outside a i

instance arrayOps [o : ArrayOutside α] : TArray α (Array α) where
  len a := a.size
  get := arrayRead o.read
  set a i v := if i < 0 then a else a.setIfInBounds i.toNat v
  replicate n v := Array.replicate n.toNat v
  slice a lo hi := Array.ofFn fun j : Fin (hi - lo).toNat => arrayRead o.read a (lo + j.val)
  concat a b := a ++ b

open TArray in
class LawfulTArray (α : outParam Type) (σ : Type) [TArray α σ] : Prop where
  len_nonneg (a : σ) : 0 ≤ len a
  len_set (a : σ) (i : Int) (v : α) : len (set a i v) = len a
  get_set (a : σ) (i j : Int) (v : α) : 0 ≤ j → j < len a →
    get (set a i v) j = if j = i then v else get a j
  len_replicate (n : Int) (v : α) : len (replicate n v : σ) = max 0 n
  get_replicate (n i : Int) (v : α) : 0 ≤ i → i < n → get (replicate n v : σ) i = v
  len_slice (a : σ) (lo hi : Int) : len (slice a lo hi) = max 0 (hi - lo)
  get_slice (a : σ) (lo hi i : Int) : 0 ≤ i → i < hi - lo →
    get (slice a lo hi) i = get a (lo + i)
  len_concat (a b : σ) : len (concat a b) = len a + len b
  get_concat_left (a b : σ) (i : Int) : 0 ≤ i → i < len a → get (concat a b) i = get a i
  get_concat_right (a b : σ) (i : Int) : len a ≤ i → i < len a + len b →
    get (concat a b) i = get b (i - len a)
  ext (a b : σ) : len a = len b →
    (∀ i, 0 ≤ i → i < len a → get a i = get b i) → a = b

instance arrayLawful [o : ArrayOutside α] : LawfulTArray α (Array α) where
  len_nonneg _ := Int.natCast_nonneg _
  len_set a i v := by simp [TArray.len, TArray.set]; split <;> simp
  get_set a i j v hj hj' := by
    change j < (a.size : Int) at hj'
    by_cases neg : i < 0
    · simp [TArray.get, TArray.set, neg, show j ≠ i by omega]
    · have bound : j.toNat < a.size := by omega
      simp [TArray.get, TArray.set, neg, arrayRead, hj, bound, Array.getElem_setIfInBounds,
        show (i.toNat = j.toNat) ↔ j = i by omega]
  len_replicate n v := by simp [TArray.len, TArray.replicate]; omega
  get_replicate n i v h h' := by
    simp [TArray.get, TArray.replicate, arrayRead, h, show i.toNat < n.toNat by omega]
  len_slice a lo hi := by simp [TArray.len, TArray.slice]; omega
  get_slice a lo hi i h h' := by
    simp [TArray.get, TArray.slice, arrayRead, h, show i.toNat < (hi - lo).toNat by omega,
      Int.toNat_of_nonneg h]
  len_concat a b := by simp [TArray.len, TArray.concat]
  get_concat_left a b i h h' := by
    change i < (a.size : Int) at h'
    simp [TArray.get, TArray.concat, arrayRead, h, show i.toNat < a.size by omega,
      show i.toNat < a.size + b.size by omega]
  get_concat_right a b i h h' := by
    change (a.size : Int) ≤ i at h
    change i < (a.size : Int) + b.size at h'
    simp [TArray.get, TArray.len, TArray.concat, arrayRead, h, show 0 ≤ i by omega,
      show i.toNat < a.size + b.size by omega,
      show i.toNat - a.size < b.size by omega,
      show (i - a.size).toNat = i.toNat - a.size by omega]
  ext a b hl h := by
    change (a.size : Int) = b.size at hl
    apply Array.ext (by omega)
    intro i ha hb
    simpa [TArray.get, arrayRead, ha, hb] using h i (by omega) (by change (i : Int) < a.size; omega)

/-- On an in-domain interval the TLA slice is Lean's native extract. -/
theorem arraySlice_eq_extract [ArrayOutside α] (a : Array α) (lo hi : Int)
    (hl : 0 ≤ lo) (hh : hi ≤ a.size) :
    TArray.slice a lo hi = a.extract lo.toNat hi.toNat := by
  apply Array.ext
  · simp [TArray.slice]; omega
  · intro j hj hj'
    have hlen : j < (hi - lo).toNat := by simpa [TArray.slice] using hj
    simp [TArray.slice, Array.getElem_extract, arrayRead, show 0 ≤ lo + j by omega,
      show (lo + j).toNat = lo.toNat + j by omega,
      show lo.toNat + j < a.size by omega]

namespace TArray
variable [TArray α σ]

theorem set_outside [LawfulTArray α σ] (a : σ) (i : Int) (v : α)
    (h : i < 0 ∨ len a ≤ i) : set a i v = a := by
  apply LawfulTArray.ext _ _ (LawfulTArray.len_set a i v)
  intro j hj hlen
  rw [LawfulTArray.len_set] at hlen
  rw [LawfulTArray.get_set a i j v hj hlen, ite_eq_right (by omega)]


/-- Retain the prefix of length n, padding an extension with v. -/
abbrev resize (a : σ) (n : Int) (v : α) : σ :=
  concat (slice a 0 (min n (len a))) (replicate (n - len a) v)

/-- Overwrite from pos, padding any gap between the old end and pos. -/
abbrev write (a : σ) (pos : Int) (data : σ) (pad : α) : σ :=
  concat (concat (resize a pos pad) (slice data (max 0 (-pos)) (len data)))
    (slice a (max 0 (pos + len data)) (len a))

variable [LawfulTArray α σ]

theorem len_resize (a : σ) (n : Int) (v : α) : len (resize a n v) = max 0 n := by
  rw [resize, LawfulTArray.len_concat, LawfulTArray.len_slice, LawfulTArray.len_replicate]
  have := LawfulTArray.len_nonneg a
  omega

theorem get_resize (a : σ) (n i : Int) (v : α) (hi : 0 ≤ i) (hn : i < n) :
    get (resize a n v) i = if i < len a then get a i else v := by
  have hs := LawfulTArray.len_slice a 0 (min n (len a))
  have hr := LawfulTArray.len_replicate (σ := σ) (n - len a) v
  have ha := LawfulTArray.len_nonneg a
  unfold resize
  split
  · rw [LawfulTArray.get_concat_left _ _ _ hi (by omega),
      LawfulTArray.get_slice _ _ _ _ hi (by omega), Int.zero_add]
  · rw [LawfulTArray.get_concat_right _ _ _ (by omega) (by omega),
      LawfulTArray.get_replicate _ _ _ (by omega) (by omega)]

theorem len_write (a : σ) (pos : Int) (data : σ) (pad : α) (hp : 0 ≤ pos) :
    len (write a pos data pad) = max (len a) (pos + len data) := by
  rw [write, LawfulTArray.len_concat, LawfulTArray.len_concat, len_resize,
    LawfulTArray.len_slice, LawfulTArray.len_slice]
  have := LawfulTArray.len_nonneg data
  omega

theorem get_write (a : σ) (pos : Int) (data : σ) (pad : α) (i : Int)
    (hp : 0 ≤ pos) (hi : 0 ≤ i) (hn : i < max (len a) (pos + len data)) :
    get (write a pos data pad) i =
      if i < pos then (if i < len a then get a i else pad)
      else if i < pos + len data then get data (i - pos) else get a i := by
  have hd := LawfulTArray.len_nonneg data
  have cut : max 0 (-pos) = 0 := by omega
  have stop : max 0 (pos + len data) = pos + len data := by omega
  unfold write
  rw [cut, stop]
  have hpref := len_resize a pos pad
  have hdata := LawfulTArray.len_slice data 0 (len data)
  have hleft := LawfulTArray.len_concat (resize a pos pad) (slice data 0 (len data))
  have htail := LawfulTArray.len_slice a (pos + len data) (len a)
  split
  · rw [LawfulTArray.get_concat_left _ _ _ hi (by omega),
      LawfulTArray.get_concat_left _ _ _ hi (by omega), get_resize _ _ _ _ hi (by omega)]
  · split
    · rw [LawfulTArray.get_concat_left _ _ _ hi (by omega),
        LawfulTArray.get_concat_right _ _ _ (by omega) (by omega),
        LawfulTArray.get_slice _ _ _ _ (by omega) (by omega)]
      congr 1 <;> omega
    · rw [LawfulTArray.get_concat_right _ _ _ (by omega) (by omega),
        LawfulTArray.get_slice _ _ _ _ (by omega) (by omega)]
      congr 1 <;> omega

end TArray
end TLA
