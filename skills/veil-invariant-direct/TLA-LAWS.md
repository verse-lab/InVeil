# TLA standard-module laws

Look up the operation or law under its module below. Each signature includes
its argument order, side conditions and conclusion. In hand proofs, apply
the qualified law to the values in the goal. Lean resolves the class instance.

| Module | What the symbolic checker sees |
| --- | --- |
| FinSet | `TLA.FinSet` is the class for TLA+ sets: membership, `{}`, insertion, removal, `\cap`, `\cup`, `\` and integer cardinality. The model supplies its selected laws as assumptions. Import `VeilRefinement.TLA.FinSet` for the lawful Mathlib `Finset` instance. |
| FiniteSets | Veil's `TSet` and `LawfulTSet` are for executable counterparts only, never a model's sets: `TLA.FinSet.ofLawfulTSet` (`FinSetOfTSet`) gives a `TSet` its `FinSet` operations, and `ofLawfulTSet_lawful` its laws. |
| Arrays | Indices start at 0. Slices use half-open intervals. On `Array α`, `ArrayOutside.read` supplies out-of-domain values. |
| Sequences | Indices start at 1. With the operations class the solver gets the laws the model states as assumptions. Use `LawfulTSeq` fields on a lawful instance in Lean. |
| FinMap | The operations class provides partial-domain maps. The model's assumptions supply SMT laws. Import `VeilRefinement.TLA.FinMap` separately. Compare lookups at keys in the domain for extensionality. |
| Bags | Veil's `TMultiset` has `empty`, `insert`, `remove`, `contains`, `count`, `size` and `toList`. Instantiating `LawfulTMultiset` exposes first-order multiplicity laws to SMT. Use `toList_count`, `TLA.count_addMessages` and `TLA.count_filtered` in Lean for enumeration and bulk operations. |
| Order | Veil's `TotalOrder` provides `le`, `le_refl`, `le_trans`, `le_antisymm` and `le_total`. Instantiating `SuccOrder` provides the successor laws below. Concrete instances interpret successor as adding one. |

Importing a theorem makes its name available to Lean. SMT uses the assumptions
and translatable instance fields in the current VC. Check the model's
instances before relying on a law. Use a specialized instance of a law in a
hand proof when SMT does not find the instantiation.

<!-- generated class fields -->

## ArrayEnumeration

- `TLA.ArrayEnumeration.sized [Veil.Enumeration α] (n : Int) : MultiExtractor.Candidates (fun a : σ => TArray.len a = n)`

<details><summary>Lean theorems</summary>

- `TLA.mem_arraysOfLength [Veil.Enumeration α] (n : Int) (a : Array α) : a ∈ arraysOfLength n ↔ (a.size : Int) = n`

</details>

## Arrays

- `TLA.TArray.len : σ → Int`
- `TLA.TArray.get : σ → Int → α`
- `TLA.TArray.set : σ → Int → α → σ`
- `TLA.TArray.replicate : Int → α → σ`
- `TLA.TArray.slice : σ → Int → Int → σ`
- `TLA.TArray.concat : σ → σ → σ`

- `TLA.ArrayOutside.read : Array α → Int → α`

- `TLA.LawfulTArray.len_nonneg (a : σ) : 0 ≤ len a`
- `TLA.LawfulTArray.len_set (a : σ) (i : Int) (v : α) : len (set a i v) = len a`
- `TLA.LawfulTArray.get_set (a : σ) (i j : Int) (v : α) : 0 ≤ j → j < len a → get (set a i v) j = if j = i then v else get a j`
- `TLA.LawfulTArray.len_replicate (n : Int) (v : α) : len (replicate n v : σ) = max 0 n`
- `TLA.LawfulTArray.get_replicate (n i : Int) (v : α) : 0 ≤ i → i < n → get (replicate n v : σ) i = v`
- `TLA.LawfulTArray.len_slice (a : σ) (lo hi : Int) : len (slice a lo hi) = max 0 (hi - lo)`
- `TLA.LawfulTArray.get_slice (a : σ) (lo hi i : Int) : 0 ≤ i → i < hi - lo → get (slice a lo hi) i = get a (lo + i)`
- `TLA.LawfulTArray.len_concat (a b : σ) : len (concat a b) = len a + len b`
- `TLA.LawfulTArray.get_concat_left (a b : σ) (i : Int) : 0 ≤ i → i < len a → get (concat a b) i = get a i`
- `TLA.LawfulTArray.get_concat_right (a b : σ) (i : Int) : len a ≤ i → i < len a + len b → get (concat a b) i = get b (i - len a)`
- `TLA.LawfulTArray.ext (a b : σ) : len a = len b → (∀ i, 0 ≤ i → i < len a → get a i = get b i) → a = b`

<details><summary>Lean theorems</summary>

- `TLA.arraySlice_eq_extract [ArrayOutside α] (a : Array α) (lo hi : Int) (hl : 0 ≤ lo) (hh : hi ≤ a.size) : TArray.slice a lo hi = a.extract lo.toNat hi.toNat`
- `TLA.TArray.set_outside [LawfulTArray α σ] (a : σ) (i : Int) (v : α) (h : i < 0 ∨ len a ≤ i) : set a i v = a`
- `TLA.TArray.len_resize (a : σ) (n : Int) (v : α) : len (resize a n v) = max 0 n`
- `TLA.TArray.get_resize (a : σ) (n i : Int) (v : α) (hi : 0 ≤ i) (hn : i < n) : get (resize a n v) i = if i < len a then get a i else v`
- `TLA.TArray.len_write (a : σ) (pos : Int) (data : σ) (pad : α) (hp : 0 ≤ pos) : len (write a pos data pad) = max (len a) (pos + len data)`
- `TLA.TArray.get_write (a : σ) (pos : Int) (data : σ) (pad : α) (i : Int) (hp : 0 ≤ pos) (hi : 0 ≤ i) (hn : i < max (len a) (pos + len data)) : get (write a pos data pad) i = if i < pos then (if i < len a then get a i else pad) else if i < pos + len data then get data (i - pos) else get a i`

</details>

## Bags

- `TLA.BagMembership.contains : α → κ → Bool`
- `TLA.BagMembership.enumerate (bag : κ) : Veil.Enumeration { x : α // contains x bag = true }`

- `TLA.LawfulTMultiset.contains_count : ∀ (m : α) (b : κ), TMultiset.contains m b = true ↔ TMultiset.count m b > 0`
- `TLA.LawfulTMultiset.count_insert_self : ∀ (m : α) (b : κ), TMultiset.count m (TMultiset.insert m b) = TMultiset.count m b + 1`
- `TLA.LawfulTMultiset.count_insert_other : ∀ (m m' : α) (b : κ), m ≠ m' → TMultiset.count m (TMultiset.insert m' b) = TMultiset.count m b`
- `TLA.LawfulTMultiset.count_remove_self : ∀ (m : α) (b : κ), TMultiset.count m (TMultiset.remove m b) = TMultiset.count m b - 1`
- `TLA.LawfulTMultiset.count_remove_other : ∀ (m m' : α) (b : κ), m ≠ m' → TMultiset.count m (TMultiset.remove m' b) = TMultiset.count m b`
- `TLA.LawfulTMultiset.toList_count : ∀ [DecidableEq α] (m : α) (b : κ), (TMultiset.toList b).count m = TMultiset.count m b`

<details><summary>Lean theorems</summary>

- `TLA.count_addMessages (m : α) (b : κ) (messages : List α) : TMultiset.count m (addMessages b messages) = TMultiset.count m b + messages.count m`
- `TLA.count_filtered (p : α → Bool) (m : α) (messages : List α) : (messages.filter p).count m = if p m then messages.count m else 0`

</details>

## FinMap

- `TLA.FinMap.empty : μ`
- `TLA.FinMap.has : α → μ → Bool`
- `TLA.FinMap.lookup : μ → α → β`
- `TLA.FinMap.put : μ → α → β → μ`
- `TLA.FinMap.erase : μ → α → μ`

- `TLA.LawfulFinMap.ext : ∀ a b : μ, (∀ k, FinMap.has k a = FinMap.has k b) → (∀ k, FinMap.has k a → FinMap.lookup a k = FinMap.lookup b k) → a = b`
- `TLA.LawfulFinMap.has_empty : ∀ k, ¬ FinMap.has k (FinMap.empty : μ)`
- `TLA.LawfulFinMap.has_put : ∀ (m : μ) k k' v, FinMap.has k (FinMap.put m k' v) ↔ k = k' ∨ FinMap.has k m`
- `TLA.LawfulFinMap.lookup_put_self : ∀ (m : μ) k v, FinMap.lookup (FinMap.put m k v) k = v`
- `TLA.LawfulFinMap.lookup_put_other : ∀ (m : μ) k k' v, k ≠ k' → FinMap.lookup (FinMap.put m k' v) k = FinMap.lookup m k`
- `TLA.LawfulFinMap.has_erase : ∀ (m : μ) k k', FinMap.has k (FinMap.erase m k') ↔ k ≠ k' ∧ FinMap.has k m`
- `TLA.LawfulFinMap.lookup_erase_other : ∀ (m : μ) k k', k ≠ k' → FinMap.lookup (FinMap.erase m k') k = FinMap.lookup m k`

<details><summary>Lean theorems</summary>

- `TLA.finmap_empty : (FinMap.empty : Finmap (fun _ : α => β)) = ∅`
- `TLA.finmap_has (k : α) (m : Finmap (fun _ : α => β)) : FinMap.has k m = decide (k ∈ m)`
- `TLA.finmap_lookup (m : Finmap (fun _ : α => β)) (k : α) : FinMap.lookup m k = (m.lookup k).getD default`
- `TLA.finmap_put (m : Finmap (fun _ : α => β)) (k : α) (v : β) : FinMap.put m k v = m.insert k v`
- `TLA.finmap_erase (m : Finmap (fun _ : α => β)) (k : α) : FinMap.erase m k = m.erase k`

</details>

## FinSet

- `TLA.FinSet.mem : α → κ → Bool`
- `TLA.FinSet.empty : κ`
- `TLA.FinSet.insert : α → κ → κ`
- `TLA.FinSet.remove : α → κ → κ`
- `TLA.FinSet.inter : κ → κ → κ`
- `TLA.FinSet.union : κ → κ → κ`
- `TLA.FinSet.diff : κ → κ → κ`
- `TLA.FinSet.card : κ → Int`

- `TLA.LawfulFinSet.ext : ∀ a b : κ, (∀ x, FinSet.mem x a = FinSet.mem x b) → a = b`
- `TLA.LawfulFinSet.mem_empty : ∀ x, ¬ FinSet.mem x (FinSet.empty : κ)`
- `TLA.LawfulFinSet.mem_insert : ∀ x y (s : κ), FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s`
- `TLA.LawfulFinSet.mem_remove : ∀ x y (s : κ), FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s`
- `TLA.LawfulFinSet.mem_inter : ∀ x (a b : κ), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b`
- `TLA.LawfulFinSet.mem_union : ∀ x (a b : κ), FinSet.mem x (FinSet.union a b) ↔ FinSet.mem x a ∨ FinSet.mem x b`
- `TLA.LawfulFinSet.mem_diff : ∀ x (a b : κ), FinSet.mem x (FinSet.diff a b) ↔ FinSet.mem x a ∧ ¬ FinSet.mem x b`
- `TLA.LawfulFinSet.card_nonneg : ∀ s : κ, 0 ≤ FinSet.card s`
- `TLA.LawfulFinSet.card_empty : FinSet.card (FinSet.empty : κ) = 0`
- `TLA.LawfulFinSet.card_insert : ∀ x (s : κ), FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1`
- `TLA.LawfulFinSet.card_remove : ∀ x (s : κ), FinSet.card (FinSet.remove x s) = FinSet.card s - if FinSet.mem x s then 1 else 0`
- `TLA.LawfulFinSet.card_union : ∀ a b : κ, FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b`
- `TLA.LawfulFinSet.card_diff : ∀ a b : κ, FinSet.card (FinSet.diff a b) + FinSet.card (FinSet.inter a b) = FinSet.card a`
- `TLA.LawfulFinSet.card_le_of_subset : ∀ a b : κ, (∀ x, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b`

<details><summary>Lean theorems</summary>

- `TLA.finset_mem (x : α) (s : Finset α) : FinSet.mem x s = decide (x ∈ s)`
- `TLA.finset_empty : (FinSet.empty : Finset α) = ∅`
- `TLA.finset_insert (x : α) (s : Finset α) : FinSet.insert x s = Insert.insert x s`
- `TLA.finset_remove (x : α) (s : Finset α) : FinSet.remove x s = s.erase x`
- `TLA.finset_inter (a b : Finset α) : FinSet.inter a b = a ∩ b`
- `TLA.finset_union (a b : Finset α) : FinSet.union a b = a ∪ b`
- `TLA.finset_diff (a b : Finset α) : FinSet.diff a b = a \ b`
- `TLA.finset_card (s : Finset α) : FinSet.card s = (s.card : Int)`

</details>

## FinSetMembers

- `TLA.FinSetMembers.enumerate (s : κ) : Veil.Enumeration { x : α // FinSet.mem x s = true }`

## FinSetOfTSet

<details><summary>Lean theorems</summary>

- `TLA.FinSet.ofLawfulTSet_lawful : @LawfulFinSet α κ FinSet.ofLawfulTSet`

</details>

## FiniteSets

- `TLA.LawfulTSet.toList_nodup : ∀ s : κ, (TSet.toList s).Nodup`
- `TLA.LawfulTSet.count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length`
- `TLA.LawfulTSet.intersection_contains : ∀ (a b : κ) (x : α), TSet.contains x (TSet.intersection a b) = (TSet.contains x a && TSet.contains x b)`
- `TLA.LawfulTSet.ext : ∀ a b : κ, (∀ x, TSet.contains x a = TSet.contains x b) → a = b`
- `TLA.LawfulTSet.count_eq_zero : ∀ s : κ, TSet.count s = 0 ↔ ∀ x, TSet.contains x s = false`
- `TLA.LawfulTSet.count_le_of_subset : ∀ a b : κ, (∀ x, TSet.contains x a = true → TSet.contains x b = true) → TSet.count a ≤ TSet.count b`
- `TLA.LawfulTSet.count_union_add_count_intersection : ∀ a b : κ, TSet.count (TSet.union a b) + TSet.count (TSet.intersection a b) = TSet.count a + TSet.count b`
- `TLA.LawfulTSet.count_diff_add_count_intersection : ∀ a b : κ, TSet.count (TSet.diff a b) + TSet.count (TSet.intersection a b) = TSet.count a`

<details><summary>Lean theorems</summary>

- `TLA.LawfulTSet.count_eq_of_mem_iff (nodup : ∀ s : κ, (TSet.toList s).Nodup) (count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length) (s : κ) (l : List α) (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ TSet.contains x s = true) : TSet.count s = l.length`
- `TLA.LawfulTSet.ofCore (toList_nodup : ∀ s : κ, (TSet.toList s).Nodup) (count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length) (intersection_contains : ∀ (a b : κ) (x : α), TSet.contains x (TSet.intersection a b) = (TSet.contains x a && TSet.contains x b)) (ext : ∀ a b : κ, (∀ x, TSet.contains x a = TSet.contains x b) → a = b) : LawfulTSet α κ`

</details>

## Order

- `TLA.SuccOrder.le : t → t → Prop`
- `TLA.SuccOrder.succ : t → t`
- `TLA.SuccOrder.le_refl : ∀ x, le x x`
- `TLA.SuccOrder.le_trans : ∀ x y z, le x y → le y z → le x z`
- `TLA.SuccOrder.le_antisymm : ∀ x y, le x y → le y x → x = y`
- `TLA.SuccOrder.le_total : ∀ x y, le x y ∨ le y x`
- `TLA.SuccOrder.le_succ : ∀ x, le x (succ x)`
- `TLA.SuccOrder.succ_ne : ∀ x, succ x ≠ x`
- `TLA.SuccOrder.succ_le_of_lt : ∀ x y, le x y → x ≠ y → le (succ x) y`

## Sequences

- `TLA.TSeq.empty : σ`
- `TLA.TSeq.len : σ → Int`
- `TLA.TSeq.nth : σ → Int → α`
- `TLA.TSeq.append : σ → α → σ`
- `TLA.TSeq.concat : σ → σ → σ`
- `TLA.TSeq.head : σ → α`
- `TLA.TSeq.tail : σ → σ`
- `TLA.TSeq.subSeq : σ → Int → Int → σ`

- `TLA.LawfulTSeq.len_nonneg : ∀ s : σ, 0 ≤ len s`
- `TLA.LawfulTSeq.len_empty : len (empty : σ) = 0`
- `TLA.LawfulTSeq.len_append : ∀ (s : σ) (e : α), len (append s e) = len s + 1`
- `TLA.LawfulTSeq.nth_append_lt : ∀ (s : σ) (e : α) (i : Int), 1 ≤ i → i ≤ len s → nth (append s e) i = nth s i`
- `TLA.LawfulTSeq.nth_append_last : ∀ (s : σ) (e : α), nth (append s e) (len s + 1) = e`
- `TLA.LawfulTSeq.len_concat : ∀ s t : σ, len (concat s t) = len s + len t`
- `TLA.LawfulTSeq.nth_concat_left : ∀ (s t : σ) (i : Int), 1 ≤ i → i ≤ len s → nth (concat s t) i = nth s i`
- `TLA.LawfulTSeq.nth_concat_right : ∀ (s t : σ) (i : Int), len s < i → i ≤ len s + len t → nth (concat s t) i = nth t (i - len s)`
- `TLA.LawfulTSeq.head_eq : ∀ s : σ, 0 < len s → head s = nth s 1`
- `TLA.LawfulTSeq.len_tail : ∀ s : σ, 0 < len s → len (tail s) = len s - 1`
- `TLA.LawfulTSeq.nth_tail : ∀ (s : σ) (i : Int), 0 < len s → 1 ≤ i → i ≤ len s - 1 → nth (tail s) i = nth s (i + 1)`
- `TLA.LawfulTSeq.len_subSeq : ∀ (s : σ) (m n : Int), 0 ≤ n - m + 1 → len (subSeq s m n) = n - m + 1`
- `TLA.LawfulTSeq.len_subSeq_empty : ∀ (s : σ) (m n : Int), n - m + 1 < 0 → len (subSeq s m n) = 0`
- `TLA.LawfulTSeq.nth_subSeq : ∀ (s : σ) (m n i : Int), 1 ≤ i → i ≤ n - m + 1 → nth (subSeq s m n) i = nth s (m + i - 1)`
- `TLA.LawfulTSeq.ext : ∀ s t : σ, len s = len t → (∀ i : Int, 1 ≤ i → i ≤ len s → nth s i = nth t i) → s = t`

- `TLA.ListSeqDefault.value : α`

<details><summary>Lean theorems</summary>

- `TLA.TSeq.transport_empty : @TSeq.empty β σ (seq.transport f g) = seq.empty`
- `TLA.TSeq.transport_len (s : σ) : @TSeq.len β σ (seq.transport f g) s = seq.len s`
- `TLA.TSeq.transport_nth (s : σ) (i : Int) : @TSeq.nth β σ (seq.transport f g) s i = f (seq.nth s i)`
- `TLA.TSeq.transport_append (s : σ) (x : β) : @TSeq.append β σ (seq.transport f g) s x = seq.append s (g x)`
- `TLA.TSeq.transport_concat (s t : σ) : @TSeq.concat β σ (seq.transport f g) s t = seq.concat s t`
- `TLA.TSeq.transport_head (s : σ) : @TSeq.head β σ (seq.transport f g) s = f (seq.head s)`
- `TLA.TSeq.transport_tail (s : σ) : @TSeq.tail β σ (seq.transport f g) s = seq.tail s`
- `TLA.TSeq.transport_subSeq (s : σ) (lo hi : Int) : @TSeq.subSeq β σ (seq.transport f g) s lo hi = seq.subSeq s lo hi`
- `TLA.LawfulTSeq.transport {α β σ : Type} {seq : TSeq α σ} (law : @LawfulTSeq α σ seq) (f : α → β) (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : @LawfulTSeq β σ (seq.transport f g)`
- `TLA.listNth_of_pos {α : Type} [Inhabited α] (l : List α) {i : Int} (h : 1 ≤ i) : listNth l i = l.getD (i - 1).toNat default`
- `TLA.listMap_ite {α β : Type} (f : α → β) (p : Prop) {_ : Decidable p} (s t : List α) : (if p then s.map f else t.map f) = (if p then s else t).map f`
- `TLA.listSeq_map_len (s : List α) : @TSeq.len β (List β) (@listSeq β ⟨f default⟩) (s.map f) = TSeq.len s`
- `TLA.listSeq_map_nth (s : List α) (i : Int) : @TSeq.nth β (List β) (@listSeq β ⟨f default⟩) (s.map f) i = f (TSeq.nth s i)`
- `TLA.listSeq_map_append (s : List α) (x : α) : @TSeq.append β (List β) (@listSeq β ⟨f default⟩) (s.map f) (f x) = (TSeq.append s x).map f`
- `TLA.listSeq_map_append_of_rightInverse {g : β → α} (fg : ∀ x, f (g x) = x) (s : List α) (x : β) : @TSeq.append β (List β) (@listSeq β ⟨f default⟩) (s.map f) x = (TSeq.append s (g x)).map f`
- `TLA.listSeq_map_concat (s t : List α) : @TSeq.concat β (List β) (@listSeq β ⟨f default⟩) (s.map f) (t.map f) = (TSeq.concat s t).map f`
- `TLA.listSeq_map_head (s : List α) : @TSeq.head β (List β) (@listSeq β ⟨f default⟩) (s.map f) = f (TSeq.head s)`
- `TLA.listSeq_map_tail (s : List α) : @TSeq.tail β (List β) (@listSeq β ⟨f default⟩) (s.map f) = (TSeq.tail s).map f`
- `TLA.listSeq_map_subSeq (s : List α) (lo hi : Int) : @TSeq.subSeq β (List β) (@listSeq β ⟨f default⟩) (s.map f) lo hi = (TSeq.subSeq s lo hi).map f`
- `TLA.list_empty : (TSeq.empty : List α) = []`
- `TLA.list_len (l : List α) : TSeq.len l = (l.length : Int)`
- `TLA.list_nth (l : List α) (i : Int) : TSeq.nth l i = listNth l i`
- `TLA.list_append (l : List α) (e : α) : TSeq.append l e = l ++ [e]`
- `TLA.list_concat (l m : List α) : TSeq.concat l m = l ++ m`
- `TLA.list_head (l : List α) : TSeq.head l = l.headD default`
- `TLA.list_tail (l : List α) : TSeq.tail l = l.tail`
- `TLA.list_subSeq (l : List α) (m n : Int) : TSeq.subSeq l m n = listSubSeq l m n`
- `TLA.listSeq_subSeq_of_le {α : Type} [Inhabited α] (l : List α) (m n : Int) (h1 : 1 ≤ m) (h2 : n ≤ l.length) : TSeq.subSeq l m n = (l.drop (m - 1).toNat).take (n - m + 1).toNat`

</details>
