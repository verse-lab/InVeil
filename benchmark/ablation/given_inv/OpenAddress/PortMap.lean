/-! The port's vocabulary on this counterpart's states (α). The port's sorts
are the counterpart's abbreviations: `writer` is `Fin 2` and `intSeq` is
`List Int`. `tblK` and `maxFp` are theory symbols of both models, set by the
profile. -/

set_option autoImplicit false

-- The port's sorts that the counterpart keeps as abbreviations of the same name.
abbrev port_writer := writer
abbrev port_intSeq := intSeq

-- `tableVal`: table positions 1..4 are the counterpart's slots. Outside them
-- the port's reachable states keep the initial value 0: every write is at a
-- position `mod(_, K)`, which lies in 1..K, and K ≤ 4 in both instances.
def port_tableVal (tableVal : slot → Int) : Int → Int :=
  fun i => if 1 ≤ i ∧ i ≤ 4 then tableVal (slotFor i) else 0

-- `tableEmpty`: as `tableVal`; outside 1..4 the initial `true`.
def port_tableEmpty (tableEmpty : slot → Bool) : Int → Bool :=
  fun i => if 1 ≤ i ∧ i ≤ 4 then tableEmpty (slotFor i) else true

-- `history`: the counterpart keys the two fingerprints {1, maxFp}; which
-- integer the second key stands for is the theory symbol `maxFp`. Any other
-- integer is `false`, as initially: `pick` only adds a member of `fps`.
def port_history (history : fingerprint → Bool) (maxFp : Int) : Int → Bool :=
  fun f => inFps maxFp f && history (fpFor f)

-- Fingerprints are `Int`s: quantifiers over the members of `history` are
-- decided over {1, maxFp}.
theorem portHistoryIn (history : fingerprint → Bool) (maxFp f : Int)
    (h : port_history history maxFp f = true) : f ∈ [1, maxFp] := by
  simp only [port_history, inFps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h.1
instance (history : fingerprint → Bool) (maxFp : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ f, port_history history maxFp f = true ∧ P f) :=
  decidable_of_iff (∃ f ∈ [1, maxFp], port_history history maxFp f = true ∧ P f)
    ⟨fun ⟨f, _, h⟩ => ⟨f, h⟩, fun ⟨f, h⟩ => ⟨f, portHistoryIn history maxFp f h.1, h⟩⟩
instance (history : fingerprint → Bool) (maxFp : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ f, port_history history maxFp f = true → P f) :=
  decidable_of_iff (∀ f ∈ [1, maxFp], port_history history maxFp f = true → P f)
    ⟨fun h f hf => h f (portHistoryIn history maxFp f hf) hf, fun h f _ hf => h f hf⟩

-- Whether an entry is retained by `seqSelect s lo hi bounded`.
def portSeqKeeps (lo hi : Int) (bounded : Bool) (x : Int) : Bool :=
  decide (lo < x ∧ (bounded = false ∨ x < hi))

-- `seqSelect`: the retained entries, in order (`seq_select_*`).
def port_seqSelect : intSeq → Int → Int → Bool → intSeq :=
  fun s lo hi bounded => s.filter (portSeqKeeps lo hi bounded)

-- `seqRank s lo hi bounded i`: how many of the first `i` entries are retained
-- (`seq_rank_*`; `i` clamped to 0..length, where the port leaves it
-- unconstrained).
def port_seqRank : intSeq → Int → Int → Bool → Int → Int :=
  fun s lo hi bounded i => ((s.take i.toNat).filter (portSeqKeeps lo hi bounded)).length

-- `writerIdx`: the bijection onto 0..cardWriter-1.
def port_writerIdx : writer → Int := fun w => (w.val : Int)

-- `inFps`: the fingerprint set {1, maxFp} of the instance.
def port_inFps (maxFp : Int) : Int → Bool := inFps maxFp

-- Theory symbols the counterpart provides as definitions of the same name
-- and type (not as theory symbols), passed through.
def port_capL : Int := capL
def port_minFp : Int := minFp
def port_cardWriter : Int := cardWriter
def port_cardReader : Int := cardReader
