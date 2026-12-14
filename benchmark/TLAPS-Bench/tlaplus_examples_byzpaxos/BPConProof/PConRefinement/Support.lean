open MultiExtractor

abbrev BPConValue := Fin 1
abbrev BPConBallot := Fin 1
abbrev BPConAcceptor := Fin 2
abbrev BPConQuorum := Fin 1
abbrev BPConHistory := BitVec 1

abbrev configuredSorts : Instantiation where
  value := BPConValue
  ballot := BPConBallot
  bacc := BPConAcceptor
  bquorum := BPConQuorum
  wquorum := BPConQuorum
  vbset := BPConHistory

abbrev ConfiguredTheory :=
  Theory BPConValue BPConAcceptor BPConBallot BPConQuorum BPConQuorum BPConHistory

def configuredTheory : ConfiguredTheory where
  isValue _ := true
  isAcc a := a == 0
  bqMember a _ := a == 0
  wqMember a _ := a == 0
  vbMem s _ _ := s.getLsbD 0
  ballotNumber b := b.val
  ballotLimit := 0
  previousNumber b := b.elim (-1) fun k => k.val

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) BPConValue BPConAcceptor BPConBallot
      BPConQuorum BPConQuorum BPConHistory configuredTheory := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro n hn
    change (0 : Int) = -1 ∨ (n : Int) ≤ 0 at hn
    refine ⟨0, ?_⟩
    rcases hn with hn | hn
    · omega
    · change 0 = n
      omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) BPConValue BPConAcceptor BPConBallot
      BPConQuorum BPConQuorum BPConHistory configuredTheory) :=
  ⟨configuredAssumptions⟩

instance {bacc ballot value bquorum wquorum vbset : Type}
    [Veil.Enumeration bacc] [Veil.Enumeration ballot] [Veil.Enumeration value]
    [Veil.Enumeration bquorum] [Veil.Enumeration wquorum] [Veil.Enumeration vbset] [DecidableEq value]
    (bqMember : bacc → bquorum → Bool) (wqMember : bacc → wquorum → Bool)
    (vbMem : vbset → value → ballot → Bool) (ballotNumber : ballot → Nat)
    (previousNumber : Option ballot → Int)
    (knowsSent : bacc → bacc → ballot → Option ballot → Option value → vbset → Bool)
    (a : bacc) (b : ballot) (v : value) :
    Decidable (pconKnowsSafeAt bqMember wqMember vbMem ballotNumber previousNumber knowsSent a b v) := by
  unfold pconKnowsSafeAt
  infer_instance

instance {α β γ δ : Type} [Veil.Enumeration α] [Veil.Enumeration β]
    [Veil.Enumeration γ] [Veil.Enumeration δ] (S sent : α → β → γ → δ → Bool) :
    Decidable (ReceiptSubset S sent) :=
  inferInstanceAs (Decidable (∀ a b c d, S a b c d = true → sent a b c d = true))

instance (priority := high + 300) {α β γ δ : Type}
    [Veil.Enumeration (α × β × γ × δ)] [DecidableEq (α × β × γ × δ)]
    (sent : α → β → γ → δ → Bool) :
    Candidates (fun S => ReceiptSubset S sent) where
  find := fun _ =>
    ((Veil.Enumeration.allValues (α := α × β × γ × δ)).filter
      (fun r => sent r.1 r.2.1 r.2.2.1 r.2.2.2)).sublists.map
      (fun rs a b c d => decide ((a, b, c, d) ∈ rs))
  find_iff := by
    intro S
    rw [List.mem_map]
    constructor
    · rintro ⟨rs, hsub, rfl⟩ a b c d hr
      have hm : (a, b, c, d) ∈ rs := of_decide_eq_true hr
      exact (List.mem_filter.mp ((List.mem_sublists.mp hsub).subset hm)).2
    · intro h
      let available := (Veil.Enumeration.allValues (α := α × β × γ × δ)).filter
        (fun r => sent r.1 r.2.1 r.2.2.1 r.2.2.2)
      let rs := available.filter (fun r => S r.1 r.2.1 r.2.2.1 r.2.2.2)
      refine ⟨rs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
      funext a b c d
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, rs, available, List.mem_filter, Veil.Enumeration.complete,
        true_and]
      exact ⟨And.right, fun hs => ⟨h a b c d hs, hs⟩⟩

instance {α : Type} [Veil.Enumeration α] (p : α → Prop) :
    Decidable (FiniteReceipts p) :=
  isTrue ⟨Veil.Enumeration.allValues, fun r _ => Veil.Enumeration.complete r⟩
