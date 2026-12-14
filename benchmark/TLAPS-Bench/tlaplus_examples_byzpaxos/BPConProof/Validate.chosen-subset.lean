-- Keep the former arbitrary-message fixture's two distinct Byzantine quorums.
private abbrev ThreeAcceptorTheory :=
  Theory BPConValue (Fin 3) BPConBallot (Fin 2) BPConQuorum BPConHistory

private def threeAcceptorTheory : ThreeAcceptorTheory where
  isValue _ := true
  isAcc a := a != 2
  bqMember a q := a == 0 || (if q == 0 then a == 1 else a == 2)
  wqMember a _ := a == 0
  vbMem s _ _ := s.getLsbD 0
  ballotNumber b := b.val
  ballotLimit := 0
  previousNumber b := b.elim (-1) fun k => k.val

private theorem threeAcceptorAssumptions :
    Assumptions (ρ := ThreeAcceptorTheory) BPConValue (Fin 3) BPConBallot
      (Fin 2) BPConQuorum BPConHistory threeAcceptorTheory := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro n hn
    change (0 : Int) = -1 ∨ (n : Int) ≤ 0 at hn
    refine ⟨0, ?_⟩
    rcases hn with hn | hn
    · omega
    · change 0 = n
      omega

-- Three acceptors, one ballot and one value give eight Boolean message relations.
example : ChosenSubset.Predicate (value := BPConValue) (bacc := Fin 3) (ballot := BPConBallot)
    (bquorum := Fin 2) (wquorum := BPConQuorum) (vbset := BPConHistory) threeAcceptorTheory := by
  unfold ChosenSubset.Predicate
  dsimp only [instIsSubReaderOfRefl.readFrom_id, threeAcceptorTheory]
  decide
