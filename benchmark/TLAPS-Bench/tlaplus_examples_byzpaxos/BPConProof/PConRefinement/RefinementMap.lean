-- The refinement substitutes PmaxBal and the five-tag msgs view.
refinement_map PConRefinement {
  sorts value := value
        acceptor := bacc
        ballot := ballot
        quorum := bquorum
  theory_map th => {
    isValue := th.isValue
    isAcceptor := th.isAcc
    member := fun a q => th.isAcc a && th.bqMember a q
    ballotNumber := th.ballotNumber
    previousNumber := th.previousNumber
  }
  state_map c => {
    -- For real acceptors every 1b/2b send sets the concrete maxBal to
    -- its ballot, and the three real-acceptor sends never decrease maxBal.
    -- It is therefore an upper bound for the scan, not the projected promise.
    maxBal := fun a => if th.isAcc a then
      (List.range (c.maxBal a + 1).toNat).foldl (fun best n =>
        if (∃ b, th.ballotNumber b = n ∧
            ((∃ mb mv hist, c.sent1b a b mb mv hist = true) ∨
              ∃ v, c.sent2b a b v = true))
        then (n : Int) else best) (-1 : Int)
      else -1
    maxVBal := fun a => if th.isAcc a then c.maxVBal a else none
    maxVVal := fun a => if th.isAcc a then c.maxVVal a else none
    sent1a := c.sent1a
    sent1b := fun a b mb mv => th.isAcc a && decide (∃ hist, c.sent1b a b mb mv hist = true)
    sent1c := fun b v => c.sent1c b v && decide
      (∃ a, th.isAcc a = true ∧
        pconKnowsSafeAt th.bqMember th.wqMember th.vbMem th.ballotNumber th.previousNumber c.knowsSent a b v)
    sent2a := fun b v => th.isValue v && decide
      (∃ q, ∀ a, th.isAcc a = true → th.bqMember a q = true → c.sent2av a b v = true)
    sent2b := fun a b v => th.isAcc a && c.sent2b a b v
  }
}
