refinement_map SVSpec {
  sorts participant := participant
        ballot := ballot
  theory_map th => { Participant := th.Participant
                     ballotValue := th.ballotValue
                     zeroBallot := th.zeroBallot }
  state_map c => { maxBal := fun p => if th.Participant p then c.maxBalField p p else th.zeroBallot }
}
