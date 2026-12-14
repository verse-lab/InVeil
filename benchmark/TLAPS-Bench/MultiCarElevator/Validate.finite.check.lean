-- Two people, two elevators and the floors 1 and 2.
set_option veil.violationIsError false in
#model_check {
  person := Fin 2,
  elevator := Fin 2,
  floor := Fin 2,
  peopleMap := MultiCarElevatorFinite.Rows MultiCarElevatorFinite.PersonRec,
  positionMap := MultiCarElevatorFinite.Rows (MultiCarElevatorFinite.Position direction_IndT),
  personSet := MultiCarElevatorFinite.PersonSet,
  elevatorSet := Bool × Bool,
  location := MultiCarElevatorFinite.Location,
  personRec := MultiCarElevatorFinite.PersonRec,
  position := MultiCarElevatorFinite.Position direction_IndT
} {
  floorNumber := fun f => f.val + 1,
  floorLocation := fun f => (false, f),
  carLocation := fun e => (true, e),
  makePerson := fun l d w => (l, d, w),
  personLocation := Prod.fst,
  personDestination := fun r => r.2.1,
  personWaiting := fun r => r.2.2,
  makePosition := Prod.mk,
  positionFloor := Prod.fst,
  positionDirection := Prod.snd,
  peopleAt := MultiCarElevatorFinite.readRow,
  peopleUpdate := MultiCarElevatorFinite.updateRow,
  peopleEnter := MultiCarElevatorFinite.enter,
  peopleExit := MultiCarElevatorFinite.exit,
  positionAt := MultiCarElevatorFinite.readRow,
  positionUpdate := MultiCarElevatorFinite.updateRow,
  personMem := fun p s => MultiCarElevatorFinite.readRow s p,
  waitingAt := MultiCarElevatorFinite.waitingAt .Up .Down,
  elevatorMem := fun e s => MultiCarElevatorFinite.readRow s e,
  chosenElevator := fun s e => if e = 0 then s.1 else !s.1 && s.2
}
