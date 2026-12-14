import VeilRefinement.Frontend

/-! Finite counterpart of the revised model. Each map has two rows ordered by
the keys in the profile. A location pairs its discriminator with an ID. -/
namespace MultiCarElevatorFinite

abbrev Id := Fin 2
abbrev Location := Bool × Id
abbrev PersonRec := Location × Id × Bool
abbrev Position (direction : Type) := Id × direction
abbrev Rows (α : Type) := α × α
abbrev PersonSet := Bool × Bool

def readRow (m : Rows α) (i : Id) : α :=
  if i = 0 then m.1 else m.2

def updateRow (m : Rows α) (i : Id) (a : α) : Rows α :=
  if i = 0 then (a, m.2) else (m.1, a)

def enter (m : Rows PersonRec) (s : PersonSet) (e : Id) : Rows PersonRec :=
  let enterRow (r : PersonRec) (selected : Bool) :=
    if selected then ((true, e), r.2.1, r.2.2) else r
  (enterRow m.1 s.1, enterRow m.2 s.2)

def exit (m : Rows PersonRec) (s : PersonSet) (f : Id) : Rows PersonRec :=
  let exitRow (r : PersonRec) (selected : Bool) :=
    if selected then ((false, f), r.2.1, false) else r
  (exitRow m.1 s.1, exitRow m.2 s.2)

def getDirection (up down : direction) (f t : Id) : direction :=
  if t.val > f.val then up else down

def waitingAt [DecidableEq direction] (up down : direction) (m : Rows PersonRec)
    (f : Id) (d : direction) : PersonSet :=
  let waits (r : PersonRec) :=
    decide (r.1 = (false, f) ∧ r.2.2 = true ∧ getDirection up down f r.2.1 = d)
  (waits m.1, waits m.2)

end MultiCarElevatorFinite

veil module MultiCarElevator

type person
type elevator
type floor
enum direction = {Up, Down, Stationary}
type peopleMap
type positionMap
type personSet
type elevatorSet
type location
type personRec
type position

immutable function floorNumber : floor → Nat
immutable function floorLocation : floor → location
immutable function carLocation : elevator → location
immutable function makePerson : location → floor → Bool → personRec
immutable function personLocation : personRec → location
immutable function personDestination : personRec → floor
immutable function personWaiting : personRec → Bool
immutable function makePosition : floor → direction → position
immutable function positionFloor : position → floor
immutable function positionDirection : position → direction
immutable function peopleAt : peopleMap → person → personRec
immutable function peopleUpdate : peopleMap → person → personRec → peopleMap
immutable function peopleEnter : peopleMap → personSet → elevator → peopleMap
immutable function peopleExit : peopleMap → personSet → floor → peopleMap
immutable function positionAt : positionMap → elevator → position
immutable function positionUpdate : positionMap → elevator → position → positionMap
immutable relation personMem : person → personSet → Bool
immutable function waitingAt : peopleMap → floor → direction → personSet
immutable relation elevatorMem : elevator → elevatorSet → Bool
immutable relation chosenElevator : elevatorSet → elevator → Bool

individual people : peopleMap
individual positions : positionMap
relation doorsOpen : elevator → Bool
relation buttons : elevator → floor → Bool
relation activeCall : floor → direction → Bool

#gen_state

theory ghost function travelDirection (f t : floor) : direction :=
  if floorNumber t > floorNumber f then Up else Down

theory ghost function distance (f t : floor) : Nat :=
  if floorNumber f > floorNumber t then floorNumber f - floorNumber t
  else floorNumber t - floorNumber f

ghost function carFloor (e : elevator) : floor :=
  positionFloor (positionAt positions e)

ghost function carDirection (e : elevator) : direction :=
  positionDirection (positionAt positions e)

ghost relation canService (e : elevator) (f : floor) (d : direction) :=
  d ≠ Stationary ∧ carFloor e = f ∧ carDirection e = d

ghost relation leaving (e : elevator) (p : person) :=
  personLocation (peopleAt people p) = carLocation e ∧
    personDestination (peopleAt people p) = carFloor e

ghost relation openEnabled (e : elevator) :=
  ¬ doorsOpen e ∧ ((∃ f d, activeCall f d ∧ canService e f d) ∨ buttons e (carFloor e))

ghost relation enterEnabled (e : elevator) :=
  doorsOpen e ∧ carDirection e ≠ Stationary ∧
    ∃ p, personMem p (waitingAt people (carFloor e) (carDirection e))

ghost relation exitEnabled (e : elevator) :=
  doorsOpen e ∧ ∃ p, leaving e p

ghost relation nextFloor (e : elevator) (f : floor) :=
  if carDirection e = Up then floorNumber f = floorNumber (carFloor e) + 1
  else floorNumber f + 1 = floorNumber (carFloor e)

ghost relation dispatchCandidate (e : elevator) (f : floor) (d : direction) :=
  carDirection e = Stationary ∨
    (carDirection e = d ∧ (carFloor e = f ∨ travelDirection (carFloor e) f = d))

after_init {
  people := *
  assume ∀ p, (∃ f, personLocation (peopleAt people p) = floorLocation f) ∧
    ¬ personWaiting (peopleAt people p)
  positions := *
  assume ∀ e, carDirection e = Stationary
  doorsOpen E := false
  buttons E F := false
  activeCall F D := false
}

action PickNewDestination (p : person) {
  let old := peopleAt people p
  require ¬ personWaiting old
  let f : floor :| personLocation old = floorLocation f
  let dest : floor :| dest ≠ f
  people := peopleUpdate people p (makePerson (personLocation old) dest (personWaiting old))
}

action CallElevator (p : person) {
  let old := peopleAt people p
  require ¬ personWaiting old
  require personLocation old ≠ floorLocation (personDestination old)
  -- An occupant is waiting until ExitElevator moves them to a floor.
  let f : floor :| personLocation old = floorLocation f
  let d := travelDirection f (personDestination old)
  if ¬ ∃ e, canService e f d ∧ doorsOpen e then
    activeCall f d := true
  people := peopleUpdate people p (makePerson (personLocation old) (personDestination old) true)
}

action OpenElevatorDoors (e : elevator) {
  require openEnabled e
  doorsOpen e := true
  buttons e (carFloor e) := false
  activeCall (carFloor e) (carDirection e) := false
}

action EnterElevator (e : elevator) {
  require enterEnabled e
  let on := waitingAt people (carFloor e) (carDirection e)
  buttons e F := if ∃ p, personMem p on ∧ personDestination (peopleAt people p) = F
                 then true else buttons e F
  people := peopleEnter people on e
}

action ExitElevator (e : elevator) {
  require exitEnabled e
  let off : personSet :| ∀ p, personMem p off ↔ leaving e p
  people := peopleExit people off (carFloor e)
}

action CloseElevatorDoors (e : elevator) {
  require ¬ enterEnabled e ∧ ¬ exitEnabled e ∧ doorsOpen e
  doorsOpen e := false
}

action MoveElevator (e : elevator) {
  require carDirection e ≠ Stationary ∧ ¬ doorsOpen e
  require ¬ buttons e (carFloor e)
  require ∀ f d, activeCall f d → canService e f d →
    ∃ other, e ≠ other ∧ canService other f d
  let next : floor :| nextFloor e next
  positions := positionUpdate positions e (makePosition next (carDirection e))
}

action StopElevator (e : elevator) {
  require ¬ openEnabled e ∧ ¬ doorsOpen e
  require ¬ ∃ f, nextFloor e f
  positions := positionUpdate positions e (makePosition (carFloor e) Stationary)
}

action DispatchElevator {
  let f : floor :| True
  let d : direction :| d ≠ Stationary
  require activeCall f d
  require ∃ e, dispatchCandidate e f d
  let s : elevatorSet :| ∀ e, elevatorMem e s ↔ dispatchCandidate e f d ∧
    ∀ other, dispatchCandidate other f d → distance (carFloor e) f ≤ distance (carFloor other) f
  if ∃ e, chosenElevator s e ∧ carDirection e = Stationary then
    let e : elevator :| chosenElevator s e ∧ carDirection e = Stationary
    positions := positionUpdate positions e (makePosition f d)
}

safety [SafetyInvariant]
  (∀ e f, buttons e f → ∃ p, personLocation (peopleAt people p) = carLocation e ∧
    personDestination (peopleAt people p) = f) ∧
  (∀ p e, personLocation (peopleAt people p) = carLocation e →
    carFloor e ≠ personDestination (peopleAt people p) →
    carDirection e = travelDirection (carFloor e) (personDestination (peopleAt people p))) ∧
  (∀ f d, activeCall f d → ∃ p, personMem p (waitingAt people f d))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module
end MultiCarElevator
