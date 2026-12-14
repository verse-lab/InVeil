import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilChain
import ShrinkVCPremises

/-! Source Elevator_proof.tla.
Typed person/elevator sorts, Int floors, enum directions, and first-order
abstract function/set values preserve fixed reads and CHOOSE correlation. -/

veil module MultiCarElevator

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

open TLA (FinSet)

type person
type elevator
enum direction = {Up, Down, Stationary}
type peopleMap
type positionMap
type personSet
type serviceMap
type waitingMap
type elevatorSet
instantiate personSets : TLA.FinSet person personSet
instantiate elevatorSets : TLA.FinSet elevator elevatorSet
type location
type personRec
type position

immutable function floorLocation : Int → location
immutable function carLocation : elevator → location
immutable function makePerson : location → Int → Bool → personRec
immutable function personLocation : personRec → location
immutable function personDestination : personRec → Int
immutable function personWaiting : personRec → Bool
immutable function makePosition : Int → direction → position
immutable function positionFloor : position → Int
immutable function positionDirection : position → direction

immutable individual FloorCount : Int
immutable function getDirection : location → Int → direction
immutable function getDistance : Int → Int → Int
immutable function peopleAt : peopleMap → person → personRec
immutable function peopleUpdate : peopleMap → person → personRec → peopleMap
immutable function peopleEnter : peopleMap → personSet → elevator → peopleMap
immutable function peopleExit : peopleMap → personSet → Int → peopleMap
immutable function positionAt : positionMap → elevator → position
immutable function positionUpdate : positionMap → elevator → position → positionMap
immutable function gettingOffSet : peopleMap → positionMap → elevator → personSet
-- Canonical values of the source CanServiceCall and waitingRead (waitingFor people) functions.
-- Their identity is extensional on the precise source function domain.
immutable relation serviceAt : serviceMap → elevator → Int → direction → Bool
immutable function serviceFor : positionMap → serviceMap
immutable function unknownCanService : serviceMap → elevator → location → direction → Bool
immutable function waitingAt : waitingMap → Int → direction → personSet
immutable function waitingFor : peopleMap → waitingMap
immutable function waitingOutside : waitingMap → Int → direction → personSet
immutable function waitingRead : waitingMap → Int → direction → personSet
immutable function minimumSet : positionMap → Int → direction → elevatorSet
-- None represents a source result outside Elevator; an empty predicate may
-- also choose some actual elevator. Both cases stay fixed for the same set.
immutable relation chosenElevator : elevatorSet → elevator → Bool

individual people : peopleMap
individual positions : positionMap
relation doorsOpen : elevator → Bool
relation buttons : elevator → Int → Bool
relation activeCall : Int → direction → Bool

#gen_state
prove_on_instantiation { personSet := Finset person, elevatorSet := Finset elevator }

theory ghost relation Floor (f : Int) := 1 ≤ f ∧ f ≤ FloorCount
theory ghost relation Direction (d : direction) := d = Up ∨ d = Down

assumption [location_cases] ∀ l, (∃ f : Int, l = floorLocation f) ∨ ∃ e, l = carLocation e
assumption [floor_location_injective] ∀ a b, floorLocation a = floorLocation b → a = b
assumption [car_location_injective] ∀ a b, carLocation a = carLocation b → a = b
assumption [location_disjoint] ∀ f e, floorLocation f ≠ carLocation e
assumption [person_fields] ∀ l d w,
  personLocation (makePerson l d w) = l ∧ personDestination (makePerson l d w) = d ∧
    personWaiting (makePerson l d w) = w
assumption [person_eta] ∀ p,
  makePerson (personLocation p) (personDestination p) (personWaiting p) = p
assumption [position_fields] ∀ f d,
  positionFloor (makePosition f d) = f ∧ positionDirection (makePosition f d) = d
assumption [position_eta] ∀ p, makePosition (positionFloor p) (positionDirection p) = p

assumption [direction_definition] ∀ f t, Floor f → Floor t →
  getDirection (floorLocation f) t = (if t > f then Up else Down)
assumption [distance_definition] ∀ f t, Floor f → Floor t →
  getDistance f t = (if f > t then f - t else t - f)
assumption [people_extensional] ∀ m n, (∀ p, peopleAt m p = peopleAt n p) → m = n
assumption [people_update] ∀ m p v q,
  peopleAt (peopleUpdate m p v) q = if q = p then v else peopleAt m q
assumption [people_enter] ∀ m s e p,
  peopleAt (peopleEnter m s e) p =
    if FinSet.mem p s then makePerson (carLocation e) (personDestination (peopleAt m p)) (personWaiting (peopleAt m p)) else peopleAt m p
assumption [people_exit] ∀ m s f p,
  peopleAt (peopleExit m s f) p =
    if FinSet.mem p s then makePerson (floorLocation f) (personDestination (peopleAt m p)) false else peopleAt m p
assumption [position_extensional] ∀ m n, (∀ e, positionAt m e = positionAt n e) → m = n
assumption [position_update] ∀ m e v q,
  positionAt (positionUpdate m e v) q = if q = e then v else positionAt m q
assumption [person_set_extensional] ∀ (s t : personSet), (∀ (p : person), FinSet.mem p s ↔ FinSet.mem p t) → s = t
assumption [person_set_empty] ∀ (p : person), ¬ FinSet.mem p (FinSet.empty : personSet)
assumption [getting_off_comprehension] ∀ m pos e p,
  FinSet.mem p (gettingOffSet m pos e) ↔
    (personLocation (peopleAt m p)) = carLocation e ∧ (personDestination (peopleAt m p)) = (positionFloor (positionAt pos e))
assumption [service_extensional] ∀ m n,
  (∀ e f d, Floor f → Direction d → (serviceAt m e f d ↔ serviceAt n e f d)) → m = n
assumption [service_comprehension] ∀ m e f d, Floor f → Direction d →
  (serviceAt (serviceFor m) e f d ↔ f = (positionFloor (positionAt m e)) ∧ d = (positionDirection (positionAt m e)))
assumption [waiting_extensional] ∀ m n,
  (∀ f d, Floor f → Direction d → waitingAt m f d = waitingAt n f d) → m = n
assumption [waiting_comprehension] ∀ m f d p, Floor f → Direction d →
  (FinSet.mem p (waitingAt (waitingFor m) f d) ↔
    (personLocation (peopleAt m p)) = floorLocation f ∧ (personWaiting (peopleAt m p)) ∧
      getDirection (personLocation (peopleAt m p)) (personDestination (peopleAt m p)) = d)
assumption [waiting_read] ∀ m f d,
  waitingRead m f d = if Floor f ∧ Direction d then waitingAt m f d else waitingOutside m f d
assumption [elevator_set_extensional] ∀ (s t : elevatorSet), (∀ (e : elevator), FinSet.mem e s ↔ FinSet.mem e t) → s = t
-- Complete source predicate, including all candidate record values and ties.
assumption [minimum_comprehension] ∀ m f d e,
  FinSet.mem e (minimumSet m f d) ↔
    ((positionDirection (positionAt m e)) = Stationary ∨
      ((positionDirection (positionAt m e)) = d ∧ ((positionFloor (positionAt m e)) = f ∨
        getDirection (floorLocation (positionFloor (positionAt m e))) f = d))) ∧
    ∀ e2, ((positionDirection (positionAt m e2)) = Stationary ∨
      ((positionDirection (positionAt m e2)) = d ∧ ((positionFloor (positionAt m e2)) = f ∨
        getDirection (floorLocation (positionFloor (positionAt m e2))) f = d))) →
      getDistance (positionFloor (positionAt m e)) f ≤ getDistance (positionFloor (positionAt m e2)) f
assumption [choose_spec] ∀ (s : elevatorSet), (∃ e, FinSet.mem e s) →
  ∃ e, chosenElevator s e ∧ FinSet.mem e s
assumption [choose_unique] ∀ s e e2, chosenElevator s e → chosenElevator s e2 → e = e2

ghost relation CanServiceCall (e : elevator) (l : location) (d : direction) :=
  (∃ f : Int, l = floorLocation f ∧ Floor f ∧ Direction d ∧ serviceAt (serviceFor positions) e f d) ∨
  ((¬ ∃ f : Int, l = floorLocation f ∧ Floor f ∧ Direction d) ∧
    unknownCanService (serviceFor positions) e l d)

ghost relation GettingOff (e : elevator) (p : person) :=
  (personLocation (peopleAt people p)) = carLocation e ∧ (personDestination (peopleAt people p)) = (positionFloor (positionAt positions e))

ghost relation OpenEnabled (e : elevator) :=
  ¬ doorsOpen e ∧ ((∃ f d, activeCall f d ∧ CanServiceCall e (floorLocation f) d) ∨
    buttons e (positionFloor (positionAt positions e)))
ghost relation EnterEnabled (e : elevator) :=
  doorsOpen e ∧ (positionDirection (positionAt positions e)) ≠ Stationary ∧
    ∃ p, FinSet.mem p (waitingRead (waitingFor people) (positionFloor (positionAt positions e)) (positionDirection (positionAt positions e)))
ghost relation ExitEnabled (e : elevator) := doorsOpen e ∧ ∃ p, GettingOff e p

after_init {
  people := *
  assume ∀ p, (∃ f, Floor f ∧ (personLocation (peopleAt people p)) = floorLocation f) ∧
    Floor (personDestination (peopleAt people p)) ∧ ¬ (personWaiting (peopleAt people p))
  positions := *
  assume ∀ e, Floor (positionFloor (positionAt positions e)) ∧ (positionDirection (positionAt positions e)) = Stationary
  doorsOpen E := false
  buttons E F := false
  activeCall F D := false
}

action PickNewDestination (p : person) {
  require ¬ (personWaiting (peopleAt people p))
  let f : Int :| Floor f ∧ (personLocation (peopleAt people p)) = floorLocation f
  let dest : Int :| Floor dest ∧ dest ≠ f
  people := peopleUpdate people p (makePerson (personLocation (peopleAt people p)) dest (personWaiting (peopleAt people p)))
}

action CallElevator (p : person) {
  require ¬ (personWaiting (peopleAt people p))
  require (personLocation (peopleAt people p)) ≠ floorLocation (personDestination (peopleAt people p))
  let loc := (personLocation (peopleAt people p))
  let d := getDirection loc (personDestination (peopleAt people p))
  if ¬ ∃ e, CanServiceCall e loc d ∧ doorsOpen e then
    let f : Int :| loc = floorLocation f
    activeCall f d := true
  people := peopleUpdate people p (makePerson loc (personDestination (peopleAt people p)) true)
}

action OpenElevatorDoors (e : elevator) {
  require OpenEnabled e
  doorsOpen e := true
  buttons e (positionFloor (positionAt positions e)) := false
  activeCall (positionFloor (positionAt positions e)) (positionDirection (positionAt positions e)) := false
}

action EnterElevator (e : elevator) {
  require EnterEnabled e
  let on := waitingRead (waitingFor people) (positionFloor (positionAt positions e)) (positionDirection (positionAt positions e))
  buttons e F := if ∃ p, FinSet.mem p on ∧ personDestination (peopleAt people p) = F then true else buttons e F
  people := peopleEnter people on e
}

action ExitElevator (e : elevator) {
  require ExitEnabled e
  let old := people
  -- GettingOff is a precisely comprehended set, not a provided invariant.
  let off : personSet :| ∀ p, FinSet.mem p off ↔
    (personLocation (peopleAt old p)) = carLocation e ∧ (personDestination (peopleAt old p)) = (positionFloor (positionAt positions e))
  people := peopleExit people off (positionFloor (positionAt positions e))
}

action CloseElevatorDoors (e : elevator) {
  require ¬ EnterEnabled e ∧ ¬ ExitEnabled e ∧ doorsOpen e
  doorsOpen e := false
}

action MoveElevator (e : elevator) {
  require (positionDirection (positionAt positions e)) ≠ Stationary ∧ ¬ doorsOpen e
  require ¬ buttons e (positionFloor (positionAt positions e))
  require ∀ f d, activeCall f d → CanServiceCall e (floorLocation f) d →
    ∃ e2, e ≠ e2 ∧ CanServiceCall e2 (floorLocation f) d
  let next : Int := if (positionDirection (positionAt positions e)) = Up then
      (positionFloor (positionAt positions e)) + 1 else (positionFloor (positionAt positions e)) - 1
  require Floor next
  positions := positionUpdate positions e (makePosition next (positionDirection (positionAt positions e)))
}

action StopElevator (e : elevator) {
  require ¬ OpenEnabled e ∧ ¬ doorsOpen e
  let next : Int := if (positionDirection (positionAt positions e)) = Up then
      (positionFloor (positionAt positions e)) + 1 else (positionFloor (positionAt positions e)) - 1
  require ¬ Floor next
  positions := positionUpdate positions e (makePosition (positionFloor (positionAt positions e)) Stationary)
}

action DispatchElevator {
  -- These are the source Next quantifier domains, not inferred facts.
  let f : Int :| Floor f
  let d : direction :| Direction d
  require activeCall f d
  require ∃ e, (positionDirection (positionAt positions e)) = Stationary ∨
    ((positionDirection (positionAt positions e)) = d ∧ ((positionFloor (positionAt positions e)) = f ∨
      getDirection (floorLocation (positionFloor (positionAt positions e))) f = d))
  let s : elevatorSet :| ∀ e, FinSet.mem e s ↔
    ((positionDirection (positionAt positions e)) = Stationary ∨
      ((positionDirection (positionAt positions e)) = d ∧ ((positionFloor (positionAt positions e)) = f ∨
        getDirection (floorLocation (positionFloor (positionAt positions e))) f = d))) ∧
    ∀ e2, ((positionDirection (positionAt positions e2)) = Stationary ∨
      ((positionDirection (positionAt positions e2)) = d ∧ ((positionFloor (positionAt positions e2)) = f ∨
        getDirection (floorLocation (positionFloor (positionAt positions e2))) f = d))) →
      getDistance (positionFloor (positionAt positions e)) f ≤ getDistance (positionFloor (positionAt positions e2)) f
  if ∃ e, chosenElevator s e ∧ (positionDirection (positionAt positions e)) = Stationary then
    let e : elevator :| chosenElevator s e ∧ (positionDirection (positionAt positions e)) = Stationary
    positions := positionUpdate positions e (makePosition f d)
}

safety [SafetyInvariant]
  (∀ e f, buttons e f → ∃ p, (personLocation (peopleAt people p)) = carLocation e ∧
    (personDestination (peopleAt people p)) = f) ∧
  (∀ p e, (personLocation (peopleAt people p)) = carLocation e →
    (positionFloor (positionAt positions e)) ≠ (personDestination (peopleAt people p)) →
      (positionDirection (positionAt positions e)) = getDirection (floorLocation (positionFloor (positionAt positions e))) (personDestination (peopleAt people p))) ∧
  (∀ f d, activeCall f d → ∃ p, FinSet.mem p (waitingRead (waitingFor people) f d))

-- The build's draft invariant
-- Type facts
invariant [person_floor_valid] ∀ P F, personLocation (peopleAt people P) = floorLocation F → Floor F
invariant [person_dest_valid] ∀ P, Floor (personDestination (peopleAt people P))
invariant [position_floor_valid] ∀ E, Floor (positionFloor (positionAt positions E))
invariant [call_floor_valid] ∀ F D, activeCall F D → Floor F
invariant [call_dir_valid] ∀ F D, activeCall F D → Direction D

-- Riders: a person in a car is waiting; a waiter on a floor is not at its destination
invariant [rider_waiting] ∀ P E, personLocation (peopleAt people P) = carLocation E → personWaiting (peopleAt people P)
invariant [waiter_not_at_dest] ∀ P F, personWaiting (peopleAt people P) →
  personLocation (peopleAt people P) = floorLocation F → personDestination (peopleAt people P) ≠ F

-- Stationary cars are closed, empty and have no buttons
invariant [stationary_closed] ∀ E, positionDirection (positionAt positions E) = Stationary → ¬ doorsOpen E
invariant [stationary_empty] ∀ E P, positionDirection (positionAt positions E) = Stationary →
  personLocation (peopleAt people P) ≠ carLocation E
invariant [stationary_no_buttons] ∀ E F, positionDirection (positionAt positions E) = Stationary → ¬ buttons E F

-- A rider's button stays pressed until the doors open at its destination
invariant [rider_button] ∀ P E, personLocation (peopleAt people P) = carLocation E →
  buttons E (personDestination (peopleAt people P)) ∨
    (doorsOpen E ∧ positionFloor (positionAt positions E) = personDestination (peopleAt people P))
invariant [open_no_floor_button] ∀ E, doorsOpen E → ¬ buttons E (positionFloor (positionAt positions E))
invariant [open_no_call] ∀ E, doorsOpen E →
  ¬ activeCall (positionFloor (positionAt positions E)) (positionDirection (positionAt positions E))

-- The three safety conjuncts, stated separately (the calls one over the person records)
invariant [safety_buttons] ∀ E F, buttons E F → ∃ p, personLocation (peopleAt people p) = carLocation E ∧
  personDestination (peopleAt people p) = F
invariant [safety_direction] ∀ P E, personLocation (peopleAt people P) = carLocation E →
  positionFloor (positionAt positions E) ≠ personDestination (peopleAt people P) →
    positionDirection (positionAt positions E) =
      getDirection (floorLocation (positionFloor (positionAt positions E))) (personDestination (peopleAt people P))
invariant [call_has_waiter] ∀ F D, activeCall F D → ∃ p, personLocation (peopleAt people p) = floorLocation F ∧
  personWaiting (peopleAt people p) ∧ getDirection (floorLocation F) (personDestination (peopleAt people p)) = D

-- The safety property follows from its split conjuncts in one state
derive [SafetyInvariant] from [safety_buttons, safety_direction, call_has_waiter, call_floor_valid, call_dir_valid]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/multi-car-elevator-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MultiCarElevator
