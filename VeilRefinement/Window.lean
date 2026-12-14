import Veil

/-! # Windowed execution of a model with types it cannot enumerate

A concrete model with a field over a type with no finite enumeration (`Int`,
`Nat`, a list) that some write covers for every argument
(`FiniteFields.closureFields`), and no finite counterpart, runs
**windowed**; so does a model that picks or quantifies over such a type
(`FiniteFields.windowedExtraction`), and an instance that gives a sort such a
type (`FiniteFields.unboundedType`): the explicit-state checks (bfs, walks) run on an instance of the
model itself, inside a window (`Bounds`), with no port map.

* **Values.** Windowed enumerations (`Veil.Enumeration`) of `Int` as
  `intLo..intHi`, of `Nat` as `0..natHi` and of `List α` as the lists of at
  most `listLength` elements of `α`'s, which only an explicit check's generated
  source declares (see below). the executable frontend activates them, derives one
  for each structure an instance's sort is built from (through its
  components), and extracts the model with them: every pick over such a type
  takes every window value that satisfies it, and every quantifier over one
  that a guard, an `if x :| p` condition, a safety clause or an assumption
  evaluates is evaluated over the window.
* **Writes.** A step that changes a field just outside the window (`Outside`)
  or makes a value outside it (`InWindow`) is disabled, as a state constraint
  would, and counted against its action (`disabledSteps`).
* **States.** A field the checker cannot tell apart is hashed by its values on
  the window's points (`hash1` …), so a breadth-first search within the window
  is exhaustive, and held as a table of those values (`flat1` …), not as a
  closure over every write before it.
* **Havocs.** A havoc of a function takes every function over the window,
  total (`functions`); a check whose havocs would take more than
  `Bounds.havocCap` candidates refuses to run (`Model.windowHavocs`).
* **Reads.** Every windowed enumeration reads the window where it is used
  (`Read`): none is a compiled constant that kept the window current when it
  was first evaluated.
* **Assumptions.** The model's assumptions are evaluated on the instance once,
  over the window (`Bounds.forAssumptions`), before the check runs; an
  instance that violates one is refused, naming it.
* **Exactness.** Each relativized clause is reported exact or approximate
  (`Windowed.clauseJson`).

The window comes from the instance's theory (`Bounds.derive`: its numeric
constants with a margin) and an executable setup's `Config` over it.

These enumerations are for the explicit-state checks only, and exist only
while one runs: their completeness is an axiom, which is false, and which the
checker declares, with them, in the generated source of each explicit check
(the namespace `InVeilWindowed`, `simulation.WINDOW_PRELUDE`). This library
declares neither, so no environment that imports it, and no proof check, holds
them; the proof audit admits `propext`, `Classical.choice` and `Quot.sound`
only, and agent-written text may not name them. What a windowed check finds is
evidence, never proof.

A pick may also take its own window, `ints`/`nats`, as a candidate list
(`MultiExtractor.PartialCandidates`) in the executable setup: a breadth-first
search takes every value of it, a walk `draws` of them at each state, drawn
from the walk's seed and the step's position (`withSalt`), reproducibly; a
walk's result names them (`sampled_windows`).

    instance : MultiExtractor.PartialCandidates (fun (stamp : Int) => stamp ≥ 1) :=
      Veil.ModelChecker.Refinement.Window.ints `Post.stamp 1 20 (draws := 2) -/

namespace Veil.ModelChecker.Refinement.Window
open Lean

/-- The seed of the draws at the state a walk is at; `none`: no walk is
drawing, and a window gives all its values. Set only by a walk, around the
transitions out of one state (`withSalt`). One walk at a time per process: a
parallel run's walk workers are processes of their own. -/
initialize currentSalt : IO.Ref (Option UInt64) ← IO.mkRef none

/-- A window a walk drew from: what its result reports (`usedJson`). -/
structure Usage where
  ty : String
  lo : Int
  hi : Int
  draws : Nat
  /-- Visited states at which it drew (transitions computed while a walk drew). -/
  states : Nat := 0
  deriving Inhabited

/-- The windows drawn from since the last `resetUsage`, by name. -/
initialize usage : IO.Ref (Std.HashMap Name Usage) ← IO.mkRef {}

/-- SplitMix64's finaliser, a bijection on 64 bits. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- The salt of the transitions out of the state at position `step` (0: the
initial state) of the walk with generator seed `walk`. -/
def stepSalt (walk step : Nat) : UInt64 :=
  mix (mix (UInt64.ofNat walk) + UInt64.ofNat (step + 1) * 0x9e3779b97f4a7c15)

/-- `k` of `values`, chosen by `seed`, in their order there; all of them when
there are no more than `k`. -/
def choose (seed : UInt64) (k : Nat) (values : List Int) : List Int := Id.run do
  if values.length ≤ k then return values
  let arr := values.toArray
  let mut taken : Array Bool := Array.replicate arr.size false
  let mut gen := mkStdGen seed.toNat
  let mut left := k
  while left > 0 do
    let (i, gen') := randNat gen 0 (arr.size - 1)
    gen := gen'
    if !taken[i]! then
      taken := taken.set! i true
      left := left - 1
  return (arr.zip taken).toList.filterMap fun (v, t) => if t then some v else none

@[never_extract] private unsafe def drawImpl (name : Name) (ty : String) (lo hi : Int) (draws : Nat)
    (values : List Int) : List Int :=
  unsafeBaseIO do
    match ← currentSalt.get with
    | none => return values
    | some salt =>
      usage.modify fun m =>
        let seen := (m.getD name { ty := ty, lo := lo, hi := hi, draws := draws }).states
        m.insert name { ty := ty, lo := lo, hi := hi, draws := draws, states := seen + 1 }
      return choose (mix (salt ^^^ hash name ^^^ mix (hash values))) draws values

/-- The values of a window to take at the current state: all of `values` (the
window's values that satisfy the pick's predicate) outside a walk; inside one,
`draws` of them, chosen by the walk's salt, the window's name and the values
themselves (so that two picks of one window at one state draw independently),
never by the order transitions are computed in. Opaque to proofs: a
candidate list filters what it returns by the predicate again. -/
@[never_extract, implemented_by drawImpl]
opaque draw (name : Name) (ty : String) (lo hi : Int) (draws : Nat) (values : List Int) : List Int

/-- `lo..hi` (empty when `hi < lo`). -/
def range (lo hi : Int) : List Int :=
  List.map (fun (i : Nat) => lo + (i : Int)) (List.range (hi + 1 - lo).toNat)

/-- A window of `Int` values for a pick whose predicate is `p`: the values of
`lo..hi` that satisfy it; a walk draws `draws` of them at each state. `name`
is what the walk's result calls it (`sampled_windows`). -/
@[instance_reducible] def ints (name : Name) (lo hi : Int) (draws : Nat := 1) {p : Int → Prop} [DecidablePred p] :
    MultiExtractor.PartialCandidates p where
  find _ := (draw name "Int" lo hi draws ((range lo hi).filter fun i => decide (p i))).filter fun i => decide (p i)
  find_then x h := by simp only [List.mem_filter, decide_eq_true_eq] at h; exact h.2

/-- A window of `Nat` values, as `ints` (negative bounds are 0). -/
@[instance_reducible] def nats (name : Name) (lo hi : Nat) (draws : Nat := 1) {p : Nat → Prop} [DecidablePred p] :
    MultiExtractor.PartialCandidates p where
  find _ := ((draw name "Nat" lo hi draws ((range lo hi).filter fun i => decide (p i.toNat))).map Int.toNat).filter fun i => decide (p i)
  find_then x h := by simp only [List.mem_filter, decide_eq_true_eq] at h; exact h.2

/-! ## Windowed enumeration (see the module text) -/

/-- The window of a windowed check. -/
structure Bounds where
  intLo : Int := -1
  intHi : Int := 4
  natHi : Nat := 4
  listLength : Nat := 2
  /-- The most candidates the havocs of one action may take together, and the
  most functions one enumeration of a function type over the window may build
  (`functions`, `Model.windowHavocs`). -/
  havocCap : Nat := 100000
  deriving Inhabited, Repr

/-- Bounds an executable setup (`concrete.exec_setup`) sets for every
instance of its model, over the ones derived from the instance's theory
(`Bounds.derive`): `instance : Window.Config := { intHi := some 8 }`. -/
class Config where
  intLo : Option Int := none
  intHi : Option Int := none
  natHi : Option Nat := none
  listLength : Option Nat := none
  havocCap : Option Nat := none

/-- No setup's bounds: the derived ones. -/
instance (priority := low) : Config := {}

/-- The window from an instance's theory: its `Int` and `Nat` constants
(`consts`) with a margin of one on each side, so that it holds `0`, each
constant and one value past each; `-1..4` at least. Then `cfg` over it. -/
def Bounds.derive (consts : List Int) (cfg : Config) : Bounds :=
  let lo := consts.foldl min 0 - 1
  let hi := max 4 (consts.foldl max 0 + 1)
  { intLo := cfg.intLo.getD (min lo (-1)), intHi := cfg.intHi.getD hi,
    natHi := cfg.natHi.getD hi.toNat, listLength := cfg.listLength.getD 2,
    havocCap := cfg.havocCap.getD 100000 }

def Bounds.toJson (b : Bounds) (derived : Bool) : Json :=
  Json.mkObj [("int", Json.mkObj [("lo", Lean.toJson b.intLo), ("hi", Lean.toJson b.intHi)]),
    ("nat", Json.mkObj [("lo", Lean.toJson (0 : Nat)), ("hi", Lean.toJson b.natHi)]),
    ("list_length", Lean.toJson b.listLength), ("havoc_cap", Lean.toJson b.havocCap),
    ("source", if derived then "the instance's numeric theory constants with a margin of one, and the \
      executable setup's Window.Config over them" else "default")]

/-- A theory constant's value as an `Int`, if it is a number (`Bounds.derive`). -/
class IntConst (α : Type) where
  toInt? : α → Option Int

instance (priority := low) : IntConst α := ⟨fun _ => none⟩
instance : IntConst Int := ⟨some⟩
instance : IntConst Nat := ⟨fun n => some (n : Int)⟩

/-- The window the running check uses. -/
initialize currentBounds : IO.Ref Bounds ← IO.mkRef {}

def useBounds (b : Bounds) : IO Unit := currentBounds.set b

@[never_extract] private unsafe def boundsImpl (_ : Unit) : Bounds := unsafeBaseIO currentBounds.get

/-- The running check's window, read where it is used (never cached). -/
@[never_extract, implemented_by boundsImpl]
opaque bounds (u : Unit) : Bounds

/-- The lists of at most `n` elements of `xs`. -/
def listsUpTo (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun x => (listsUpTo xs n).map (x :: ·)

/-- What the windowed enumerations (`simulation.WINDOW_PRELUDE`) take as an
argument, so that each is a function the compiler never extracts: an instance
without one would be a compiled constant, evaluated once, with the window
current at that time (the default one, in a native run, which sets its window
after the program initialised), not the one its check uses. -/
class Read where
  token : Unit := ()

instance : Read := {}

@[inline] def intPoints (u : Unit) : List Int := let b := bounds u; range b.intLo b.intHi
@[inline] def natPoints (u : Unit) : List Nat := (List.range ((bounds u).natHi + 1))

/-- The namespace of the windowed enumerations, which only an explicit
check's generated source declares (`simulation.WINDOW_PRELUDE`): never this
library, so no environment that imports it holds their axiom. -/
def preludeNamespace : Name := `InVeilWindowed

/-- The axiom the windowed enumerations rest on, as the prelude declares it. -/
def preludeAxiom : Name := `InVeilWindowed.explicitCheckWindow

/-- The window a windowed check evaluates the model's assumptions over: its
own, with lists no longer than two (a quantifier over two lists of a longer
bound is too slow to evaluate). -/
def Bounds.forAssumptions (b : Bounds) : Bounds := { b with listLength := min b.listLength 2 }

/-! ## What a windowed check reports -/

/-- Steps a windowed check disabled, per action: they wrote outside the
window or made a value outside it (`Model.stepAllowed`). -/
initialize disabledSteps : IO.Ref (Std.HashMap Name Nat) ← IO.mkRef {}

@[never_extract] private unsafe def noteDisabledImpl (act : Name) : Bool :=
  unsafeBaseIO do disabledSteps.modify fun m => m.insert act (m.getD act 0 + 1); return false

/-- Count a disabled step of `act`; false. -/
@[never_extract, implemented_by noteDisabledImpl]
opaque noteDisabled (act : Name) : Bool

def disabledJson (names : List Name) : IO Json := do
  let m ← disabledSteps.get
  return Json.mkObj (names.map fun n => (n.toString, Lean.toJson (m.getD n 0)))

/-- Whether `x` is a value inside the window: an `Int` or `Nat` in its range,
a list no longer than its bound; anything else is. -/
class InWindow (α : Type) where
  inWindow : α → Bool

instance (priority := low) : InWindow α := ⟨fun _ => true⟩
instance : InWindow Int := ⟨fun x => let b := bounds (); b.intLo ≤ x && x ≤ b.intHi⟩
instance : InWindow Nat := ⟨fun x => x ≤ (bounds ()).natHi⟩
instance [InWindow α] : InWindow (List α) :=
  ⟨fun xs => xs.length ≤ (bounds ()).listLength && xs.all InWindow.inWindow⟩

/-- The points a windowed check probes just outside the window, to see
whether a step wrote there: `intLo - 1` and `intHi + 1`, `natHi + 1`. -/
class Outside (α : Type) where
  /-- Read where it is used: a function of `()`, so that no compiled constant
  holds the points of the window that was current when it was first read. -/
  outside : Unit → List α

instance (priority := low) : Outside α := ⟨fun _ => []⟩
instance : Outside Int := ⟨fun u => let b := bounds u; [b.intLo - 1, b.intHi + 1]⟩
instance : Outside Nat := ⟨fun u => [(bounds u).natHi + 1]⟩

/-- Field values on the window's points, and on its outer neighbours: what a
windowed check hashes a field over the window by (`hash1` …), and compares
before and after a step at the neighbours (`same1` …). Arguments of a finite
sort range over the sort. -/
def hash0 [Hashable β] (f : β) : UInt64 := hash f
def hash1 [Veil.Enumeration α₁] [Hashable β] (f : α₁ → β) : UInt64 :=
  hash ((Veil.Enumeration.allValues (α := α₁)).map f)
def hash2 [Veil.Enumeration α₁] [Veil.Enumeration α₂] [Hashable β] (f : α₁ → α₂ → β) : UInt64 :=
  hash ((Veil.Enumeration.allValues (α := α₁)).map fun a => (Veil.Enumeration.allValues (α := α₂)).map (f a))
def hash3 [Veil.Enumeration α₁] [Veil.Enumeration α₂] [Veil.Enumeration α₃] [Hashable β]
    (f : α₁ → α₂ → α₃ → β) : UInt64 :=
  hash ((Veil.Enumeration.allValues (α := α₁)).map fun a => (Veil.Enumeration.allValues (α := α₂)).map fun b =>
    (Veil.Enumeration.allValues (α := α₃)).map (f a b))

/-- The points of one argument position: its window values, and its outer
neighbours flagged `true`. -/
@[never_extract, nospecialize] def probe (α : Type) [Veil.Enumeration α] [Outside α] : List (α × Bool) :=
  (Veil.Enumeration.allValues (α := α)).map (·, false) ++ (Outside.outside (α := α) ()).map (·, true)

/-- Whether `f` and `g` agree wherever some argument is outside the window
(an outer neighbour), and every value of `g` in the window is inside it. -/
def same0 [BEq β] [InWindow β] (_f g : β) : Bool := InWindow.inWindow g
def same1 [Veil.Enumeration α₁] [Outside α₁] [BEq β] [InWindow β] (f g : α₁ → β) : Bool :=
  (probe α₁).all fun (a, o) => if o then f a == g a else InWindow.inWindow (g a)
def same2 [Veil.Enumeration α₁] [Outside α₁] [Veil.Enumeration α₂] [Outside α₂] [BEq β] [InWindow β]
    (f g : α₁ → α₂ → β) : Bool :=
  (probe α₁).all fun (a, oa) => (probe α₂).all fun (b, ob) =>
    if oa || ob then f a b == g a b else InWindow.inWindow (g a b)
def same3 [Veil.Enumeration α₁] [Outside α₁] [Veil.Enumeration α₂] [Outside α₂] [Veil.Enumeration α₃]
    [Outside α₃] [BEq β] [InWindow β] (f g : α₁ → α₂ → α₃ → β) : Bool :=
  (probe α₁).all fun (a, oa) => (probe α₂).all fun (b, ob) => (probe α₃).all fun (c, oc) =>
    if oa || ob || oc then f a b c == g a b c else InWindow.inWindow (g a b c)

/-! ## Functions over the window

A havoc of a function (`f X := *`, a pick of type `α → β`) takes, in a windowed
check, every function from the window's values of `α` to those of `β`: the
check's source declares an enumeration of each function type that builds them
(`functions`), in place of Veil's own, whose functions are defined on the
window's points only. Their count is computed first (`Card`), without building
anything: an enumeration of more than `Bounds.havocCap` functions builds none
and is noted (`noteOversized`), and a check whose havocs would take more
candidates together refuses to run before it builds any
(`Model.windowHavocs`). -/

/-- Counts saturate here. -/
def cardLimit : Nat := 2 ^ 64

def satMul (a b : Nat) : Nat := min cardLimit (a * b)

/-- `b ^ e`, saturating at `cardLimit`. -/
def satPow (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => satMul b (satPow b e)

/-- How many values a windowed check takes for a type, computed without
enumerating a function type: its enumeration's length, and `|β| ^ |α|` for
`α → β`. Read where it is used (a function of `()`), as the window. -/
class Card (α : Type) where
  card : Unit → Nat

instance (priority := low) [inst : Veil.Enumeration α] : Card α := ⟨fun _ => inst.allValues.length⟩
instance [Card α] [Card β] : Card (α → β) := ⟨fun u => satPow (Card.card β u) (Card.card α u)⟩

/-- Function enumerations that were too large to build, with their sizes,
since the last `resetUsage`. -/
initialize oversized : IO.Ref (Array Nat) ← IO.mkRef #[]

@[never_extract] private unsafe def noteOversizedImpl (count : Nat) : Bool :=
  unsafeBaseIO do oversized.modify (·.push count); return false

/-- Note an enumeration of `count` functions that was not built; false. -/
@[never_extract, implemented_by noteOversizedImpl]
opaque noteOversized (count : Nat) : Bool

/-- The function that takes `vs` at the points `pts`, in order, and its
codomain's default everywhere else. -/
def tabulated [BEq α] [Inhabited β] (pts : List α) (vs : List β) (a : α) : β :=
  match (pts.zip vs).find? (·.1 == a) with
  | some (_, v) => v
  | none => default

/-- The lists of `n` values of `vals`. -/
def assignments (vals : List β) : Nat → List (List β)
  | 0 => [[]]
  | n + 1 => vals.flatMap fun v => (assignments vals n).map (v :: ·)

/-- Every function from the window's values of `α` to those of `β`, each
total: outside the window it takes `β`'s default, the value a wildcard write
such as `f X := 0` or `r X := false` leaves there, so that a step that picks
a function writes nothing outside the window that such a write did not, and
the window's outer neighbours (`same1` …) see no change. None, noted, when
there would be more than `Bounds.havocCap`. -/
@[never_extract, nospecialize] def functions [Veil.Enumeration α] [BEq α] [Veil.Enumeration β] [Inhabited β] [Card α] [Card β]
    (u : Unit) : List (α → β) :=
  let count := satPow (Card.card β u) (Card.card α u)
  if count > (bounds u).havocCap then
    if noteOversized count then [fun _ => default] else []
  else
    let pts := Veil.Enumeration.allValues (α := α)
    (assignments (Veil.Enumeration.allValues (α := β)) pts.length).map fun vs => tabulated pts vs

def oversizedJson : IO Json := do
  return toJson (← oversized.get)

/-! ## Flattened fields

A field over a windowed type, once written for every argument, is a closure
(`.canonical`), and each later write wraps the closure before it: evaluating
it at a point walks every write since. A windowed model's states hold such a
field flattened instead (the instance's `flatten`, at each state the
search expands, before its steps, `windowRestrict`): its values on the
window's points and their outer neighbours (`probe`), in a table, and, at
every other point, the value the field had in the initial state the state
descends from (its *base*, `baseOf`): a step that wrote outside the window is
disabled, so there the field still holds its initial value. A read there is
exact, and goes through the initial state's field, never through the writes
since. -/

/-- The window's points of `α` and their outer neighbours, in this order. -/
@[never_extract, nospecialize] def grid (α : Type) [Veil.Enumeration α] [Outside α] : Array α :=
  (Veil.Enumeration.allValues (α := α) ++ Outside.outside (α := α) ()).toArray

/-- The position of `x` in a table's points (`grid`), if it is one of them:
computed for `Int` and `Nat`, searched for otherwise. -/
class GridIndex (α : Type) where
  index : Array α → α → Option Nat

instance (priority := low) [BEq α] : GridIndex α := ⟨fun pts a => pts.findIdx? (· == a)⟩

/-- `lo..hi`, then `lo - 1` and `hi + 1`. -/
instance : GridIndex Int := ⟨fun pts x =>
  if pts.size < 2 then none else
    let n := pts.size - 2
    let lo := pts[0]!
    if x == lo - 1 then some n else if x == lo + n then some (n + 1)
    else if lo ≤ x && x < lo + n then some (x - lo).toNat else none⟩

/-- `0..natHi`, then `natHi + 1`. -/
instance : GridIndex Nat := ⟨fun pts x => if x < pts.size then some x else none⟩

/-- A field's values on the window's points and their outer neighbours, per
argument position (`flat1` …): data, so that the table is computed once,
when it is built. A table that were a function would be computed again at
each read: the compiler expands a definition whose value is a function to
take its arguments. -/
structure Table1 (α₁ β : Type) where
  p₁ : Array α₁
  vs : Array β

structure Table2 (α₁ α₂ β : Type) where
  p₁ : Array α₁
  p₂ : Array α₂
  vs : Array β

structure Table3 (α₁ α₂ α₃ β : Type) where
  p₁ : Array α₁
  p₂ : Array α₂
  p₃ : Array α₃
  vs : Array β

/-- The table's value at a point of it, `base`'s elsewhere. -/
def Table1.getOr [GridIndex α₁] [Inhabited β] (t : Table1 α₁ β) (base : α₁ → β) (a : α₁) : β :=
  match GridIndex.index t.p₁ a with
  | some i => t.vs[i]!
  | none => base a

def Table2.getOr [GridIndex α₁] [GridIndex α₂] [Inhabited β] (t : Table2 α₁ α₂ β) (base : α₁ → α₂ → β)
    (a : α₁) (b : α₂) : β :=
  match GridIndex.index t.p₁ a, GridIndex.index t.p₂ b with
  | some i, some j => t.vs[i * t.p₂.size + j]!
  | _, _ => base a b

def Table3.getOr [GridIndex α₁] [GridIndex α₂] [GridIndex α₃] [Inhabited β]
    (t : Table3 α₁ α₂ α₃ β) (base : α₁ → α₂ → α₃ → β) (a : α₁) (b : α₂) (c : α₃) : β :=
  match GridIndex.index t.p₁ a, GridIndex.index t.p₂ b, GridIndex.index t.p₃ c with
  | some i, some j, some k => t.vs[(i * t.p₂.size + j) * t.p₃.size + k]!
  | _, _, _ => base a b c

/-- The base of each state the running check reached (see the section's
text), by the state's hash: the initial state it descends from. A state the
search identifies with another by its hash shares that one's base, as it
shares its expansion. A state with none recorded (an initial state, or one
reached elsewhere) is its own base: exact, as its fields read through its
own writes. Cleared by `resetUsage`. -/
initialize bases : IO.Ref (Std.HashMap UInt64 NonScalar) ← IO.mkRef {}

@[never_extract] private unsafe def baseOfImpl {σ : Type} [Inhabited σ] (key : UInt64) (st : σ) : σ :=
  unsafeBaseIO do
    match (← bases.get)[key]? with
    | some b => return unsafeCast b
    | none => return st

/-- The recorded base of the state `st` with hash `key`, or `st` itself. -/
@[never_extract, implemented_by baseOfImpl]
opaque baseOf {σ : Type} [Inhabited σ] (key : UInt64) (st : σ) : σ

@[never_extract] private unsafe def noteBaseImpl {σ : Type} (key : UInt64) (base : σ) : Bool :=
  unsafeBaseIO do
    bases.modify fun m => if m.contains key then m else m.insert key (unsafeCast base)
    return true

/-- Record `base` as the base of the state with hash `key`, unless it has one; true. -/
@[never_extract, implemented_by noteBaseImpl]
opaque noteBase {σ : Type} (key : UInt64) (base : σ) : Bool

/-- The table of `f` (see the section's text); its reads are `Table1.getOr` …. -/
def flat1 [Veil.Enumeration α₁] [Outside α₁] (f : α₁ → β) : Table1 α₁ β :=
  let p₁ := grid α₁
  { p₁, vs := p₁.map f }

def flat2 [Veil.Enumeration α₁] [Outside α₁] [Veil.Enumeration α₂] [Outside α₂] (f : α₁ → α₂ → β) :
    Table2 α₁ α₂ β :=
  let p₁ := grid α₁
  let p₂ := grid α₂
  { p₁, p₂, vs := p₁.flatMap fun a => p₂.map (f a) }

def flat3 [Veil.Enumeration α₁] [Outside α₁] [Veil.Enumeration α₂] [Outside α₂] [Veil.Enumeration α₃]
    [Outside α₃] (f : α₁ → α₂ → α₃ → β) : Table3 α₁ α₂ α₃ β :=
  let p₁ := grid α₁
  let p₂ := grid α₂
  let p₃ := grid α₃
  { p₁, p₂, p₃, vs := p₁.flatMap fun a => p₂.flatMap fun b => p₃.map (f a b) }

/-- Run `act` with the draws seeded by `salt`, then stop drawing. -/
@[inline] def withSalt (salt : UInt64) (act : IO α) : IO α := do
  currentSalt.set (some salt)
  try act finally currentSalt.set none

/-- `f ()` computed with the draws seeded by `salt` (`withSalt`): the
transitions out of one state of a walk. Lazily (`IO.lazyPure`), so that it is
computed between setting the salt and clearing it, never before. -/
@[noinline] def salted (salt : UInt64) (f : Unit → β) : IO β :=
  withSalt salt (IO.lazyPure f)

/-- Discard cached bases before starting a new walk with its own initial state. -/
def resetBases : IO Unit := bases.set {}

def resetUsage : IO Unit := do usage.set {}; disabledSteps.set {}; oversized.set #[]; resetBases

/-- The windows drawn from since `resetUsage`, sorted by name. -/
def usedJson : IO Json := do
  let used := (← usage.get).toArray.qsort fun a b => Name.quickLt a.1 b.1
  return Json.arr <| used.map fun (name, u) => Json.mkObj [("window", toJson name.toString),
    ("type", toJson u.ty), ("lo", toJson u.lo), ("hi", toJson u.hi), ("draws_per_state", toJson u.draws),
    ("states_drawn_at", toJson u.states)]

end Veil.ModelChecker.Refinement.Window
