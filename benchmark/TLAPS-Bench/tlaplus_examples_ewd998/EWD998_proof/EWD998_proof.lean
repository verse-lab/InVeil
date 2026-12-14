import VeilRefinement.Frontend

/-! Translation of `EWD998_proof/EWD998.tla`
    (re-exported by `EWD998_proofDefs.tla`) and its `TerminationDetection`
    property, asserted as theorem `TerminationDetectionInv` in
    `EWD998_proof.tla`.

    The node carrier is bijective to `0..N-1`. The pending snapshot
    carries the integer payload counts. Its total is specified by the
    empty snapshot and point-update equations. -/
veil module Ewd998EWD998Concrete

type node
type pendingState
enum colorT = {white, black}

-- CONSTANT N; ASSUME N \in Nat \ {0}
immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

immutable individual noPending : pendingState
immutable function pendingAt : pendingState → node → Int
immutable function setPending : pendingState → node → Int → pendingState
immutable function pendingTotal : pendingState → Int

relation active : node → Bool
function color : node → colorT
function counter : node → Int
individual payloads : pendingState
-- token \in [pos : Node, q : Int, color : Color]
individual tokPos : node
individual tokQ : Int
individual tokColor : colorT

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

assumption [pendingExtensional] ∀ p q : pendingState,
  (∀ i : node, pendingAt p i = pendingAt q i) → p = q
assumption [pendingInitiallyZero] ∀ i : node, pendingAt noPending i = (0 : Int)
assumption [pendingEmptyTotal] pendingTotal noPending = (0 : Int)
assumption [pendingSetRead] ∀ (p : pendingState) (i j : node) (v : Int),
  pendingAt (setPending p i v) j = if j = i then v else pendingAt p j
assumption [pendingSetTotal] ∀ (p : pendingState) (i : node) (v : Int),
  pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i

ghost function pending (i : node) : Int := pendingAt payloads i
ghost function B : Int := pendingTotal payloads

-- Init: active \in [Node -> BOOLEAN], color \in [Node -> Color],
--       counter = 0, pending = 0,
--       token \in [pos : Node, q : {0}, color : {"black"}]
after_init {
  active I := *
  color I := *
  counter I := (0 : Int)
  payloads := noPending
  tokPos := *
  tokQ := (0 : Int)
  tokColor := black
}

action InitiateProbe {
  require tokPos = nodeAt 0
  require tokColor = black ∨ color (nodeAt 0) = black ∨ counter (nodeAt 0) + tokQ > (0 : Int)
  tokPos := nodeAt (numNodes - 1)
  tokQ := (0 : Int)
  tokColor := white
  color (nodeAt 0) := white
}

-- `System`'s `\E i \in Node \ {0} : PassToken(i)`
action PassToken {
  require ∃ i : node, i ≠ nodeAt 0 ∧ ¬ active i ∧ tokPos = i
  let i :| i ≠ nodeAt 0 ∧ ¬ active i ∧ tokPos = i
  tokPos := nodeAt (indexOf i - 1)
  tokQ := tokQ + counter i
  tokColor := if color i = black then black else tokColor
  color i := white
}

-- `\E i \in Node : SendMsg(i)`, with SendMsg's `\E j \in Node \ {i}`.
action SendMsg {
  require ∃ i j : node, active i ∧ j ≠ i
  let i :| active i ∧ ∃ j : node, j ≠ i
  let j :| j ≠ i
  counter i := counter i + (1 : Int)
  payloads := setPending payloads j (pending j + (1 : Int))
}

-- `\E i \in Node : RecvMsg(i)`
action RecvMsg {
  require ∃ i : node, pending i > (0 : Int)
  let i :| pending i > (0 : Int)
  payloads := setPending payloads i (pending i - (1 : Int))
  counter i := counter i - (1 : Int)
  color i := black
  active i := true
}

-- `\E i \in Node : Deactivate(i)`
action Deactivate {
  require ∃ i : node, active i
  let i :| active i
  active i := false
}

-- terminationDetected == token.pos = 0 /\ token.color = "white"
--   /\ token.q + counter[0] = 0 /\ color[0] = "white" /\ ~ active[0]
-- Termination == (\A i \in Node : ~ active[i]) /\ B = 0
-- TerminationDetection == terminationDetected => Termination
safety [TerminationDetection]
  (tokPos = nodeAt 0 ∧ tokColor = white ∧ tokQ + counter (nodeAt 0) = (0 : Int) ∧
     color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)) →
    ((∀ i : node, ¬ active i) ∧ B = (0 : Int))

action stutter { pure () }
-- TD observes the active map, pending counts, and derived detection flag.
macro "ewd998Field% " st:ident field:ident : term => do
  let projection := Lean.mkIdent (`Ewd998EWD998Concrete.State ++ field.getId)
  let label := Lean.mkIdent (`Ewd998EWD998Concrete.State.Label ++ field.getId)
  let representation := Lean.mkIdent `χ_rep
  `(($representation $label).get ($projection (IsSubStateOf.getFrom $st)))

temporal (only := verify) [TDRefinement]
  (let running := fun (s : σ) => ewd998Field% s active
   let count := fun (s : σ) => pendingAt (ewd998Field% s payloads)
   let detected := fun (s : σ) =>
     (ewd998Field% s tokPos) = nodeAt 0 ∧ (ewd998Field% s tokColor) = white ∧
       (ewd998Field% s tokQ) + (ewd998Field% s counter) (nodeAt 0) = (0 : Int) ∧
       (ewd998Field% s color) (nodeAt 0) = white ∧ (running s) (nodeAt 0) = false
   let terminated := fun s => ∀ i : node, (running s) i = false ∧ (count s) i = 0
   let detect := fun before after => running before = running after ∧ count before = count after ∧
     terminated before ∧ ¬ detected before ∧ detected after
   let targetStep := fun before after =>
     (running before = running after ∧ count before = count after ∧
       (detected before ↔ detected after)) ∨ detect before after ∨
     (∃ i : node, (running before) i = true ∧ count before = count after ∧
       (∀ j : node, (running after) j = if j = i then false else (running before) j) ∧
       ((detected after ↔ detected before) ∨ (detected after ↔ terminated after))) ∨
     (∃ i j : node, (running before) i = true ∧ running before = running after ∧
       (∀ k : node, (count after) k = (count before) k + if k = j then 1 else 0) ∧
       (detected after ↔ detected before)) ∨
     (∃ i : node, (count before) i > 0 ∧
       (∀ j : node, (running after) j = if j = i then true else (running before) j) ∧
       (∀ j : node, (count after) j = (count before) j - if j = i then 1 else 0) ∧
       (detected after ↔ detected before))
   let sourceSystem := fun before after =>
     (InitiateProbe before after ∨ PassToken before after) ∧
       ((ewd998Field% before tokPos) ≠ (ewd998Field% after tokPos) ∨
        (ewd998Field% before tokColor) ≠ (ewd998Field% after tokColor) ∨
        (ewd998Field% before tokQ) ≠ (ewd998Field% after tokQ) ∨
        (ewd998Field% before color) ≠ (ewd998Field% after color))
   let targetInit := Lentil.state_pred fun s => (∀ i : node, (count s) i = 0) ∧
     (detected s → terminated s)
   let targetEnabled := Lentil.state_pred fun s => terminated s ∧ ¬ detected s
   [tlfml| 𝒲ℱ sourceSystem → targetInit ∧ □ ⟨targetStep⟩ ∧
     ((◇ □ targetEnabled) → □ ◇ ⟨detect⟩)])

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Ewd998EWD998Concrete
