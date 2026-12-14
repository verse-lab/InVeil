import VeilRefinement.Frontend

/-! Translation of `EWD840_proof/EWD840.tla` (the model and
    `TerminationDetection`), re-exported by `EWD840_proofDefs.tla` and asserted
    as theorem `Safety` in `EWD840_proof.tla`.

    `Node == 0 .. N-1` is the sort `node`, with a bijection to the source
    indices. -/
veil module Ewd840ProofConcrete

type node

enum colorT = {white, black}

-- CONSTANT N; ASSUME N \in Nat \ {0}
immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

relation active : node → Bool
function color : node → colorT
individual tpos : node
individual tcolor : colorT

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

-- Init: active \in [Node -> BOOLEAN], color \in [Node -> Color],
--       tpos \in Node, tcolor = "black"
after_init {
  active I := *
  color I := *
  tpos := *
  tcolor := black
}

action InitiateProbe {
  require tpos = nodeAt 0
  require tcolor = black ∨ color (nodeAt 0) = black
  tpos := nodeAt (numNodes - 1)
  tcolor := white
  color (nodeAt 0) := white
}

-- `System`'s `PassToken(i)` for a node other than the initiator.
action PassToken (i : node) {
  require i ≠ nodeAt 0 ∧ tpos = i
  require ¬ active i ∨ color i = black ∨ tcolor = black
  tpos := nodeAt (indexOf i - 1)
  tcolor := if color i = black then black else tcolor
  color i := white
}

action SendMsg (i j : node) {
  require active i ∧ j ≠ i
  active j := true
  if indexOf j > indexOf i then
    color i := black
}

action Deactivate (i : node) {
  require active i
  active i := false
}

-- terminationDetected == tpos = 0 /\ tcolor = "white"
--                        /\ color[0] = "white" /\ ~ active[0]
-- TerminationDetection == terminationDetected => \A i \in Node : ~ active[i]
safety [TerminationDetection]
  (tpos = nodeAt 0 ∧ tcolor = white ∧ color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)) →
    ∀ i : node, ¬ active i

action stutter { pure () }
-- TD substitutes the flags and activity map below for the detector state.
macro "ewd840Field% " st:ident field:ident : term => do
  let projection := Lean.mkIdent (`Ewd840ProofConcrete.State ++ field.getId)
  let label := Lean.mkIdent (`Ewd840ProofConcrete.State.Label ++ field.getId)
  let representation := Lean.mkIdent `χ_rep
  `(($representation $label).get ($projection (IsSubStateOf.getFrom $st)))

temporal (only := verify) [TDRefinement]
  (let running := fun (s : σ) => ewd840Field% s active
   let detected := fun (s : σ) =>
     (ewd840Field% s tpos) = nodeAt 0 ∧ (ewd840Field% s tcolor) = white ∧
       (ewd840Field% s color) (nodeAt 0) = white ∧ (running s) (nodeAt 0) = false
   let terminated := fun s => ∀ i : node, (running s) i = false
   let detect := fun before after => running before = running after ∧
     terminated before ∧ ¬ detected before ∧ detected after
   let targetStep := fun before after =>
     (running before = running after ∧ (detected before ↔ detected after)) ∨
     detect before after ∨
     (∃ i : node, (running before) i = true ∧
       (∀ j : node, (running after) j = if j = i then false else (running before) j) ∧
       ((detected after ↔ detected before) ∨ (detected after ↔ terminated after))) ∨
     (∃ i j : node, (running before) i = true ∧
       (∀ k : node, (running after) k = if k = j then true else (running before) k) ∧
       (detected after ↔ detected before))
   let sourceSystem := fun before after =>
     (InitiateProbe before after ∨ ∃ i : node, PassToken i before after) ∧
       ((ewd840Field% before tpos) ≠ (ewd840Field% after tpos) ∨
        (ewd840Field% before tcolor) ≠ (ewd840Field% after tcolor) ∨
        (ewd840Field% before color) ≠ (ewd840Field% after color))
   let targetEnabled := Lentil.state_pred fun s => terminated s ∧ ¬ detected s
   let targetInit := Lentil.state_pred fun s => detected s → terminated s
   [tlfml| 𝒲ℱ sourceSystem →
     targetInit ∧
       □ ⟨targetStep⟩ ∧
       ((◇ □ targetEnabled) → □ ◇ ⟨detect⟩)])

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Ewd840ProofConcrete
