import VeilRefinement.Frontend

veil module RecordConcrete

type participant
type ballot

immutable relation Participant : participant → Bool
immutable function ballotValue : ballot → Int
immutable individual zeroBallot : ballot

function maxBalField : participant → participant → ballot
function maxVBalField : participant → participant → ballot

#gen_state

assumption [ballotNonnegative] ∀ b, 0 ≤ ballotValue b
assumption [ballotInjective] ∀ b c, ballotValue b = ballotValue c → b = c
assumption [ballotZero] ballotValue zeroBallot = 0
assumption [ballotBound] ∀ b, ballotValue b ≤ 2
assumption [ballotRange] ∀ n : Fin 3, ∃ b, ballotValue b = (n.val : Int)

after_init {
  maxBalField P Q := zeroBallot
  maxVBalField P Q := zeroBallot
}

action Prepare (p : participant) (b : ballot) {
  require Participant p
  require ballotValue (maxBalField p p) < ballotValue b
  maxBalField p p := b
}

action stutter {
  pure ()
}

-- INVEIL_INVARIANTS
#gen_spec
-- TLC replaces Nat with 0..2 in this finite execution.
abbrev ConfiguredTheory := Theory (Fin 2) (Fin 3)

def configuredTheory : ConfiguredTheory where
  Participant := fun _ => true
  ballotValue b := b.val
  zeroBallot := 0

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 3) configuredTheory := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 3) configuredTheory) :=
  ⟨configuredAssumptions⟩

-- INVEIL_CHECK
#register_module
end RecordConcrete
