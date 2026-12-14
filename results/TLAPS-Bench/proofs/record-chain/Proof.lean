import VeilRefinement
import VeilChain
import ShrinkVCPremises
import VeilRefinement.Goal

/-!
# Record refines Simple Voting

Only the diagonal entries of the ballot matrix are visible to Simple Voting.
Each Prepare step increases one visible ballot. A stutter leaves them all unchanged.
Both models register their definitions so the refinement goal can refer to them
after their modules close.
-/

/-! ## Abstract model -/

veil module SimpleVoting

type participant
type ballot

immutable relation Participant : participant → Bool
immutable function ballotValue : ballot → Int
immutable individual zeroBallot : ballot
function maxBal : participant → ballot

#gen_state

after_init {
  maxBal P := zeroBallot
}

action IncreaseMaxBal (p : participant) (b : ballot) {
  require Participant p
  require ballotValue (maxBal p) < ballotValue b
  maxBal p := b
}

#gen_spec
#register_module
end SimpleVoting

/-! ## Concrete model and its invariants -/

veil module Record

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
assumption [ballotRange] ∀ n : Int, 0 ≤ n → ∃ b, ballotValue b = n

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

-- Representation clauses for Record (the model declares no safety clause).
-- Prepare writes only the diagonal entry maxBalField p p, and only for a
-- participant p; maxVBalField is never written after init.

-- Representation: maxVBalField is set to zeroBallot at init and never written.
-- components: vbal
invariant [vbal_untouched] ∀ P Q, maxVBalField P Q = zeroBallot

-- Representation: Prepare writes only the diagonal entry maxBalField p p.
-- components: bal
invariant [bal_offdiag_zero] ∀ P Q, P ≠ Q → maxBalField P Q = zeroBallot

-- Representation: Prepare requires Participant p, so a non-participant's
-- diagonal entry keeps its initial value (the refinement map's else branch).
-- components: bal
invariant [bal_nonparticipant_zero] ∀ P, ¬ Participant P → maxBalField P P = zeroBallot

#gen_spec

#shrink_vc_premises "results/TLAPS-Bench/proofs/record-chain/Premises.json"

-- Check the induction conditions and prove the invariant for every reachable state.
#inveil_gen_theorems (certificate := HeadCorrect)
end Record

/-! ## Projection from the concrete state to the abstract state -/

refinement_map SVSpec {
  sorts participant := participant
        ballot := ballot
  theory_map th => { Participant := th.Participant
                     ballotValue := th.ballotValue
                     zeroBallot := th.zeroBallot }
  state_map c => { maxBal := fun p => if th.Participant p then c.maxBalField p p else th.zeroBallot }
}

#refinement_goal SVSpec : Record => SimpleVoting

/-! ## Forward simulation
The simulation uses the representation invariants proved above.
-/

theorem record_refines_voting : SVSpec.ProofObligation := by
  intro hInv
  unfold SVSpec.Obligation
  intros
  constructor
  · intro th hA
    trivial
  · intro th s hA hi
    simp only [nextSimp, actSimp, substateSimp] at hi ⊢
    subst hi
    simp only [SVSpec.stateMap, SVSpec.theoryMap]
    dsimp only [setIn]
    simp only [ite_self]
  · intro th s lbl post hA hr hs
    cases lbl with
    | Prepare p b =>
      left
      refine ⟨.IncreaseMaxBal p b, ?_⟩
      veil_dsimp only [Record.Next, Record.NextTr, SimpleVoting.Next, SimpleVoting.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨h1, h2, h3⟩ := hs
      subst h3
      simp only [SVSpec.stateMap, SVSpec.theoryMap]
      refine ⟨h1, ?_, ?_⟩
      · simpa [h1] using h2
      · congr 1
        funext x
        by_cases hx : p = x
        · subst hx
          simp [h1]
        · simp [hx]
    | stutter =>
      right
      veil_dsimp only [Record.Next, Record.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      subst hs
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem SVSpec.refines : SVSpec.Obligation := by
  apply record_refines_voting
  unfold SVSpec.BaselineInvariant
  intros
  apply Record.HeadCorrect
  assumption

#chain_audit SVSpec.refines certificate Record
