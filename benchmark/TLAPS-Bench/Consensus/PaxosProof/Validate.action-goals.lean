-- Check the full finite tables symbolically, including unreachable pre-states.
-- Use the same immutable interpretation as the safety profile.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open ConsensusPaxosProofConcrete.ActionGoals

private abbrev profileTheory :
    ConsensusPaxosProofConcrete.Theory (Fin 2) (Fin 1) (Fin 1) (Fin 3) where
  noBallot := configuredTheory.noBallot
  ballotNumber := configuredTheory.ballotNumber
  isValue := configuredTheory.isValue
  isAcceptor := configuredTheory.isAcceptor
  isQuorum := configuredTheory.isQuorum
  member := configuredTheory.member
  valIsNat := configuredTheory.valIsNat
  valNat := configuredTheory.valNat
  noneInValue := configuredTheory.noneInValue
  noneV := configuredTheory.noneV

attribute [local simp] profileTheory configuredTheory phase2aAt
  ConsensusPaxosProofConcrete.ActionGoals.atWitness
  votingStep sameVotes samePromises promiseUpdate
  ConsensusPaxosProofConcrete.SourceInv ConsensusPaxosProofConcrete.TypeOK
  ConsensusPaxosProofConcrete.StructOK1 ConsensusPaxosProofConcrete.StructOK2
  ConsensusPaxosProofConcrete.StructOK3 ConsensusPaxosProofConcrete.StructOK4
  ConsensusPaxosProofConcrete.StructOK5 ConsensusPaxosProofConcrete.repEq
  ConsensusPaxosProofConcrete.repIsNone ConsensusPaxosProofConcrete.ShowsSafeAt
  Fin.forall_fin_succ Fin.exists_fin_succ Bool.forall_bool Bool.exists_bool
  IsSubReaderOf.readFrom IsSubStateOf.getFrom IsSubStateOf.setIn

-- There is one acceptor. Enumerate its two ballot fields and its value
-- field. The message tables remain free Boolean inputs to the SAT check.
local macro "checkFiniteTables " mb:ident mvb:ident mv:ident : tactic => `(tactic| (
  simp [substateSimp, dsimpFieldRepresentationGet]
  all_goals
    generalize $mb (0 : Fin 1) = r
    generalize $mvb (0 : Fin 1) = r'
    generalize $mv (0 : Fin 1) = u
    revert r r' u
    simp
    repeat' apply And.intro
  all_goals intros
  all_goals first | assumption | contradiction | bv_decide))

local instance : Decidable (veil_dsimp% [ConsensusPaxosProofConcrete.Phase2aShowsSafe.Predicate,
    instIsSubReaderOfRefl.readFrom_id] (ConsensusPaxosProofConcrete.Phase2aShowsSafe.Predicate profileTheory)) := isTrue (by
  intro s t
  cases s with
  | mk mb mvb mv tag m1a m1b m2a m2b =>
    checkFiniteTables mb mvb mv)

local instance : Decidable (veil_dsimp% [ConsensusPaxosProofConcrete.PaxosNextRefinesVoting.Predicate,
    instIsSubReaderOfRefl.readFrom_id] (ConsensusPaxosProofConcrete.PaxosNextRefinesVoting.Predicate profileTheory)) := isTrue (by
  intro s
  cases s with
  | mk mb mvb mv tag m1a m1b m2a m2b =>
    intro t ⟨label, step⟩ inv
    cases label <;> simp only [ConsensusPaxosProofConcrete.relationalTransitionSystem,
      ConsensusPaxosProofConcrete.Next, ConsensusPaxosProofConcrete.NextAct, nextSimp] at step
    case' Phase1a =>
      obtain ⟨b, _, rfl⟩ := step
      revert inv b
    case' Phase1b a =>
      obtain ⟨_, b, _, _, rfl⟩ := step
      revert inv a b
    case' Phase2a v =>
      obtain ⟨_, b, _, _, _, rfl⟩ := step
      revert inv v b
    case' Phase2b a =>
      obtain ⟨_, b, v, _, _, _, rfl⟩ := step
      revert inv a b v
    all_goals checkFiniteTables mb mvb mv)
