import Consensus
import Voting
import TraceRefinement

namespace PaxosVotingGoals

private abbrev VotingTheory (value acceptor quorum ballot : Type) :=
  TlaplusPaxosVotingConcrete.Theory value acceptor quorum ballot

private abbrev VotingState (value acceptor quorum ballot : Type) :=
  TlaplusPaxosVotingConcrete.State (TlaplusPaxosVotingConcrete.FieldAbstractType value acceptor quorum ballot)

private abbrev ConsensusState (value : Type) :=
  TlaplusPaxosConsensusConcrete.State (TlaplusPaxosConsensusConcrete.FieldAbstractType value)

/-- A ballot is chosen for a value when every acceptor in some quorum voted for it. -/
def chosenAt {value acceptor quorum ballot : Type} (th : VotingTheory value acceptor quorum ballot)
    (s : VotingState value acceptor quorum ballot) (b : ballot) (v : value) : Prop :=
  ∃ q : quorum, th.isQuorum q ∧ ∀ a : acceptor, th.member a q → s.vote a b v = true

/-- The source's substitution for the Consensus instance's chosen set. -/
noncomputable def projectChosen {value acceptor quorum ballot : Type}
    (th : VotingTheory value acceptor quorum ballot) (s : VotingState value acceptor quorum ballot) :
    ConsensusState value := by
  classical
  exact { chosen := fun v => decide (th.isValue v ∧ ∃ b : ballot, b ≠ th.noBallot ∧ chosenAt th s b v) }

def Implementation (value acceptor quorum ballot : Type)
    [Inhabited value] [Inhabited acceptor] [Inhabited quorum] [Inhabited ballot] : Prop :=
  let voting := TlaplusPaxosVotingConcrete.relationalTransitionSystem value acceptor quorum ballot
  let consensus := TlaplusPaxosConsensusConcrete.relationalTransitionSystem value
  ∀ th states, TlapsBench.behavior voting th states →
    TlapsBench.behavior consensus {} (fun i => projectChosen th (states i))

def QuorumNonEmpty {value acceptor quorum ballot : Type}
    [Inhabited value] [Inhabited acceptor] [Inhabited quorum] [Inhabited ballot]
    [DecidableEq value] [DecidableEq acceptor] [DecidableEq quorum] [DecidableEq ballot]
    (th : VotingTheory value acceptor quorum ballot) : Prop :=
  TlaplusPaxosVotingConcrete.Assumptions (ρ := VotingTheory value acceptor quorum ballot)
    value acceptor quorum ballot th →
    ∀ q : quorum, th.isQuorum q → ∃ a : acceptor, th.member a q

end PaxosVotingGoals
