import Consensus
import Voting
import TraceRefinement

namespace PaxosTuringVotingGoals

open PaxosTuringVotingConcrete

private abbrev VotingTheory (value acceptor quorum ballot : Type) :=
  PaxosTuringVotingConcrete.Theory value acceptor quorum ballot

private abbrev VotingState (value acceptor quorum ballot : Type) :=
  PaxosTuringVotingConcrete.State (PaxosTuringVotingConcrete.FieldAbstractType value acceptor quorum ballot)

private abbrev ConsensusState (value : Type) :=
  PaxosTuringConsensusConcrete.State (PaxosTuringConsensusConcrete.FieldAbstractType value)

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
  let voting := PaxosTuringVotingConcrete.relationalTransitionSystem value acceptor quorum ballot
  let consensus := PaxosTuringConsensusConcrete.relationalTransitionSystem value
  ∀ th states, TlapsBench.behavior voting th states →
    TlapsBench.behavior consensus { isValue := th.isValue } (fun i => projectChosen th (states i))

section Lemmas

variable {value acceptor quorum ballot : Type}
  [Inhabited value] [Inhabited acceptor] [Inhabited quorum] [Inhabited ballot]
  [DecidableEq value] [DecidableEq acceptor] [DecidableEq quorum] [DecidableEq ballot]

def AllSafeAtZero_T (th : VotingTheory value acceptor quorum ballot)
    (s : VotingState value acceptor quorum ballot) (b : ballot) (v : value) : Prop :=
  Assumptions (ρ := VotingTheory value acceptor quorum ballot) value acceptor quorum ballot th →
    th.ballotNumber b = 0 → SafeAt b v th s

def ChoosableThm_T (th : VotingTheory value acceptor quorum ballot)
    (s : VotingState value acceptor quorum ballot) (b : ballot) (v : value) : Prop :=
  b ≠ th.noBallot → chosenAt th s b v → NoneOtherChoosableAt b v th s

def ShowsSafety_T (th : VotingTheory value acceptor quorum ballot)
    (s : VotingState value acceptor quorum ballot) (q : quorum) (b : ballot) (v : value) : Prop :=
  Assumptions (ρ := VotingTheory value acceptor quorum ballot) value acceptor quorum ballot th →
    Inv th s → th.isQuorum q → b ≠ th.noBallot → ShowsSafeAt q b v th s → SafeAt b v th s

end Lemmas

end PaxosTuringVotingGoals
