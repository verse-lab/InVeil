-- The scheduled checks share the executable representation selected by configuredSorts.
private abbrev ScenarioState (n : Nat) [NeZero n] :=
  State (FieldConcreteType (Fin n) (ServerSet n) (Entry n) (EntrySeq n) (Message n) (MessageSeq n)
    (ConfigurationMap n) (Acknowledgements n) lstateT_IndT prevoteT_IndT rvRespT_IndT
    aeReqT_IndT aeRespT_IndT)

private abbrev scenarioFields (n : Nat) [NeZero n] :=
  instFieldRepresentation (Fin n) (ServerSet n) (Entry n) (EntrySeq n) (Message n) (MessageSeq n)
    (ConfigurationMap n) (Acknowledgements n) lstateT_IndT prevoteT_IndT rvRespT_IndT
    aeReqT_IndT aeRespT_IndT

private abbrev configurations {n : Nat} [NeZero n] (st : ScenarioState n) :=
  (scenarioFields n State.Label.configurations).get st.configurations

private abbrev committedIndex {n : Nat} [NeZero n] (st : ScenarioState n) :=
  (scenarioFields n State.Label.commitIndex).get st.commitIndex

private def newestConfiguration {n : Nat} (th : ConfiguredTheory n) (c : ConfigurationMap n) :=
  FinMap.lookup c (th.maxConfigIndex c)

abbrev joinedConfiguration {n : Nat} [NeZero n] (th : ConfiguredTheory n) (st : ScenarioState n) : Prop :=
  let newest := newestConfiguration th (configurations st 0)
  FinSet.card newest = 2 ∧ FinSet.mem (0 : Fin n) newest ∧ FinSet.mem (1 : Fin n) newest

abbrev retiringConfiguration {n : Nat} [NeZero n] (th : ConfiguredTheory n) (st : ScenarioState n) : Prop :=
  let newest := newestConfiguration th (configurations st 0)
  FinSet.card newest = 1 ∧ FinSet.mem (1 : Fin n) newest

abbrev jointConfigurationCommitted {n : Nat} [NeZero n]
    (th : ConfiguredTheory n) (st : ScenarioState n) : Prop :=
  committedIndex st 0 = 4 ∧ committedIndex st 1 = 4 ∧ joinedConfiguration th st

abbrev rollbackCompleted {n : Nat} [NeZero n] (th : ConfiguredTheory n) (st : ScenarioState n) : Prop :=
  let currentTerm := (scenarioFields n State.Label.currentTerm).get st.currentTerm
  let leadershipState := (scenarioFields n State.Label.leadershipState).get st.leadershipState
  let logs := (scenarioFields n State.Label.logs).get st.logs
  currentTerm 1 = 3 ∧ leadershipState 1 = .Leader ∧
    committedIndex st 0 = 6 ∧ committedIndex st 1 = 6 ∧ th.entryTerm (TSeq.nth (logs 0) 5) = 3

abbrev retirementCompletedInScenario {n : Nat} [NeZero n]
    (th : ConfiguredTheory n) (st : ScenarioState n) : Prop :=
  let membershipState := (scenarioFields n State.Label.membershipState).get st.membershipState
  let leadershipState := (scenarioFields n State.Label.leadershipState).get st.leadershipState
  let c := configurations st 0
  let newest := newestConfiguration th c
  membershipState 0 = .RetiredCommitted ∧ leadershipState 0 = .Follower ∧
    committedIndex st 0 = 8 ∧ ¬ th.multipleConfigs c ∧ FinSet.card newest = 1 ∧ FinSet.mem (1 : Fin n) newest
