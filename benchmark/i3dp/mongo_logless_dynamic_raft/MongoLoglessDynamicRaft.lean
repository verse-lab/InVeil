import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `MongoLoglessDynamicRaft.tla` (will62794/endive `8b6f2ab`,
`benchmarks/`): MongoDB's logless dynamic reconfiguration protocol for Raft at
the level of terms, primaries and configurations. `Init`, `Next` (its four
actions) and `Safety == OnePrimaryPerTerm`. The source is in `reference/`;
the mapping and the encoding decisions are in the porting notes.

* `Server` is the sort `node`. A configuration, an element of
  `SUBSET Server`, is a value of the sort `nodeSet` (`TLA.FinSet`), and
  `Cardinality` is `FinSet.card` (an `Int`). The `set_*` assumptions are the
  laws of finite sets the model uses.
* `Secondary` and `Primary` are the enum `serverState`. `Nil` is not used by
  `Init`, `Next` or `Safety`.
* Terms and config versions are integers, as in the source: `currentTerm`,
  `configTerm` and `configVersion` are incremented. `InitTerm` is a constant.
* `MaxTerm` and `MaxConfigVersion` are source constants that only the TLC
  `CONSTRAINT StateConstraint` reads; the model keeps them, and
  `StateConstraint` is a `state_constraint`, which only the model checker
  reads (it is not a hypothesis of any proof obligation). -/
veil module MongoLoglessDynamicRaftConcrete

type node
type nodeSet
instantiate ns : TLA.FinSet node nodeSet
open TLA

-- CONSTANTS Secondary, Primary
enum serverState = { Secondary, Primary }

-- CONSTANT InitTerm
immutable individual InitTerm : Int
-- CONSTANTS MaxTerm, MaxConfigVersion: read only by StateConstraint.
immutable individual MaxTerm : Int
immutable individual MaxConfigVersion : Int

-- VARIABLE currentTerm, state, configVersion, configTerm, config
function currentTerm : node → Int
function state : node → serverState
function configVersion : node → Int
function configTerm : node → Int
function config : node → nodeSet

#gen_state

prove_on_instantiation { nodeSet := Finset node }

-- The source has no ASSUME.

-- The laws of finite sets (`TLA.LawfulFinSet`) for the operations the model
-- uses: membership, `\cap` and `Cardinality`, with `{}` and `\cup` in the
-- laws that fix `Cardinality` (`Cardinality({}) = 0`,
-- `Cardinality(S \cup T) + Cardinality(S \cap T) = Cardinality(S) + Cardinality(T)`)
-- and `\subseteq` as pointwise membership.
assumption [set_mem_empty] ∀ x : node, ¬ FinSet.mem x (FinSet.empty : nodeSet)
assumption [set_mem_inter] ∀ (x : node) (a b : nodeSet),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_mem_union] ∀ (x : node) (a b : nodeSet),
  FinSet.mem x (FinSet.union a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : nodeSet, 0 ≤ FinSet.card s
assumption [set_card_empty] FinSet.card (FinSet.empty : nodeSet) = 0
assumption [set_card_union] ∀ a b : nodeSet,
  FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_le_of_subset] ∀ a b : nodeSet,
  (∀ x : node, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

-- Quorums(S) == {i \in SUBSET(S) : Cardinality(i) * 2 > Cardinality(S)}
-- Only tested for membership: `Quorums S Q` is `Q \in Quorums(S)`.
theory ghost relation Quorums (S Q : nodeSet) :=
  (∀ n : node, FinSet.mem n Q → FinSet.mem n S) ∧ FinSet.card Q * 2 > FinSet.card S

-- QuorumsAt(i) == Quorums(config[i])
ghost relation QuorumsAt (i : node) (Q : nodeSet) := Quorums (config i) Q

-- IsNewerConfig(i, j) ==
--     \/ configTerm[i] > configTerm[j]
--     \/ /\ configTerm[i] = configTerm[j]
--        /\ configVersion[i] > configVersion[j]
ghost relation IsNewerConfig (i j : node) :=
  configTerm i > configTerm j ∨ (configTerm i = configTerm j ∧ configVersion i > configVersion j)

-- IsNewerOrEqualConfig(i, j) ==
--     \/ /\ configTerm[i] = configTerm[j]
--        /\ configVersion[i] = configVersion[j]
--     \/ IsNewerConfig(i, j)
ghost relation IsNewerOrEqualConfig (i j : node) :=
  (configTerm i = configTerm j ∧ configVersion i = configVersion j) ∨ IsNewerConfig i j

-- CanVoteForConfig(i, j, term) ==
--     /\ currentTerm[i] < term
--     /\ IsNewerOrEqualConfig(j, i)
ghost relation CanVoteForConfig (i j : node) (term : Int) :=
  currentTerm i < term ∧ IsNewerOrEqualConfig j i

-- QuorumsOverlap(x, y) == \A qx \in Quorums(x), qy \in Quorums(y) : qx \cap qy # {}
-- `qx \cap qy # {}` is written as a member of `qx \cap qy`.
theory ghost relation QuorumsOverlap (x y : nodeSet) :=
  ∀ qx qy : nodeSet, Quorums x qx → Quorums y qy → ∃ n : node, FinSet.mem n (FinSet.inter qx qy)

-- ConfigIsCommitted(s) ==
--     /\ state[s] = Primary
--     /\ configTerm[s] = currentTerm[s]
--     /\ \E Q \in QuorumsAt(s) :
--         \A t \in Q :
--             /\ configVersion[s] = configVersion[t]
--             /\ configTerm[s] = configTerm[t]
--             /\ currentTerm[t] = currentTerm[s]
ghost relation ConfigIsCommitted (s : node) :=
  state s = Primary ∧
  configTerm s = currentTerm s ∧
  ∃ Q : nodeSet, QuorumsAt s Q ∧
    ∀ t : node, FinSet.mem t Q →
      configVersion s = configVersion t ∧
      configTerm s = configTerm t ∧
      currentTerm t = currentTerm s

attribute [local nextSimp, local smtSimp] Quorums QuorumsAt IsNewerConfig IsNewerOrEqualConfig
  CanVoteForConfig QuorumsOverlap ConfigIsCommitted

-- Init ==
--     /\ currentTerm = [i \in Server |-> InitTerm]
--     /\ state       = [i \in Server |-> Secondary]
--     /\ configVersion =  [i \in Server |-> 1]
--     /\ configTerm    =  [i \in Server |-> InitTerm]
--     /\ \E initConfig \in SUBSET Server :
--         /\ initConfig # {}
--         /\ config = [i \in Server |-> initConfig]
after_init {
  currentTerm I := InitTerm
  state I := Secondary
  configVersion I := (1 : Int)
  configTerm I := InitTerm
  -- `initConfig # {}` is written as a member of `initConfig`.
  let initConfig : nodeSet :| ∃ n : node, FinSet.mem n initConfig
  config I := initConfig
}

-- Next == ReconfigAction \/ SendConfigAction \/ BecomeLeaderAction \/ UpdateTermsAction
-- One action per disjunct; the `\E` over `Server` are parameters.

-- ReconfigAction == \E s \in Server, newConfig \in SUBSET Server : Reconfig(s, newConfig)
-- Reconfig(i, newConfig) ==
--     /\ state[i] = Primary
--     /\ ConfigIsCommitted(i)
--     /\ QuorumsOverlap(config[i], newConfig)
--     /\ i \in newConfig
--     /\ configTerm' = [configTerm EXCEPT ![i] = currentTerm[i]]
--     /\ configVersion' = [configVersion EXCEPT ![i] = configVersion[i] + 1]
--     /\ config' = [config EXCEPT ![i] = newConfig]
--     /\ UNCHANGED <<currentTerm, state>>
action Reconfig (i : node) {
  require state i = Primary
  require ConfigIsCommitted i
  -- \E newConfig \in SUBSET Server
  let newConfig : nodeSet :| QuorumsOverlap (config i) newConfig ∧ FinSet.mem i newConfig
  configTerm i := currentTerm i
  configVersion i := configVersion i + (1 : Int)
  config i := newConfig
}

-- SendConfigAction == \E s,t \in Server : SendConfig(s, t)
-- SendConfig(i, j) ==
--     /\ state[j] = Secondary
--     /\ IsNewerConfig(i, j)
--     /\ configVersion' = [configVersion EXCEPT ![j] = configVersion[i]]
--     /\ configTerm' = [configTerm EXCEPT ![j] = configTerm[i]]
--     /\ config' = [config EXCEPT ![j] = config[i]]
--     /\ UNCHANGED <<currentTerm, state>>
action SendConfig (i j : node) {
  require state j = Secondary
  require IsNewerConfig i j
  let vi := configVersion i
  let ti := configTerm i
  let ci := config i
  configVersion j := vi
  configTerm j := ti
  config j := ci
}

-- BecomeLeaderAction == \E i \in Server : \E Q \in Quorums(config[i]) : BecomeLeader(i, Q)
-- BecomeLeader(i, voteQuorum) ==
--     LET newTerm == currentTerm[i] + 1 IN
--     /\ i \in config[i]
--     /\ i \in voteQuorum
--     /\ \A v \in voteQuorum : CanVoteForConfig(v, i, newTerm)
--     /\ currentTerm' = [s \in Server |-> IF s \in voteQuorum THEN newTerm ELSE currentTerm[s]]
--     /\ state' = [s \in Server |->
--                     IF s = i THEN Primary
--                     ELSE IF s \in voteQuorum THEN Secondary
--                     ELSE state[s]]
--     /\ configTerm' = [configTerm EXCEPT ![i] = newTerm]
--     /\ UNCHANGED <<config, configVersion>>
action BecomeLeader (i : node) {
  let newTerm : Int := currentTerm i + 1
  require FinSet.mem i (config i)
  -- \E Q \in Quorums(config[i]), with the guards on it
  let voteQuorum : nodeSet :| Quorums (config i) voteQuorum ∧
    FinSet.mem i voteQuorum ∧
    ∀ v : node, FinSet.mem v voteQuorum → CanVoteForConfig v i newTerm
  currentTerm S := if FinSet.mem S voteQuorum then newTerm else currentTerm S
  state S := if S = i then Primary else if FinSet.mem S voteQuorum then Secondary else state S
  configTerm i := newTerm
}

-- UpdateTermsAction == \E s,t \in Server : UpdateTerms(s,t)
-- UpdateTerms(i, j) ==
--     /\ UpdateTermsExpr(i, j)
--     /\ UNCHANGED <<configVersion, configTerm, config>>
-- UpdateTermsExpr(i, j) ==
--     /\ currentTerm[i] > currentTerm[j]
--     /\ currentTerm' = [currentTerm EXCEPT ![j] = currentTerm[i]]
--     /\ state' = [state EXCEPT ![j] = Secondary]
action UpdateTerms (i j : node) {
  require currentTerm i > currentTerm j
  currentTerm j := currentTerm i
  state j := Secondary
}

-- Safety == /\ OnePrimaryPerTerm
-- OnePrimaryPerTerm ==
--     \A s,t \in Server :
--         (/\ state[s] = Primary
--          /\ state[t] = Primary
--          /\ currentTerm[s] = currentTerm[t]) => (s = t)
safety [OnePrimaryPerTerm]
  ∀ s t : node, state s = Primary → state t = Primary → currentTerm s = currentTerm t → s = t

-- StateConstraint == \A s \in Server :
--                     /\ currentTerm[s] <= MaxTerm
--                     /\ configVersion[s] <= MaxConfigVersion
-- The cfg's CONSTRAINT: read by the model checker only.
state_constraint [StateConstraint]
  ∀ s : node, currentTerm s ≤ MaxTerm ∧ configVersion s ≤ MaxConfigVersion

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end MongoLoglessDynamicRaftConcrete
