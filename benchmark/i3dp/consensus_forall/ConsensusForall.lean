import VeilRefinement.Frontend

/-! Translation of `consensus_forall.tla` (Endive, will62794/endive
`8b6f2abd1988eeb308f965813635e9871f253e2d`, `benchmarks/`; the mypyvy example `consensus_forall`
translated to TLA+): nodes request votes, vote at most once, collect votes, choose a voting quorum,
become leader and decide a value; the property is `Safety`. The source is in `reference/`.

* `Node` and `Value` are the sorts `node` and `value`.
* `Quorum` is the sort `quorum`: each element is a set of nodes through its membership (`n ∈ Q`).
* The sets of pairs `vote_request_msg`, `vote_msg`, `votes` and `decided` are relations on the
  pair's components, in the source's order: `<<i,j>> \in vote_request_msg` is
  `vote_request_msg i j`.
* The functions `voted` and `leader` in `[Node -> BOOLEAN]` are relations on `node`.
* `voting_quorum`, an element of `Quorum` in every reachable state, is an individual of the sort
  `quorum`. -/
veil module ConsensusForall

-- CONSTANT Node, Value, Quorum
type node
type value
-- The elements of Quorum, each a set of nodes through its membership.
type quorum
instantiate qm : Membership node quorum

-- VARIABLE vote_request_msg, voted, vote_msg, votes, leader, voting_quorum, decided
relation vote_request_msg : node → node → Bool
relation voted : node → Bool
relation vote_msg : node → node → Bool
relation votes : node → node → Bool
relation leader : node → Bool
individual voting_quorum : quorum
relation decided : node → value → Bool

#gen_state

-- Not in the source (it has no ASSUME): any two quorums intersect. The cfg's
-- Quorum = {{n1,n2},{n1,n3},{n2,n3}} satisfies it. TLC finds a Safety violation in the source
-- with Quorum = {{n1},{n2,n3}} (reference/tlc/MC_n3v2_disjoint.cfg).
assumption [QuorumIntersection] ∀ (Q1 Q2 : quorum), ∃ n : node, n ∈ Q1 ∧ n ∈ Q2

-- Init ==
--     /\ vote_request_msg = {}
--     /\ voted = [s \in Node |-> FALSE]
--     /\ vote_msg = {}
--     /\ votes = {}
--     /\ leader = [s \in Node |-> FALSE]
--     /\ voting_quorum \in Quorum
--     /\ decided = {}
after_init {
  vote_request_msg I J := false
  voted N := false
  vote_msg I J := false
  votes I J := false
  leader N := false
  voting_quorum := *
  decided N V := false
}

-- Next == SendRequestVoteAction \/ SendVoteAction \/ RecvVoteAction
--         \/ ChooseVotingQuorumAction \/ BecomeLeaderAction \/ DecideAction
-- One action per disjunct; the \E of each XAction are the action's parameters.

-- SendRequestVoteAction == \E i,j \in Node : SendRequestVote(i,j)
-- SendRequestVote(i,j) ==
--     /\ vote_request_msg' = vote_request_msg \cup {<<i,j>>}
--     /\ UNCHANGED <<voted, vote_msg, votes, leader, voting_quorum,decided>>
action SendRequestVote (i j : node) {
  vote_request_msg i j := true
}

-- SendVoteAction == \E i,j \in Node : SendVote(i,j)
-- SendVote(src,dst)==
--     /\ ~voted[src]
--     /\ <<dst,src>> \in vote_request_msg
--     /\ vote_msg' = vote_msg \cup {<<src,dst>>}
--     /\ voted' = [voted EXCEPT ![src] = TRUE]
--     /\ UNCHANGED <<vote_request_msg, votes, leader, voting_quorum,decided>>
action SendVote (src dst : node) {
  require ¬ voted src
  require vote_request_msg dst src
  vote_msg src dst := true
  voted src := true
}

-- RecvVoteAction == \E i,j \in Node : RecvVote(i,j)
-- RecvVote(i,sender)==
--     /\ <<sender,i>> \in vote_msg
--     /\ votes' = votes \cup {<<i,sender>>}
--     /\ UNCHANGED <<vote_request_msg, vote_msg, voted, leader, voting_quorum,decided>>
action RecvVote (i sender : node) {
  require vote_msg sender i
  votes i sender := true
}

-- ChooseVotingQuorumAction == \E i \in Node : ChooseVotingQuorum(i)
-- ChooseVotingQuorum(i) ==
--     \E Q \in Quorum :
--     /\ \A v \in Q : <<i,v>> \in votes
--     /\ voting_quorum' = Q
--     /\ UNCHANGED <<vote_request_msg, vote_msg, votes, voted, leader,decided>>
action ChooseVotingQuorum (i : node) {
  let Q : quorum :| ∀ v : node, v ∈ Q → votes i v
  voting_quorum := Q
}

-- BecomeLeaderAction == \E i \in Node : BecomeLeader(i)
-- BecomeLeader(i) ==
--     /\ voting_quorum # {}
--     /\ \A v \in voting_quorum : <<i,v>> \in votes
--     /\ leader' = [leader EXCEPT ![i] = TRUE]
--     /\ UNCHANGED <<vote_request_msg, vote_msg, voted, votes, voting_quorum,decided>>
action BecomeLeader (i : node) {
  require ∃ n : node, n ∈ voting_quorum
  require ∀ v : node, v ∈ voting_quorum → votes i v
  leader i := true
}

-- DecideAction == \E i \in Node, v \in Value : Decide(i, v)
-- Decide(i,v) ==
--     /\ leader[i]
--     /\ \A vx \in Value : <<i,vx>> \notin decided
--     /\ decided' = decided \cup {<<i,v>>}
--     /\ UNCHANGED <<vote_request_msg, vote_msg, voted, votes, leader, voting_quorum>>
action Decide (i : node) (v : value) {
  require leader i
  require ∀ vx : value, ¬ decided i vx
  decided i v := true
}

-- Safety ==
--     \A n1,n2 \in Node : \A v1,v2 \in Value :
--         (<<n1,v1>> \in decided /\ <<n2,v2>> \in decided) => (v1=v2)
safety [Safety] ∀ (n1 n2 : node) (v1 v2 : value), decided n1 v1 ∧ decided n2 v2 → v1 = v2

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end ConsensusForall
