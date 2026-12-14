import VeilRefinement.Frontend
-- For Support.lean's proofs about the executable `parent` maps: iterates and pigeonhole.
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole

/-! Translation of Leander Jehl's simplified HotStuff, `tla/hotstuff.tla` and `tla/Tree.tla` at
    leandernikolaus/hotstuff-ivy 21ef22e655338d70936807ea8689971e78888402. The quoted source is
    in `reference/`; the mapping and the encoding decisions are in PORTING_NOTES.md. -/
veil module HotStuffConcrete

-- Tree.tla: CONSTANT Blocks
type block
-- hotstuff.tla: CONSTANT CNodes, FNodes, Quorums
-- `node` is Nodes == CNodes \cup FNodes; FNodes is observed only through this union.
type node
-- The elements of Quorums, each a set of nodes through its membership.
type quorum
instantiate mem : Membership node quorum
-- [Blocks -> Blocks], the values of `parent`.
type parentMap

-- n \in CNodes
immutable relation CNodes : node → Bool
-- gen == CHOOSE b \in Blocks: TRUE
-- CHOOSE gives one fixed, otherwise unconstrained block.
immutable individual gen : block

-- Functions in [Blocks -> Blocks]: `get m c` is m[c], `set m b p` is [m EXCEPT ![b] = p] and
-- `identity` is [b \in Blocks |-> b].
immutable function get : parentMap → block → block
immutable function set : parentMap → block → block → parentMap
immutable individual identity : parentMap
-- Tree.tla: Ancestor(b, c) == \E i \in Nat: <<b, c>> \in ancestors[i], where ancestors[0] is the
-- identity on Blocks and ancestors[i] = Extend(ancestors[i-1]) adds <<b, c>> when
-- <<b, parent[c]>> is in ancestors[i-1]. It depends on the state only through `parent`:
-- `AncestorOf m b c` is Ancestor(b, c) when parent = m, that is, b = m[m[...m[c]...]] for zero or
-- more applications of m. Its laws are below.
immutable relation AncestorOf : parentMap → block → block → Bool

-- Tree.tla: VARIABLE round, parent
-- Rounds == Nat \cup {-1}; a round is an Int.
function round : block → Int
-- parent \in [Blocks -> Blocks] is a value of the sort `parentMap`, a function from blocks to
-- blocks: `Ancestor` is defined from the whole function, so the function is a value.
individual parent : parentMap
-- hotstuff.tla: VARIABLE votes, lock, max
-- votes[b] \in SUBSET Nodes: `votes b n` is n \in votes[b].
relation votes : block → node → Bool
function lock : node → block
function max : node → Int

#gen_state

-- ASSUME QuorumAssumption ==
--             /\ \A Q \in Quorums : Q \subseteq Nodes
--             /\ \A Q1, Q2 \in Quorums : \E n \in CNodes: n \in (Q1 \cap Q2)
--             /\ \A Q \in Quorums: \A S \in SUBSET Nodes:
--                                 Q \subseteq S => S \in Quorums
--             /\ Nodes \in Quorums
-- The first conjunct is a sort fact. The third, upward closure, is used in `Confirmed`: with it,
-- votes[b] \in Quorums holds exactly when some quorum is a subset of votes[b].
assumption [QuorumIntersection] ∀ (Q1 Q2 : quorum), ∃ n, CNodes n ∧ n ∈ Q1 ∧ n ∈ Q2
assumption [NodesQuorum] ∃ (Q : quorum), ∀ (n : node), n ∈ Q
-- ASSUME ExistsBlock == Blocks /= {} is a sort fact (`gen` is a block).

-- Functions in [Blocks -> Blocks]: EXCEPT and the identity.
assumption [get_set_same] ∀ (m : parentMap) (b p : block), get (set m b p) b = p
assumption [get_set_other] ∀ (m : parentMap) (b p c : block), c ≠ b → get (set m b p) c = get m c
assumption [get_identity] ∀ (b : block), get identity b = b

-- Ancestor as Tree.tla defines it, the reflexive-transitive closure of a function: laws that hold
-- for every function m on a finite set (PORTING_NOTES.md; proved for the executable maps in
-- Support.lean). The closure is not first-order definable from m, so these are the laws that the
-- solver sees in place of the definition.
-- ancestors[i] = Extend(ancestors[i-1]): b is an ancestor of c iff b = c or b is an ancestor
-- of m[c].
assumption [Ancestor_unfold] ∀ (m : parentMap) (b c : block),
  AncestorOf m b c ↔ b = c ∨ AncestorOf m b (get m c)
-- A block that is its own parent has itself as its only ancestor.
assumption [Ancestor_root] ∀ (m : parentMap) (b c : block),
  get m c = c → (AncestorOf m b c ↔ b = c)
assumption [Ancestor_trans] ∀ (m : parentMap) (a b c : block),
  AncestorOf m a b → AncestorOf m b c → AncestorOf m a c
-- [m EXCEPT ![b] = p] leaves the ancestors of c unchanged when b is not one of them.
assumption [Ancestor_set_other] ∀ (m : parentMap) (b p x c : block),
  ¬ AncestorOf m b c → (AncestorOf (set m b p) x c ↔ AncestorOf m x c)
-- If b is its own parent in m, the ancestors of c in [m EXCEPT ![b] = p] are its ancestors in m,
-- and, when b is one of them, the ancestors of p in [m EXCEPT ![b] = p].
assumption [Ancestor_set_root] ∀ (m : parentMap) (b p x c : block),
  get m b = b → (AncestorOf (set m b p) x c ↔
    AncestorOf m x c ∨ (AncestorOf m b c ∧ AncestorOf (set m b p) x p))

-- Ancestor(b, c), evaluated in the current state.
ghost relation Ancestor (b c : block) := AncestorOf parent b c

-- Proposed(b) == /\ b \in Blocks
--                /\ round[b] /= -1
ghost relation Proposed (b : block) := round b ≠ -1

-- Confirmed(b) == /\ Proposed(b)
--                 /\ votes[b] \in Quorums
-- votes[b] \subseteq Nodes, so by upward closure votes[b] \in Quorums holds exactly when
-- some Q \in Quorums is a subset of votes[b].
ghost relation Confirmed (b : block) := Proposed b ∧ ∃ (Q : quorum), ∀ n, n ∈ Q → votes b n

-- Init == /\ lock = [n \in Nodes |-> gen]
--         /\ max = [n \in Nodes |-> 0]
--         /\ round = [[b \in Blocks |-> -1] EXCEPT ![gen]=0]
--         /\ parent = [b \in Blocks |-> b]
--         /\ votes = [[b \in Blocks |-> {}] EXCEPT ![gen]=Nodes]
after_init {
  lock N := gen
  max N := (0 : Int)
  round B := if B = gen then (0 : Int) else (-1 : Int)
  parent := identity
  votes B N := if B = gen then true else false
}

-- propose(b,p,r) == /\ round' = [round EXCEPT ![b] = r]
--                   /\ parent' = [parent EXCEPT ![b] = p]
--
-- Propose(b,p,r) == /\ b \in Blocks
--                   /\ ~ Proposed(b)
--                   /\ Confirmed(p)
--                   /\ r > round[p]
--                   /\ propose(b,p,r)
--                   /\ UNCHANGED <<lock, max, votes>>
-- `\E r \in Rounds` of Next is a choice in the action, `r \in Rounds` written out.
action Propose (b p : block) {
  require ¬ Proposed b
  require Confirmed p
  let r : Int :| (r ≥ 0 ∨ r = -1) ∧ r > round p
  round b := r
  parent := set parent b p
}

-- vote(n,b) == /\ max' = [max EXCEPT ![n] = round[b]]
--              /\ votes' = [votes EXCEPT ![b] = votes[b]\cup {n}]
--              /\ IF round[parent[parent[b]]] > round[lock[n]]
--                     THEN lock' = [lock EXCEPT ![n] = parent[parent[b]]]
--                 ELSE lock' = lock
--
-- Vote(n,b) == /\ Proposed(b)
--              /\ n \in Nodes
--              /\ \/ n \notin CNodes
--                 \/ /\ round[b] > max[n]
--                    /\ round[lock[n]] <= round[parent[b]]
--              /\ vote(n,b)
--              /\ UNCHANGED <<round, parent>>
-- Every read is of the old state: `lock n` is read before it is written.
action Vote (n : node) (b : block) {
  require Proposed b
  require ¬ CNodes n ∨ (round b > max n ∧ round (lock n) ≤ round (get parent b))
  if round (get parent (get parent b)) > round (lock n) then
    lock n := get parent (get parent b)
  max n := round b
  votes b n := true
}

-- Next == \/ \E b,p \in Blocks: \E r \in Rounds: Propose(b,p,r)
--         \/ \E b \in Blocks: \E n \in Nodes: Vote(n,b)

-- chain(b,c) == /\ parent[parent[c]] = b
--               /\ round[c] <= round[parent[c]] + 1
--               /\ round[parent[c]] <= round[b] + 1
ghost relation chain (b c : block) :=
  get parent (get parent c) = b ∧ round c ≤ round (get parent c) + 1 ∧
    round (get parent c) ≤ round b + 1

-- Committed(b) == \E c \in Blocks:
--                /\ chain(b,c)
--                /\ Confirmed(c)
ghost relation Committed (b : block) := ∃ c, chain b c ∧ Confirmed c

-- cc(b,c) == /\ Committed(b)
--            /\ Confirmed(c)
--            /\ round[b] <= round[c]
ghost relation cc (b c : block) := Committed b ∧ Confirmed c ∧ round b ≤ round c

-- Correct ==  \A b, c \in Blocks:
--                cc(b,c)
--                => Ancestor(b,c)
safety [Correct] ∀ (b c : block), cc b c → Ancestor b c

-- Safe == \A b,c \in Blocks: Committed(b) /\ Committed(c)
--                         => Ancestor(c,b) \/ Ancestor(b,c)
safety [Safe] ∀ (b c : block), Committed b ∧ Committed c → Ancestor c b ∨ Ancestor b c

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end HotStuffConcrete
