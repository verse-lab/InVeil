------------------------------ MODULE MC_hotstuff ------------------------------
(* Written for the InVeil port; not part of the upstream model, which ships no
   TLC configuration here. It gives TLC finite stand-ins for the definitions it
   cannot enumerate, and a BFS depth bound for smoke runs:

   - MCRounds replaces Rounds == Nat \cup {-1} (cfg: Rounds <- MCRounds). This
     truncates the rounds a block can be proposed with to -1..MaxRound.
   - MCQuorums gives the constant Quorums: the sets of at least QuorumSize
     nodes, of which at least QuorumCorrect are correct.
   - MCAncestor replaces Ancestor (cfg: Ancestor <- MCAncestor), bounding the
     \E i \in Nat of Tree.tla by Cardinality(Blocks). This is exact for every
     parent function: ancestors[i] grows with i, and <<b, c>> is in some
     ancestors[i] exactly when b is reached from c in at most i parent steps;
     the walk c, parent[c], parent[parent[c]], ... reaches each block it
     reaches within Cardinality(Blocks) - 1 steps, before it repeats a block.
   - DepthBound keeps the states at most MaxDepth steps from an initial state;
     the cfgs set MaxDepth far above the depth at which their search closes. *)
EXTENDS hotstuff, TLC

CONSTANT MaxRound, QuorumSize, QuorumCorrect, MaxDepth

MCRounds == -1..MaxRound
MCQuorums == {Q \in SUBSET Nodes : Cardinality(Q) >= QuorumSize /\ Cardinality(Q \cap CNodes) >= QuorumCorrect}
MCAncestor(b, c) == \E i \in 0..Cardinality(Blocks) : <<b, c>> \in ancestors[i]
DepthBound == TLCGet("level") <= MaxDepth
================================================================================
