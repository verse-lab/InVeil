-- Veil counterpart of the TLC instance reference/tlc/MC_p2b5r4.cfg (MaxDepth = 1000 leaves that
-- search unbounded): Blocks = {b1, ..., b5} as block 0..4, gen = block 0; CNodes = {n1} and
-- FNodes = {n2} as node 0 and 1 (cnodes1); Quorums = the sets of nodes containing n1 ({n1} and
-- {n1, n2}, CQuorum); the values of `parent` are vectors of five blocks (ParentMap5), with
-- `AncestorOf` their reflexive-transitive closure (Support's `ancestorOf`); Rounds = -1..4
-- (TLC's Rounds <- MCRounds; Support's roundsWindow).
-- Run `inveil validate-protocol benchmark/bft/hotstuff/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
-- Support gives the round choice of Propose a partial candidate list (`PartialCandidates`), which
-- only Veil's partial extraction takes: build the executable model with it before the search.
#refinement_partial_executable
#model_check { block := Fin 5, node := Fin 2, quorum := CQuorum, parentMap := ParentMap5 } p2b5r4Theory
