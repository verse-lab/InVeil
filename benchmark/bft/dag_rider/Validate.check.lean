-- Veil counterpart of the TLC run reference/tlc/MC_n4w1b1_nobcast.cfg (instance.toml): ProcessorSet =
-- {p1, ..., p4} as proc 0..3 (f = 1), NumWaves = 1 (rounds 0..4 as rnd 0..4), BlockSet = {b1} as
-- block 0 ("Nil" block 1, "Empty" block 2), ChooseLeader(1) = p2 (proc 1); vertices are Support's
-- ladder `Vx 4 1 1`. No deadlock check, as in the cfg.
-- FaultyBcastTn takes no candidate (Support's `noByzantineVertex`), so it never fires here, and the
-- TLC run leaves it out (MCByzVertices <- MCNoByzVertices); faulty processes still fail, receive and
-- add vertices. ProposeTn is always enabled, so neither search closes: both are bounded by depth.
-- With one wave no process decides: this profile does not reach the commit step (PORTING_NOTES.md,
-- "TLC and Veil"; the two-wave instance does not elaborate within 2000000 heartbeats).
-- Run `inveil validate-protocol benchmark/bft/dag_rider/inference.json --allow-partial`.
-- The set choices take Support's `PartialCandidates`, so the extraction is partial. See PORTING_NOTES.md.
#refinement_partial_executable
#model_check { proc := Fin 4, procSet := OrdList (Fin 4), rnd := Fin 5, wave := Fin 1, block := Fin 3, vertex := VxN4W1B1, vset := OrdList VxN4W1B1, bseq := List (Fin 3), wseq := List (Fin 1) } { n4w1b1Theory with } (maxDepth := 5)
