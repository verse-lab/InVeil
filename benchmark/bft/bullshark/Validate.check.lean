-- Veil counterpart of the TLC run reference/tlc/MC_n2w2b1_free.cfg (instance.toml): ProcessorSet =
-- {p1, p2} as proc 0..1 (f = 0), NumWaves = 2 (rounds 0..4 as rnd 0..4), BlockSet = {b1} as
-- block 0 ("Nil" block 1, "Empty" block 2), ChooseLeader(1) = p2 (proc 1), ChooseLeader(2) = p1
-- (proc 0); vertices are Support's ladder `Vx 2 1 2`. No deadlock check, as in the cfg.
-- A correct process decides wave 1 within the bound (TLC: MC_n2w2b1_commit, depth 11), so the search covers the
-- commit step and the leader goals after it. With f = 0 no process fails, and FaultyBcastTn takes no
-- candidate (Support's `noByzantineVertex`): ProcessFailureTn and FaultyBcastTn never fire here, and
-- validate-protocol reports both as dead actions (PORTING_NOTES.md, "Validation profile").
-- ProposeTn is always enabled, so neither search closes: both are bounded by depth.
-- Run `inveil validate-protocol benchmark/bft/bullshark/inference.json --allow-partial`.
-- The set choices take Support's `PartialCandidates`, so the extraction is partial. See PORTING_NOTES.md.
#refinement_partial_executable
#model_check { proc := Fin 2, procSet := OrdList (Fin 2), rnd := Fin 5, wave := Fin 2, block := Fin 3, vertex := VxN2W2B1, vset := OrdList VxN2W2B1, bseq := List (Fin 3), wseq := List (Fin 2) } { n2w2b1Theory with } (maxDepth := 14)
