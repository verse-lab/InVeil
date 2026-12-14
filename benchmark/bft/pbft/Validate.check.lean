-- Veil counterpart of the TLC run reference/tlc/MC_n1b0t2c1.cfg (instance.toml): R = {0} (N = 1, F = 0),
-- ByzR = {}, Checkpoints = {1}, Tstamps = 1..2 as num 1..2, Views = 0..1 as vw 0..1 (MC_pbft.tla's
-- ViewBound is the range of vw). No deadlock check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/pbft/inference.json`.
-- The choices over sets of records take Support's `PartialCandidates`, so the extraction is partial.
-- See PORTING_NOTES.md for the state mapping, the TLC comparison, and why some actions cannot fire here.
#refinement_partial_executable
#model_check { replica := Fin 1, replicaSet := OrdList (Fin 1), num := Fin 3, vw := Fin 2, ckMsg := CkN1, ckSet := OrdList CkN1, prf := PrfN1, prfSet := OrdList PrfN1, vcMsg := VCN1, vcSet := OrdList VCN1, ppMsg := PPN1, ppSet := OrdList PPN1, nvMsg := NVN1, nvSet := OrdList NVN1 } { n1b0t2c1Theory with }
