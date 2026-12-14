-- Veil counterpart of the TLC run reference/tlc/MC_n4f2v1r0c.cfg (instance.toml):
-- N = 4, T = 1, Corr = {c0, c1} as proc 0, 1, Faulty = {f2, f3} as proc 2, 3,
-- ValidValues = {v0}, InvalidValues = {}, MaxRound = 0, Proposer = <<c0>>; values v0 and
-- NilValue as value 0 and 1, RoundsOrNil = -1..0 as rnd 0..1 (roundOf i = i - 1). No deadlock
-- check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/tendermint_accountability/inference.json`.
-- See PORTING_NOTES.md for the state mapping, why this instance and the TLC comparison.
-- The subset picks take Support's `PartialCandidates`, so the extraction is partial.
#refinement_partial_executable
#model_check { proc := Fin 4, procSet := OrdList (Fin 4), value := Fin 2, rnd := Fin 2, propMsg := PropMsg422, propMsgSet := OrdList PropMsg422, preMsg := PreMsg422, preMsgSet := OrdList PreMsg422 } { n4f2v1r0cTheory with }
