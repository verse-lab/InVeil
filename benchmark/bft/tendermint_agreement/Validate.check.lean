-- Veil counterpart of the TLC run reference/tlc/MC_n4f0r0c.cfg (instance.toml):
-- N = 4, T = 1, Corr = {c0, c1, c2, c3} as proc 0..3, Faulty = {},
-- ValidValues = {v0, v1}, InvalidValues = {}, MaxRound = 0, Proposer = <<c0>>; values v0, v1 and
-- NilValue as value 0, 1 and 2, RoundsOrNil = -1..0 as rnd 0..1 (roundOf i = i - 1). No deadlock
-- check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/tendermint_agreement/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
-- The subset picks take Support's `PartialCandidates`, so the extraction is partial.
#refinement_partial_executable
#model_check { proc := Fin 4, procSet := OrdList (Fin 4), value := Fin 3, rnd := Fin 2, propMsg := PropMsg432, propMsgSet := OrdList PropMsg432, preMsg := PreMsg432, preMsgSet := OrdList PreMsg432 } { n4f0r0Theory with }
