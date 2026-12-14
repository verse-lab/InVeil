-- Veil counterpart of the TLC run reference/tlc/MC_n1r1.cfg (instance.toml): Validators = {v1}
-- as node 0, f = 0, Faulty = {}, Values = {x, y}, both valid (values 0 and 1, nil = value 2),
-- MaxRound = 1 (rnd 0..2, roundOf i = i - 1), Proposer = v1, Delta = 1, GST = 1, T0Propose = 2,
-- T0Prevote = T0Precommit = 1, TDelta = 1. No deadlock check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/tendermint_partialsync/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
#model_check { node := Fin 1, nodeSet := OrdList (Fin 1), value := Fin 3, rnd := Fin 3 } { n1r1Theory with }
