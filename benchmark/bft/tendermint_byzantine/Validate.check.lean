-- Veil counterpart of the TLC run reference/tlc/MC_n2f0r1.cfg (instance.toml): Validators =
-- {v1, v2} as node 0..1, Faulty = {}, ByzQuorum = the sets of both validators, WeakQuorum = the
-- sets of at least one, Values = {x, y}, both valid (values 0 and 1, nil = value 2), MaxRound = 1
-- (rnd 0..2, roundOf i = i - 1), Proposer = <<v1, v2>>. No deadlock check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/tendermint_byzantine/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
#model_check { node := Fin 2, value := Fin 3, rnd := Fin 3, byzQ := ByzQuorum2, weakQ := WeakQuorum2 } { n2f0r1Theory with }
