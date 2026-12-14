-- Veil counterpart of the TLC run reference/tlc/MC_n4fd1v1.cfg (instance.toml): RM = {0, 1, 2, 3}
-- as nodes 0..3 (N = 4, F = 1, M = 3), RMFault = RMDead = {1}, MaxView = 1 (vw 0..1). The
-- constraint MaxViewConstraint is the range of vw. No deadlock check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/dbft/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
#model_check { node := Fin 4, nodeSet := OrdList (Fin 4), vw := Fin 2 } { n4fd1v1Theory with }
