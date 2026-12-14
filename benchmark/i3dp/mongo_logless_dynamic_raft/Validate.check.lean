-- Veil counterpart of the TLC run reference/tlc/MC_n3t2v2.cfg (instance.toml):
-- Server = {n1, n2, n3} as node 0..2, configurations as OrdList (Fin 3),
-- InitTerm = 0, MaxTerm = 2, MaxConfigVersion = 2 (the state_constraint
-- StateConstraint). No SYMMETRY and no deadlock check, as in that cfg.
-- Run `inveil validate-protocol benchmark/i3dp/mongo_logless_dynamic_raft/inference.json`.
-- See the porting notes for the state mapping and the TLC comparison.
#model_check { configuredSorts (Fin 3) with } { n3t2v2Theory with }
