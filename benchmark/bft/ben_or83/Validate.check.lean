-- Veil counterpart of the TLC run reference/tlc/MC_n3t0f0.cfg (instance.toml):
-- N = 3, T = 0, F = 0, CORRECT = {r0, r1, r2} as replica 0..2, FAULTY = {},
-- ROUNDS = 1..2 as roundIdx 0..1 (roundOf i = i + 1), values 0, 1 and
-- NO_DECISION = -1 as val 0, 1, 2. No deadlock check, as in the cfg.
-- Run `inveil validate-protocol benchmark/bft/ben_or83/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
#model_check { replica := Fin 3, replicaSet := OrdList (Fin 3), val := Fin 3, roundIdx := Fin 2 } { n3t0f0Theory with }
