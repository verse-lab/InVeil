-- Veil counterpart of the TLC run reference/tlc/MC_n3v2.cfg (instance.toml), which is
-- reference/consensus_forall.cfg without its SYMMETRY: Node = {n1, n2, n3} as node 0..2,
-- Value = {v1, v2} as value 0..1, Quorum = {{n1,n2},{n1,n3},{n2,n3}} as MinQuorum (Fin 3).
-- TLC checks deadlock and finds none (SendRequestVote is always enabled); Veil has no
-- `termination` clause.
-- Run `inveil validate-protocol benchmark/i3dp/consensus_forall/inference.json`.
#model_check { node := Fin 3, value := Fin 2, quorum := MinQuorum (Fin 3) } { n3v2Theory with }
