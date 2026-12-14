-- The instance of instance.toml (the universe of reference/mypyvy/instance_n3v2r3.pyv):
-- node 0..2, quorums the three pairs of nodes (MinQuorum (Fin 3)), value 0..1, round 0..2 with
-- none = round 0 and le the order of Fin 3.
-- Run `inveil validate-protocol benchmark/i3dp/paxos_epr/inference.json`.
#model_check { node := Fin 3, value := Fin 2, quorum := MinQuorum (Fin 3), round := Fin 3 } { n3v2r3Theory with }
