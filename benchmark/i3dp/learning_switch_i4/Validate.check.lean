-- Veil counterpart of the TLC instance reference/tlc/MC_n4p2.cfg (MaxDepth = 1000 leaves that
-- search unbounded): Node = {n1, n2, n3, n4} as node 0..3, Packet = {p1, p2} as packet 0..1; no
-- SYMMETRY on either side. The model has no theory.
-- Run `inveil validate-protocol benchmark/i3dp/learning_switch_i4/inference.json`.
#model_check { packet := Fin 2, node := Fin 4 }
