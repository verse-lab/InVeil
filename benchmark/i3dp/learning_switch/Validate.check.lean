-- Veil counterpart of the TLC instance reference/tlc/MC_n2.cfg (MaxDepth = 1000 leaves that
-- search unbounded): Node = {n1, n2} as node 0 and 1. The upstream cfg's SYMMETRY and
-- StateConstraint are not used; this instance closes without them.
-- Run `inveil validate-protocol benchmark/i3dp/learning_switch/inference.json`.
-- TLC's per-depth counts for the same instance: reference/tlc/levels.sh n2 13.
#model_check { node := Fin 2 }
