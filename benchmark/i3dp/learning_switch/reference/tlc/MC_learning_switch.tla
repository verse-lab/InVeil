------------------------- MODULE MC_learning_switch -------------------------
(* Written for the InVeil port; not part of the upstream model. A TLC harness
   for ../learning_switch.tla without the upstream cfg's instance reductions:
   no SYMMETRY (raw state counts) and no StateConstraint (the two-node
   instance closes without it). DepthBound keeps the states at most MaxDepth
   steps from an initial state; levels.sh uses it for per-depth counts, and
   the cfgs set MaxDepth far above the depth at which the search closes. *)
EXTENDS learning_switch, TLC

CONSTANT MaxDepth

DepthBound == TLCGet("level") <= MaxDepth
================================================================================
