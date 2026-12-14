------------------------- MODULE MC_learning_switch_i4 -------------------------
(* Written for the InVeil port; not part of the upstream model. It extends the
   source unchanged and adds a BFS depth bound for the per-depth state counts:
   DepthBound keeps the states at most MaxDepth steps from an initial state
   (TLCGet("level") is 0 at the initial states: with MaxDepth = 0 TLC counts
   the initial states only). The cfgs set MaxDepth far above the depth at
   which their search closes. *)
EXTENDS learning_switch_i4, Naturals, TLC

CONSTANT MaxDepth

DepthBound == TLCGet("level") <= MaxDepth
================================================================================
