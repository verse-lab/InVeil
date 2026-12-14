---------------------- MODULE MC_Tendermint_1round_safety ----------------------
(* Written for the InVeil port; not part of the upstream benchmark, which has no
   TLC configuration. The wrapper only adds a BFS depth bound for smoke runs:
   with MaxDepth = d, TLC keeps the states reachable in at most d steps (d = 0
   gives the initial states). The cfgs set MaxDepth = 1000, far above the depth
   at which every instance here closes, so their searches are unbounded. *)
EXTENDS Tendermint_1round_safety, TLC

CONSTANT MaxDepth

DepthBound == TLCGet("level") <= MaxDepth
================================================================================
