-- Veil counterpart of the TLC instance reference/tlc/MC_N4T1F1.cfg (MaxDepth = 1000 leaves that
-- search unbounded): N = 4, T = 1, F = 1. The sorts are the enumerations `loc` (Locs) and
-- `value` (Values). Run `inveil validate-protocol benchmark/bft/tendermint_1round/inference.json`.
-- See PORTING_NOTES.md for the state mapping and the TLC comparison.
#model_check {} { N := 4, T := 1, F := 1 }
