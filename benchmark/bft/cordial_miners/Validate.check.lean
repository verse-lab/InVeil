-- Veil counterpart of the TLC run reference/tlc/MC_n2.cfg (instance.toml): Proc = 1..2 as proc 0..1
-- (f = 0), w = 1 (rounds 0..5 as rnd 0..5), Blocks = {"Empty", "b1"} as blocks 1 and 0,
-- ChooseLeader(1) = 2 (proc 1); VertexSet is the cfg's MCVertexSet, Support's `Vx 2 1`. No deadlock
-- check, as in the cfg. Both searches close (TLC: 13,848 distinct states, depth 41); both correct
-- processes decide wave 1 (PORTING_NOTES.md, "Decisions").
-- Run `inveil validate-protocol benchmark/bft/cordial_miners/inference.json`.
#model_check { proc := Fin 2, procSet := OrdList (Fin 2), rnd := Fin 6, wave := Fin 1, block := Fin 2, vertex := VxN2W1, vset := OrdList VxN2W1, wseq := List (Fin 1) } { n2w1Theory with } (maxDepth := 45)
