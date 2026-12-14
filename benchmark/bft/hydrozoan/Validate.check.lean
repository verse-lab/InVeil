-- The instance of instance.toml: n = 2 replicas (node 0..1), f = c = k = 0, two views, one tag,
-- rounds 0..4, five slots (slot k at round k, led by replica k mod 2); blocks are Support's
-- ladder `Bk 2 1 4`. Every choice has a complete candidate list (Support) and the search closes.
-- Slots are committed here (fast, slow and through an anchor), so both goals are exercised.
-- CreateByzantine never fires (f = 0 forces byz = ∅), and validate-protocol reports it as a dead
-- action; the n = 4 instance n4r0Theory, where every action fires, is run separately
-- (PORTING_NOTES.md, "Finite instances").
-- Run `inveil validate-protocol benchmark/bft/hydrozoan/inference.json`.
#model_check { node := Fin 2, nset := OrdList (Fin 2), viewer := Fin 2, rnd := Fin 5, slot := Fin 5, tag := Fin 1, block := BkN2R4, bset := OrdList BkN2R4 } { n2r4Theory with }
