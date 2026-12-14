-- The instance of instance.toml: n = 2 validators (node 0..1), f = 0, no Byzantine validator, one
-- payload, rounds 0..3, four slots (slot k at round k, led by validator k mod 2); blocks are
-- Support's ladder `Bk 2 1 3`. Every choice has a complete candidate list (Support) and the search
-- closes. Slots are committed here, so both goals are exercised. CreateByzantine never
-- fires (f = 0 forces byz = ∅), and validate-protocol reports it as a dead action. The n = 4
-- instance n4r0Theory, where every action fires but nothing is decided, is run separately
-- (PORTING_NOTES.md, "Finite instances").
-- Run `inveil validate-protocol benchmark/bft/mysticeti/inference.json`.
#model_check { node := Fin 2, nset := OrdList (Fin 2), rnd := Fin 4, slot := Fin 4, payload := Fin 1, block := BkN2R3, bset := OrdList BkN2R3 } { n2r3Theory with }
