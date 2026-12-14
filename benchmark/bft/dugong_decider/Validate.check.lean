-- The instance of instance.toml: Nemo-Nemo, n = 3 validators (node 0..2), c = 1, f = 0, no validator
-- outside the honest set, q = 2; wave 2, a vote is its certificate, commit 2, skip 3, link 1; two
-- observers, one payload, rounds 0..1, two leaders per round (slots 0..3); blocks are Support's
-- ladder `Bk 3 1 1`. Every choice has a complete candidate list (Support) and the search closes.
-- CreateByzantine never fires (f = 0 forces byz = ∅), and validate-protocol reports it as a dead
-- action (PORTING_NOTES.md, "Finite instances").
-- Run `inveil validate-protocol benchmark/bft/dugong_decider/inference.json`.
#model_check { node := Fin 3, nset := OrdList (Fin 3), rnd := Fin 2, slot := Fin 4, payload := Fin 1, block := BkN3R1, bset := OrdList BkN3R1, obs := Fin 2 } { nemoN3Theory with }
