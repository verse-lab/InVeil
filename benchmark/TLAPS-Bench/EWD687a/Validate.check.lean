-- Three processes, the leader 0, and the edges 0 → 1, 0 → 2 and 1 → 2
-- (TLC: Procs = {"a", "b", "c"}, Leader = "a", the same edges). Message and
-- acknowledgement counters grow without bound, so the search stops at depth 12.
#model_check { proc := Fin 3 } { configuredTheory with } (maxDepth := 12)
