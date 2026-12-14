-- The original package's spurious instance, upstream's TwoWorkersSpurious.cfg: six threads (0 main,
-- 1-2 workers, 3 writer, 4 reader, 5 cleaner), capacity 1, spurious wake-ups.
#model_check { thread := Fin 6, threadSet := OrdList (Fin 6) } { spuriousTheory with } (maxDepth := 12)
