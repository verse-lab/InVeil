-- The original package's notify instance: seven threads (0 main, 1-3 workers, 4 writer, 5 reader,
-- 6 cleaner), capacity 1, no spurious wake-ups. `WorkerPutReturn` first fires near depth 36 (three
-- workers are needed); the coverage rule (every action, then three more levels) asks for 40.
#model_check { thread := Fin 7, threadSet := OrdList (Fin 7) } { notifyTheory with } (maxDepth := 40)
