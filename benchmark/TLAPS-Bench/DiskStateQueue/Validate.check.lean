-- The original package's instance, upstream's MCDiskStateQueueWorkload.cfg without its load
-- constraint: five threads (0 main, 1 worker, 2 writer, 3 reader, 4 cleaner), capacity 1, no
-- spurious wake-ups, the empty restored queue, depth 70. Thread sets are stored in canonical order.
#model_check { thread := Fin 5, threadSet := OrdList (Fin 5) } { configuredTheory with } (maxDepth := 70)
