-- Two keys and shards, one router and one transaction, as in TLC.
#model_check { configuredSorts (Fin 2) (Fin 1) (Fin 1) (Fin 2) with }
  { configuredTheory (Fin 1) with } (maxDepth := 16)
