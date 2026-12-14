-- Two peers, as in TLC, with message sequences interpreted by `TLA.listSeq`.
#model_check { configuredSorts (Fin 2) with } { configuredTheory with } (maxDepth := 14)
