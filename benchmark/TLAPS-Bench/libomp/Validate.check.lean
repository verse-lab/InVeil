-- Matches tlc.cfg and instance.toml: threads 0 and 1, tasks k1 and k2,
-- one barrier round and Nil distinct from the numeric slots 0 and 1.
#model_check { configuredSorts (Fin 2) (Fin 2) with }
  { configuredTheory with maxBarriers := 1 }
