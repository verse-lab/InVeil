-- The same three-server OrderedNoDup instance as instance.toml and tlc.cfg.
set_option veil.violationIsError false in
#model_check { configuredSorts (Fin 3) with } { configuredTheory with } (maxDepth := 5)
