-- The same two-server instance as instance.toml and tlc.cfg.
set_option veil.violationIsError false in
#model_check { ZooKeeperExecution.configuredSorts with }
  { ZooKeeperExecution.configuredTheory with RequestValue := 1 }
  (maxDepth := 17) (parallelCfg := some { numSubTasks := 4 })
