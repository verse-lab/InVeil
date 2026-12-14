set_option veil.violationIsError false in
#model_check {} { startFromSyncSeed := false } (maxDepth := 24) (parallelCfg := some { numSubTasks := 4 })
