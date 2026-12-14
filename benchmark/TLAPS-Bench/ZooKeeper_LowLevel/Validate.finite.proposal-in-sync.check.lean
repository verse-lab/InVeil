set_option veil.violationIsError false in
#model_check {} { startFromSyncSeed := true } (maxDepth := 8) (parallelCfg := some { numSubTasks := 4 })
