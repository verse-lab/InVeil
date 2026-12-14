#check inveilSeedApplied
open SlateExecution in
#model_check { writer := Writers 2, gcol := Fin 1, value := Values 0, manifestMap := SparseMaps.ManifestMap, walMap := WalStorage 0, snapshotMap := SnapshotMap 0, valueSeq := ValueSeq 0, historySeq := HistorySeq 0 } { configuredTheory 2 0 with }
