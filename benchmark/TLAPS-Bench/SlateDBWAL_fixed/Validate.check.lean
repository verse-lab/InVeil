open SlateExecution in
#model_check { writer := Writers 1, gcol := Fin 1, value := Values 1, manifestMap := SparseMaps.ManifestMap, walMap := WalStorage 1, snapshotMap := SnapshotMap 1, valueSeq := ValueSeq 1, historySeq := HistorySeq 1 } { configuredTheory 1 1 with } (maxDepth := 18)
