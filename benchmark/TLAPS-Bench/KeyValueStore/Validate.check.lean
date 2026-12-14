-- Two keys, two values and two transactions, as the original package (TLC: Key, Val and TxId of
-- two model values each). A missing value is the flag `NoVal`; `noVal` is only the placeholder the
-- value field holds under it, so `value` is exactly `Val`.
#model_check { key := Fin 2, value := Fin 2, txId := Fin 2 } { configuredTheory with }
