VARIABLE prev
HistoryInit == Init /\ prev = vars
HistoryNext == Next /\ prev' = vars
HistoryVars == <<vars, prev>>
HistorySpec == HistoryInit /\ [][HistoryNext]_HistoryVars
