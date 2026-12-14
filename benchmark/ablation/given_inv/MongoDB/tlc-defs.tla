\* The theorem's hypothesis []SingleWritePerKey in a form TLC searches: the behaviours of Spec /\ []SingleWritePerKey (a stutter keeps ops).
InVeil_Spec == Init /\ SingleWritePerKey /\ [][Next /\ SingleWritePerKey']_vars
