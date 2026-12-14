-- Two distinct nodes are needed for Coherence.
set_option veil.violationIsError false in
#model_check { node := Fin 2 } { ptrNone := 0 }
