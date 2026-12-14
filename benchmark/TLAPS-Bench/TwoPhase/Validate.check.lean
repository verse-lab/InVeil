-- Three resource managers, as the original package: `TCConsistent` needs two, and a third lets the
-- transaction manager wait for one while another has already prepared.
#model_check { rm := Fin 3 } { configuredTheory (n := 3) with }
