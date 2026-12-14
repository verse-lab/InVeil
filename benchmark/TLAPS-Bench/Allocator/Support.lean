abbrev ConfiguredTheory := Theory (Fin 2) (Fin 2)

def configuredTheory : ConfiguredTheory where
  Client := fun _ => true
  Resource := fun _ => true
