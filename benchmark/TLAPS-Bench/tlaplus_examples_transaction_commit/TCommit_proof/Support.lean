def configuredTheory {n : Nat} : Theory (Fin n) rmStateT_IndT := { rmMember := fun _ => true }
