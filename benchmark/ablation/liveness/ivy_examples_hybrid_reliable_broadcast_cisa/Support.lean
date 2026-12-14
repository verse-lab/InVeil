-- Node 0 is correct. Nodes 1 through 4 each have a distinct fault.
def configuredTheory : Theory (Fin 5) (Fin 1) (Fin 1) where
  nodeCount := 5
  nodeIndex := Fin.val
  memberA n _ := n = 0
  memberB n _ := n = 0
  faultA n := n = 1
  faultC n := n = 2
  faultS n := n = 3
  faultI n := n = 4
  rcvInit _ := True

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 5) (Fin 1) (Fin 1)) (Fin 5) (Fin 1) (Fin 1)
      configuredTheory := by
  decide


-- The closed liveness instance exercises two correct nodes and both
-- directions of message delivery.
def livenessTheory : Theory (Fin 2) (Fin 1) (Fin 1) where
  nodeCount := 2
  nodeIndex := Fin.val
  memberA _ _ := True
  memberB _ _ := True
  faultA _ := False
  faultC _ := False
  faultS _ := False
  faultI _ := False
  rcvInit _ := True

theorem livenessAssumptions :
    Assumptions (ρ := Theory (Fin 2) (Fin 1) (Fin 1)) (Fin 2) (Fin 1) (Fin 1)
      livenessTheory := by
  decide
