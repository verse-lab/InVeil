abbrev ConfiguredTheory :=
  Theory (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 64) resourceState_IndT vote_IndT

private def voteIndex : vote_IndT → Nat
  | .NoVote => 0
  | .Prepared => 1
  | .Aborted => 2

private def encodePromise (a : Fin 2) (v : vote_IndT) : Nat :=
  3 * a.val + voteIndex v

private def configContains (s : Fin 64) (a : Fin 2) (v : vote_IndT) : Bool :=
  s.val.testBit (encodePromise a v)

private def configInsert (s : Fin 64) (a : Fin 2) (v : vote_IndT) : Fin 64 :=
  Fin.ofNat 64 (s.val ||| (1 <<< encodePromise a v))

private def configChoice (s : Fin 64) : vote_IndT :=
  if configContains s 0 .NoVote || configContains s 1 .NoVote then .NoVote
  else if configContains s 0 .Prepared || configContains s 1 .Prepared then .Prepared
  else .Aborted

def configuredTheory : ConfiguredTheory where
  number b := b.val
  zeroBallot := 0
  inRM _ := true
  inAcceptor _ := true
  inMajority _ := true
  member _ _ := true
  containsPromise := configContains
  emptyPromises := 0
  insertPromise := configInsert
  choosePromiseValue _ _ _ := configChoice

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 64)
      resourceState_IndT vote_IndT configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide
