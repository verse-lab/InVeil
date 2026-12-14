instance (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

private def threadSetOf (members : List (Fin n)) : OrdList (Fin n) :=
  members.foldl (fun set thread => FinSet.insert thread set) FinSet.empty

abbrev QueueTheory (n : Nat) [Inhabited (Fin n)] :=
  Theory (Fin n) (OrdList (Fin n)) monitorT_IndT pcT_IndT opT_IndT kindT_IndT stageT_IndT enqT_IndT deqT_IndT
    suspT_IndT finT_IndT ckptT_IndT writerStepT_IndT readerStepT_IndT putT_IndT retT_IndT

abbrev QueueAssumptions (n : Nat) [Inhabited (Fin n)] (th : QueueTheory n) : Prop :=
  Assumptions (ρ := QueueTheory n) (Fin n) (OrdList (Fin n))
    monitorT_IndT pcT_IndT opT_IndT kindT_IndT stageT_IndT enqT_IndT deqT_IndT
    suspT_IndT finT_IndT ckptT_IndT writerStepT_IndT readerStepT_IndT putT_IndT retT_IndT th

def configuredTheory : QueueTheory 5 := {
  threadSize := 5,
  threadIdx := fun t => (t.val : Int),
  spuriousWakeups := false,
  workers := threadSetOf [1],
  capacity := 1,
  mainT := 0,
  writerT := 2,
  readerT := 3,
  cleanerT := 4,
  rqEnq := 0,
  rqDeq := 0,
  rqLo := 1,
  rqHi := 0
}

theorem configuredAssumptions : QueueAssumptions 5 configuredTheory := by
  let laws : TLA.LawfulFinSet (Fin 5) (OrdList (Fin 5)) := TLA.FinSet.ofLawfulTSet_lawful
  exact ⟨by decide, by decide, laws.mem_empty, laws.mem_insert,
    laws.mem_remove, laws.ext, laws.card_empty,
    laws.card_insert, laws.card_nonneg,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (QueueAssumptions 5 configuredTheory) :=
  ⟨configuredAssumptions⟩

def notifyTheory : QueueTheory 7 := {
  threadSize := 7,
  threadIdx := fun t => (t.val : Int),
  spuriousWakeups := false,
  workers := threadSetOf [1, 2, 3],
  capacity := 1,
  mainT := 0,
  writerT := 4,
  readerT := 5,
  cleanerT := 6,
  rqEnq := 0,
  rqDeq := 0,
  rqLo := 1,
  rqHi := 0
}

theorem notifyAssumptions : QueueAssumptions 7 notifyTheory := by
  let laws : TLA.LawfulFinSet (Fin 7) (OrdList (Fin 7)) := TLA.FinSet.ofLawfulTSet_lawful
  exact ⟨by decide, by decide, laws.mem_empty, laws.mem_insert,
    laws.mem_remove, laws.ext, laws.card_empty,
    laws.card_insert, laws.card_nonneg,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (QueueAssumptions 7 notifyTheory) :=
  ⟨notifyAssumptions⟩

def spuriousTheory : QueueTheory 6 := {
  threadSize := 6,
  threadIdx := fun t => (t.val : Int),
  spuriousWakeups := true,
  workers := threadSetOf [1, 2],
  capacity := 1,
  mainT := 0,
  writerT := 3,
  readerT := 4,
  cleanerT := 5,
  rqEnq := 0,
  rqDeq := 0,
  rqLo := 1,
  rqHi := 0
}

theorem spuriousAssumptions : QueueAssumptions 6 spuriousTheory := by
  let laws : TLA.LawfulFinSet (Fin 6) (OrdList (Fin 6)) := TLA.FinSet.ofLawfulTSet_lawful
  exact ⟨by decide, by decide, laws.mem_empty, laws.mem_insert,
    laws.mem_remove, laws.ext, laws.card_empty,
    laws.card_insert, laws.card_nonneg,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (QueueAssumptions 6 spuriousTheory) :=
  ⟨spuriousAssumptions⟩
