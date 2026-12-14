import VeilRefinement.Frontend

/-! The Lock model with the history and post-stuttering variables in
    `LockHSModel.tla`. -/
veil module LocksAuxiliaryVarsLockHS

enum proc = {Proc1, Proc2}
enum pcT = {PcL0, PcL1, PcCs, PcL2}
enum rankT = {Top, Two, One}

function pc : proc → pcT
individual lock : Int
individual hTurn : proc
individual rank : rankT
individual contextProc : proc

#gen_state

after_init {
  lock := 1
  pc I := PcL0
  hTurn := Proc1
  rank := Top
  contextProc := Proc1
}

action l0 (self : proc) {
  require rank = Top ∧ pc self = PcL0
  pc self := PcL1
}

action l1HS (self : proc) {
  require (rank = Top ∧ pc self = PcL1 ∧ lock = 1) ∨
    (rank ≠ Top ∧ contextProc = self)
  if rank = Top then
    lock := 0
    pc self := PcCs
    rank := Two
    contextProc := self
  else if rank = Two then
    rank := One
    hTurn := if self = Proc1 then Proc2 else Proc1
  else
    rank := Top
    contextProc := Proc1
}

action cs (self : proc) {
  require rank = Top ∧ pc self = PcCs
  pc self := PcL2
}

action l2 (self : proc) {
  require rank = Top ∧ pc self = PcL2
  lock := 1
  pc self := PcL0
}

-- Stuttering is part of the concrete source specification.
action stutter { pure () }

-- Peterson program counters a0, a1, a2, a3, cs and a4 use values 0 to 5.
ghost function petersonPC (p : proc) : Nat :=
  if pc p = PcL0 then 0 else if pc p = PcL1 then 1 else
  if pc p = PcL2 then 5 else if contextProc = p ∧ rank = Two then 2 else
  if contextProc = p ∧ rank = (One : rankT) then 3 else 4

ghost relation petersonFlag (p : proc) := petersonPC p ≥ 2

ghost relation petersonStep (oldPC : proc → Nat) (oldFlag : proc → Bool) (oldTurn : proc) :=
  ((∀ p, petersonPC p = oldPC p ∧ (petersonFlag p ↔ oldFlag p)) ∧ hTurn = oldTurn) ∨
  ∃ p : proc, (∀ q, q ≠ p → petersonPC q = oldPC q ∧ (petersonFlag q ↔ oldFlag q)) ∧
    (let other := if p = Proc1 then Proc2 else Proc1
     (oldPC p = 0 ∧ petersonPC p = 1 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 1 ∧ petersonPC p = 2 ∧ petersonFlag p ∧ hTurn = oldTurn) ∨
     (oldPC p = 2 ∧ petersonPC p = 3 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = other) ∨
     (oldPC p = 3 ∧ (¬ oldFlag other ∨ oldTurn = p) ∧ petersonPC p = 4 ∧
       (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 4 ∧ petersonPC p = 5 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 5 ∧ petersonPC p = 0 ∧ ¬ petersonFlag p ∧ hTurn = oldTurn))

def stutterRankClosure : Nat → Nat → Prop
  | 0, value => value = 1
  | n + 1, value => stutterRankClosure n value ∨
    (1 ≤ value ∧ value ≤ 2 ∧ ¬ stutterRankClosure n value ∧ stutterRankClosure n (value - 1))

#gen_spec
theorem_goal [StutterConstantCondition]
  ∀ value : Nat, (1 ≤ value ∧ value ≤ 2) ↔ ∃ n, stutterRankClosure n value

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [StutterConstantCondition]
  unfold StutterConstantCondition.ProofObligation
  intros
  unfold StutterConstantCondition.Predicate
  show ∀ (value : Nat), 1 ≤ value ∧ value ≤ 2 ↔ ∃ n, stutterRankClosure n value
  intro value
  constructor
  · rintro ⟨h1, h2⟩
    rcases (show value = 1 ∨ value = 2 by omega) with h | h
    · subst h
      exact ⟨0, rfl⟩
    · subst h
      refine ⟨1, ?_⟩
      simp [stutterRankClosure]
  · rintro ⟨n, hn⟩
    induction n generalizing value with
    | zero =>
      simp only [stutterRankClosure] at hn
      omega
    | succ n ih =>
      simp only [stutterRankClosure] at hn
      rcases hn with hn | ⟨h1, h2, _, _⟩
      · exact ih value hn
      · exact ⟨h1, h2⟩

end LocksAuxiliaryVarsLockHS
