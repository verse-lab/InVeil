import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement

/-! Translation of `Peterson/PetersonModel.tla` and the
    `MutualExclusion` property of `Peterson/PetersonDefs.tla` (theorem wrapper
    `Peterson/Peterson.tla`).

    `ProcSet == {0, 1}` becomes the two-constructor enum `proc`; `turn` ranges
    over the same enum because it is only ever assigned `0` (in `Init`) or
    `Not(self)`. `Not(i)` is inlined as `if i = Proc0 then Proc1 else Proc0`.
    The temporal goal translates the source weak fairness explicitly. -/
veil module PetersonPeterson

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
enum proc = {Proc0, Proc1}
-- The PlusCal labels of process `proc`.
enum pcT = {PcA0, PcA1, PcA2, PcA3a, PcA3b, PcCs, PcA4}

relation flag : proc → Bool
individual turn : proc
function pc : proc → pcT

#gen_state

after_init {
  flag I := false
  turn := Proc0
  pc S := PcA0
}

action a0 (self : proc) {
  require pc self = PcA0
  pc self := PcA1
}

action a1 (self : proc) {
  require pc self = PcA1
  flag self := true
  pc self := PcA2
}

action a2 (self : proc) {
  require pc self = PcA2
  turn := if self = Proc0 then Proc1 else Proc0
  pc self := PcA3a
}

action a3a (self : proc) {
  require pc self = PcA3a
  if flag (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3b
  else
    pc self := PcCs
}

action a3b (self : proc) {
  require pc self = PcA3b
  if turn = (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3a
  else
    pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcA4
}

action a4 (self : proc) {
  require pc self = PcA4
  flag self := false
  pc self := PcA0
}

-- `MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")`
safety [MutualExclusion]
  ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs)

-- `[Next]_vars` permits stuttering in every state.
action stutter { pure () }

-- Each split action changes the process's pc. Weak fairness of proc(i) is
-- continuous enabledness of their union implying infinitely many union steps.
-- PetersonDefs.tla reads pc[0] in Wait(i) for either i.
temporal [Liveness]
  (∀ i : proc, 𝒲ℱ (a0 i ∨ a1 i ∨ a2 i ∨ a3a i ∨ a3b i ∨ cs i ∨ a4 i)) →
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc0 = PcCs ⌝) ∧
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc1 = PcCs ⌝)

-- Representation: a process's flag is raised exactly while it is past a1
-- and before a4 (a1 raises it moving to a2, a4 lowers it moving to a0).
invariant [flag_set_past_a1]
  ∀ I, (pc I = PcA2 ∨ pc I = PcA3a ∨ pc I = PcA3b ∨ pc I = PcCs ∨ pc I = PcA4) → flag I

invariant [flag_clear_before_a2]
  ∀ I, (pc I = PcA0 ∨ pc I = PcA1) → ¬ flag I

-- Argument: at most one process is in its critical region (cs or a4).
invariant [crit_exclusive]
  ∀ I J, I ≠ J → (pc I = PcCs ∨ pc I = PcA4) → ¬ (pc J = PcCs ∨ pc J = PcA4)

-- Argument: while a process is critical (cs or a4), a waiting rival (a3a/a3b)
-- has given it the turn (the rival's a2 set turn to the critical process).
invariant [crit_holds_turn]
  ∀ I J, I ≠ J → (pc I = PcCs ∨ pc I = PcA4) → (pc J = PcA3a ∨ pc J = PcA3b) → turn = I
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetRank
section
/-- Distance of process `i` (with rival control point `pj` and `turn = t`) from its
critical section `PcCs`. In the waiting band (pc i ∈ {a3a, a3b}) the rank is 1..2 when
`t = i` (process `i` moves next) and 3..9 when `t ≠ i` (the rival moves next, towards
its own `a2`, which hands the turn to `i`). Before waiting (a4, a0, a1, a2) it is 10..13. -/
def petRank {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [pcT_EnumClass pcT]
    (i t : proc) (pi pj : pcT) : Nat :=
  if pi = pcT_EnumClass.PcCs then 0
  else if pi = pcT_EnumClass.PcA3a ∨ pi = pcT_EnumClass.PcA3b then
    (if t = i then (if pi = pcT_EnumClass.PcA3a then 2 else 1)
     else if pj = pcT_EnumClass.PcA2 then 3
     else if pj = pcT_EnumClass.PcA1 then 4
     else if pj = pcT_EnumClass.PcA0 then 5
     else if pj = pcT_EnumClass.PcA4 then 6
     else if pj = pcT_EnumClass.PcCs then 7
     else if pj = pcT_EnumClass.PcA3b then 8
     else 9)
  else if pi = pcT_EnumClass.PcA2 then 10
  else if pi = pcT_EnumClass.PcA1 then 11
  else if pi = pcT_EnumClass.PcA0 then 12
  else 13
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tobtain hF0 := hFair Proc0
    tobtain hF1 := hFair Proc1
    tclear hFair hInit hInv
    -- Process 0 reaches its critical section from every state: descent on `petRank`.
    -- Ranks 1..2 and 10..13 are left by process 0's own steps, ranks 3..9 by process 1's.
    thave hLat0 : ∀ m : Nat, ⌜ petRank Proc0 turn (pc Proc0) (pc Proc1) = m ⌝ ↝ ⌜ pc Proc0 = PcCs ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro m
      by_cases hm0 : m = 0
      · subst m
        tclear * -
        tapply Lentil.leads_to_of_always_implies
        tmonotone
        unveil_temporal
        grind [petRank]
      by_cases hmj : 3 ≤ m ∧ m ≤ 9
      · tclear * - hNext hF1
        trevert hNext hF1
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        on_goal 1 =>
          simp -failIfUnchanged only [exists_eq_right']
          rcases h_1 with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | hx
          on_goal 8 => grind [petRank]
          all_goals rcases proc_EnumClass.complete x with rfl | rfl
          all_goals grind (splits := 40) [petRank]
        on_goal 8 => exact pcT_EnumClass.complete _
        all_goals simp -failIfUnchanged only [exists_eq_right']
        all_goals grind (splits := 40) [petRank]
      · tclear * - hNext hF0
        trevert hNext hF0
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        on_goal 1 =>
          simp -failIfUnchanged only [exists_eq_right']
          rcases h_1 with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | hx
          on_goal 8 => grind [petRank]
          all_goals rcases proc_EnumClass.complete x with rfl | rfl
          all_goals grind (splits := 40) [petRank]
        on_goal 8 => exact pcT_EnumClass.complete _
        all_goals simp -failIfUnchanged only [exists_eq_right']
        all_goals grind (splits := 40) [petRank]
    -- The same descent for process 1, with the roles of the processes swapped.
    thave hLat1 : ∀ m : Nat, ⌜ petRank Proc1 turn (pc Proc1) (pc Proc0) = m ⌝ ↝ ⌜ pc Proc1 = PcCs ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro m
      by_cases hm0 : m = 0
      · subst m
        tclear * -
        tapply Lentil.leads_to_of_always_implies
        tmonotone
        unveil_temporal
        grind [petRank]
      by_cases hmj : 3 ≤ m ∧ m ≤ 9
      · tclear * - hNext hF0
        trevert hNext hF0
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        on_goal 1 =>
          simp -failIfUnchanged only [exists_eq_right']
          rcases h_1 with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | hx
          on_goal 8 => grind [petRank]
          all_goals rcases proc_EnumClass.complete x with rfl | rfl
          all_goals grind (splits := 40) [petRank]
        on_goal 8 => exact pcT_EnumClass.complete _
        all_goals simp -failIfUnchanged only [exists_eq_right']
        all_goals grind (splits := 40) [petRank]
      · tclear * - hNext hF1
        trevert hNext hF1
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        on_goal 1 =>
          simp -failIfUnchanged only [exists_eq_right']
          rcases h_1 with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | hx
          on_goal 8 => grind [petRank]
          all_goals rcases proc_EnumClass.complete x with rfl | rfl
          all_goals grind (splits := 40) [petRank]
        on_goal 8 => exact pcT_EnumClass.complete _
        all_goals simp -failIfUnchanged only [exists_eq_right']
        all_goals grind (splits := 40) [petRank]
    tsplit_ands
    · thave hCover : ⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ⇒
          ∃ m : Nat, ⌜ petRank Proc0 turn (pc Proc0) (pc Proc1) = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact ⟨_, rfl⟩
      tapply Lentil.leads_to_conseq_lhs hCover
      tapply Lentil.leads_to_exists_lhs' hLat0
    · thave hCover : ⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ⇒
          ∃ m : Nat, ⌜ petRank Proc1 turn (pc Proc1) (pc Proc0) = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact ⟨_, rfl⟩
      tapply Lentil.leads_to_conseq_lhs hCover
      tapply Lentil.leads_to_exists_lhs' hLat1

end PetersonPeterson
