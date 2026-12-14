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

-- PtInv's second conjunct, split: each clause below is one conjunct of the source clause.
-- `Not(i)` is the model's `if i = Proc0 then Proc1 else Proc0`.
invariant [PtInv_flag]
  ∀ i : proc, flag i ↔ (pc i = PcA2 ∨ pc i = PcA3a ∨ pc i = PcA3b ∨ pc i = PcCs ∨ pc i = PcA4)

invariant [PtInv_excl]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4)

invariant [PtInv_turn]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    (pc (if i = Proc0 then Proc1 else Proc0) = PcA3a ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA3b) →
    turn = i

-- The model's safety property, derived in one state from the given clauses:
-- PtInv_excl at Proc0 rules out pc Proc1 = PcCs while pc Proc0 = PcCs.
derive [MutualExclusion] from [PtInv_excl]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetRank
section
/-- Distance of the other process `q` from its next `a2` step (which hands `turn` to `p`). -/
def petRankQ {pcT : Type} [pcT_EnumClass pcT] [DecidableEq pcT] (pq : pcT) : Nat :=
  if pq = PcA2 then 0 else if pq = PcA1 then 1 else if pq = PcA0 then 2
  else if pq = PcA4 then 3 else if pq = PcCs then 4 else if pq = PcA3b then 5 else 6

/-- Rank of process `p` on its way to `PcCs`: `pp = pc p`, `pq = pc q` for the other process `q`.
    0,1: `p` waits with `turn = p` (p moves); 2..8: `p` waits with `turn = q` (q moves);
    9..12: `p` is before its wait (p moves). -/
def petRank {proc pcT : Type} [pcT_EnumClass pcT] [DecidableEq proc] [DecidableEq pcT]
    (p turn : proc) (pp pq : pcT) : Nat :=
  if pp = PcA3a ∨ pp = PcA3b then
    (if turn = p then (if pp = PcA3a then 1 else 0) else 2 + petRankQ pq)
  else if pp = PcA2 then 9
  else if pp = PcA1 then 10
  else if pp = PcA0 then 11
  else 12

theorem petRankQ_le {pcT : Type} [pcT_EnumClass pcT] [DecidableEq pcT] (pq : pcT) :
    petRankQ pq ≤ 6 := by
  unfold petRankQ; split_ifs <;> omega
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tclear hInit hInv
    -- For each process p (q its partner), a rank of the state descends to `pc p = PcCs`:
    -- ranks 2..8 (p waits, turn = q) are lowered by q's steps, the others by p's steps.
    thave hLat : ∀ p : proc, ∀ m : Nat, ⌜ pc p ≠ PcCs ∧ petRank p turn (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) = m ⌝ ↝ ⌜ pc p = PcCs ⌝ by
      tintro p
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro m
      by_cases hm : 2 ≤ m ∧ m ≤ 8
      · thave hF := hFair (if p = Proc0 then Proc1 else Proc0)
        tclear * - hNext hF
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          unveil_temporal_wp
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
          all_goals (rcases proc_EnumClass.complete p with rfl | rfl)
          all_goals (try have := proc_EnumClass.complete self)
          all_goals grind (splits := 40) [petRank, petRankQ]
        · tmonotone
          unveil_temporal_wp
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
          all_goals (rcases proc_EnumClass.complete p with rfl | rfl)
          all_goals grind (splits := 40) [petRank, petRankQ]
        · tmonotone
          unveil_temporal_wp
          exact pcT_EnumClass.complete _
      · thave hF := hFair p
        tclear * - hNext hF
        trevert hNext hF
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          unveil_temporal_wp
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
          all_goals (rcases proc_EnumClass.complete p with rfl | rfl)
          all_goals (try have := proc_EnumClass.complete self)
          all_goals grind (splits := 40) [petRank, petRankQ]
        · tmonotone
          unveil_temporal_wp
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
          all_goals (rcases proc_EnumClass.complete p with rfl | rfl)
          all_goals grind (splits := 40) [petRank, petRankQ]
        · tmonotone
          unveil_temporal_wp
          exact pcT_EnumClass.complete _
    tsplit_ands
    -- Process 0 waiting is in some stage of its own descent.
    · thave hL := hLat Proc0
      thave hCover : ⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ⇒ ∃ m : Nat, ⌜ pc Proc0 ≠ PcCs ∧ petRank Proc0 turn (pc Proc0) (pc (if Proc0 = Proc0 then Proc1 else Proc0)) = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      tapply Lentil.leads_to_conseq_lhs hCover
      tapply Lentil.leads_to_exists_lhs' hL
    -- Process 1 is in its critical section or in some stage of its descent.
    · thave hL := hLat Proc1
      thave hCover : ⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ⇒ (⌜ pc Proc1 = PcCs ⌝ ∨ ∃ m : Nat, ⌜ pc Proc1 ≠ PcCs ∧ petRank Proc1 turn (pc Proc1) (pc (if Proc1 = Proc0 then Proc1 else Proc0)) = m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      tapply Lentil.leads_to_conseq_lhs hCover
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tapply Lentil.leads_to_refl
      · tapply Lentil.leads_to_exists_lhs' hL

end PetersonPeterson
