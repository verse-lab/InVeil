import VeilChain
import ShrinkVCPremises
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

veil module TwoThreadMutex

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
enum tid = {A, B}
enum phase = {Waiting, Holding, Terminated}

individual lock : Bool
function threads : tid → phase

#gen_state

after_init {
  lock := false
  threads T := Waiting
}

action Acquire (t : tid) {
  require ¬ lock
  require threads t = Waiting
  lock := true
  threads t := Holding
}

action Release (t : tid) {
  require threads t = Holding
  lock := false
  threads t := Terminated
}

-- [Next]_vars admits stuttering at every state.
action stutter { pure () }

-- Acquire and Release always change the selected thread's phase, so their
-- labels coincide with the corresponding nonstuttering action predicates.
temporal [Liveness]
  (∀ t : tid, 𝒲ℱ (Acquire t) ∧ 𝒲ℱ (Release t)) →
    ◇ ⌜ ∀ t : tid, threads t = Terminated ⌝

-- Representation fact, used by the Liveness proof (not by any safety clause:
-- the model declares none). The lock is set only while some thread is in
-- Holding: Acquire sets both together, Release clears the lock. The temporal
-- proof needs it so that a Waiting thread's Acquire is enabled whenever no
-- thread holds the lock (stages (Waiting, Waiting), (Waiting, Terminated),
-- (Terminated, Waiting)).
invariant [lock_held] lock → ∃ t, threads t = Holding
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/two-thread-mutex/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

-- lemma module LiveRank
section
/-- Remaining work of one thread: Waiting needs an Acquire and a Release,
Holding a Release, Terminated nothing. Every Acquire or Release lowers it by one. -/
def phaseRank {phase : Type} [phase_EnumClass phase] [DecidableEq phase] (p : phase) : Nat :=
  if p = phase_EnumClass.Waiting then 2 else if p = phase_EnumClass.Holding then 1 else 0

/-- Rank of a pair of thread phases (threads A, threads B). -/
def pairRank {phase : Type} [phase_EnumClass phase] [DecidableEq phase] (c : phase × phase) : Nat :=
  phaseRank c.1 + phaseRank c.2
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    -- From every pair of phases the run reaches the end: descent on pairRank.
    thave hProgress : ∀ c : phase × phase,
        ⌜ (threads tid_EnumClass.A, threads tid_EnumClass.B) = c ⌝ ↝
          ⌜ ∀ t, threads t = phase_EnumClass.Terminated ⌝ by
      tclear hInit
      tapply Lentil.leads_to_lattice
        (show WellFounded (fun d c : phase × phase => pairRank d < pairRank c) from
          InvImage.wf pairRank Nat.lt_wfRel.wf)
      tintro c
      obtain ⟨pa, pb⟩ := c
      by_cases hA : pa = phase_EnumClass.Holding
      -- A holds the lock: Release A
      · tobtain ⟨-, hF⟩ := hFair tid_EnumClass.A
        tclear * - hNext hF hInv
        trevert hNext hF
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq, tid_EnumClass.exists_tid, tid_EnumClass.forall_tid] at *
        all_goals grind [pairRank, phaseRank]
      by_cases hB : pb = phase_EnumClass.Holding
      -- B holds the lock: Release B
      · tobtain ⟨-, hF⟩ := hFair tid_EnumClass.B
        tclear * - hNext hF hInv
        trevert hNext hF
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq, tid_EnumClass.exists_tid, tid_EnumClass.forall_tid] at *
        all_goals grind [pairRank, phaseRank]
      by_cases hWA : pa = phase_EnumClass.Waiting
      -- nobody holds, so the lock is free (lock_held), and A waits: Acquire A
      · tobtain ⟨hF, -⟩ := hFair tid_EnumClass.A
        tclear * - hNext hF hInv
        trevert hNext hF
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq, tid_EnumClass.exists_tid, tid_EnumClass.forall_tid] at *
        all_goals grind [pairRank, phaseRank]
      by_cases hWB : pb = phase_EnumClass.Waiting
      -- nobody holds, A is done, B waits: Acquire B
      · tobtain ⟨hF, -⟩ := hFair tid_EnumClass.B
        tclear * - hNext hF hInv
        trevert hNext hF
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq, tid_EnumClass.exists_tid, tid_EnumClass.forall_tid] at *
        all_goals grind [pairRank, phaseRank]
      -- both threads Terminated: the target holds now
      have hTA : pa = phase_EnumClass.Terminated := by
        have := phase_EnumClass.complete pa
        grind
      have hTB : pb = phase_EnumClass.Terminated := by
        have := phase_EnumClass.complete pb
        grind
      subst hTA hTB
      tclear * -
      tmonotone
      tintro hT
      tapply Lentil.now_weaken_to_eventually
      tleft
      unveil_temporal
      have := tid_EnumClass.complete t
      grind
    -- The run starts with both threads Waiting.
    thave hStart : ⌜ (threads tid_EnumClass.A, threads tid_EnumClass.B) =
        (phase_EnumClass.Waiting, phase_EnumClass.Waiting) ⌝ by
      tclear * - hInit
      unveil_temporal
      grind
    tspecialize hProgress (phase_EnumClass.Waiting, phase_EnumClass.Waiting)
    treplace hProgress := Lentil.always_weaken hProgress
    tapply hProgress hStart

end TwoThreadMutex
