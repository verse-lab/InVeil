import results.«TLAPS-Bench».proofs.«termination-detection-chain».Original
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
import VeilChain
import ShrinkVCPremises

veil module Termination_v1

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type proc

function s : proc → proc → Int
function r : proc → proc → Int
function ds : proc → proc → Int
function dr : proc → proc → Int
relation visited : proc → Bool
individual terminated : Bool
-- ghost: processed a message since its last visit
relation active : proc → Bool
-- ghost: clock value at the first activation since the last visit
function act : proc → Int
-- ghost: activation clock
individual clock : Int

#gen_state

-- Init: s \in [P \X P -> Int] with exactly one entry 1 and the rest 0;
--       r = ds = dr = 0; visited = {}; terminated = FALSE
after_init {
  let p0 ← pick proc
  let q0 ← pick proc
  s A B := if A = p0 ∧ B = q0 then (1 : Int) else (0 : Int)
  r A B := (0 : Int)
  ds A B := (0 : Int)
  dr A B := (0 : Int)
  visited A := false
  terminated := false
  active A := false
  act A := (0 : Int)
  clock := (1 : Int)
}

-- process(self) == (\E p \in P \ {self} : NumPending(p,self) > 0 /\ r' = ...)
--               /\ (\E Q \in SUBSET (P \ {self}) : s' = ...)
-- `self` is renamed `me`.
action process (me : proc) (p : proc) {
  require p ≠ me
  require s p me - r p me > (0 : Int)
  r p me := r p me + (1 : Int)
  let inQ ← pick (proc → Bool)
  s A B := if A = me ∧ B ≠ me ∧ inQ B then s A B + (1 : Int) else s A B
  act me := if active me then act me else clock
  clock := clock + (1 : Int)
  active me := true
}

-- daemon, `THEN` branch: visited # P \/ ~ Consistent(P), then
-- `\E p \in P` snapshots row/column `p`.
action daemonVisit (p : proc) {
  require (∃ x, ¬ visited x) ∨ ¬ (∀ a b, ds a b = dr a b)
  ds A B := if A = p then s A B else ds A B
  dr A B := if B = p then r A B else dr A B
  visited p := true
  active p := false
}

-- daemon, `ELSE` branch.
action daemonTerminate {
  require ¬ ((∃ x, ¬ visited x) ∨ ¬ (∀ a b, ds a b = dr a b))
  terminated := true
}

-- NumPending(p, q) == s[<<p,q>>] - r[<<p,q>>]
-- Safety == terminated => \A p,q \in P : NumPending(p,q) = 0
safety [Safety]
  terminated → ∀ p q, s p q - r p q = (0 : Int)

-- lemma module Descent
section
theorem int_descent {α : Type} (P : α → Prop) (f : α → Int)
    (hlb : ∀ x, P x → 0 ≤ f x)
    (hstep : ∀ x, P x → ∃ y, P y ∧ f y < f x) :
    ∀ x, ¬ P x := by
  have key : ∀ n : Nat, ∀ x, P x → (f x).toNat = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn
      obtain ⟨y, hy, hlt⟩ := hstep x hx
      have h1 := hlb x hx
      have h2 := hlb y hy
      exact ih (f y).toNat (by omega) y hy rfl
  intro x hx
  exact key _ x hx rfl
end

-- The build's draft invariant
-- Draft invariant for version 1 (ghost fields: active, act, clock).
-- active x: x processed a message since its last visit (set by process, cleared by daemonVisit).
-- act x: the clock when x first became active since its last visit.

-- a visited process that is not active has its r column and s row as snapshotted
invariant [passive_r] ∀ x y, visited x → ¬ active x → r y x = dr y x
invariant [passive_s] ∀ x y, visited x → ¬ active x → s x y = ds x y
-- the activation clock
invariant [clock_pos] (0 : Int) < clock
invariant [act_nonneg] ∀ x, (0 : Int) ≤ act x
invariant [act_lt_clock] ∀ x, act x < clock
-- every active visited process x has a sender y whose message arrived after x's visit, and
-- either the snapshot of channel y→x is inconsistent, or y is unvisited, or y became active earlier
invariant [active_blame] ∀ x, visited x → active x → ∃ y, dr y x < s y x ∧ (dr y x < ds y x ∨ ¬ visited y ∨ (active y ∧ act y < act x))
-- once terminated the daemon's test stays true
invariant [term_visited] terminated → ∀ x, visited x
invariant [term_consistent] terminated → ∀ a b, ds a b = dr a b
-- the daemon's test: all visited and consistent leaves no active process (descent on act)
invariant [consistent_passive] (∀ x, visited x) → (∀ a b, ds a b = dr a b) → ∀ x, ¬ active x
-- and then no message is pending
invariant [consistent_quiescent] (∀ x, visited x) → (∀ a b, ds a b = dr a b) → ∀ a b, s a b = r a b

derive [consistent_passive] from [active_blame, act_nonneg]
derive [consistent_quiescent] from [consistent_passive, passive_r, passive_s]
derive [Safety] from [term_visited, term_consistent, consistent_quiescent]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem consistent_passive_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc __veil_f) (State.Label.toCodomain proc __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited ρ_sub th) →
        (@active_blame ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@act_nonneg ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@consistent_passive ρ σ proc proc_dec_eq proc_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [active_blame, act_nonneg]
  intro hv hds x
  have := int_descent (fun x => st.active x = true) (fun x => st.act x)
    (fun x _ => h_act_nonneg x)
    (by
      intro x hx
      obtain ⟨y, h1, h2⟩ := h_active_blame x (hv x) hx
      rcases h2 with h2 | h2 | h2
      · rw [hds y x] at h2; omega
      · rw [hv y] at h2; exact absurd h2 (by simp)
      · exact ⟨y, h2⟩) x
  simpa using this
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/termination-detection-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Termination_v1
