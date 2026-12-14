import Lean

/-!
The structures the diagnostics of a decomposition spec read: a component of a
system, a plan of components, and the bounded local reachability a `bmc`
check queries (`SMT.lean`), the plan a walk reads (`Testing.lean`). The
composition into the original check is `Compose.lean`'s; nothing here is
accepted as a proof.
-/

namespace InVeil.RelyGuarantee

variable {State Action : Type}

structure System (State Action : Type) where
  assumptions : Prop := True
  initial : State → Prop
  step : Action → State → State → Prop
  safety : State → Prop

structure Component (State : Type) where
  Local : Type
  view : State → Local
  background : Prop := True
  initial : Local → Prop
  step : State → State → Prop
  environment : State → State → Prop
  assumption : Local → Prop := fun _ => True
  invariant : Local → Prop
  exported : Local → Prop := fun _ => True
  guarantee : Local → Local → Prop := fun _ _ => True

/-- Full-state diagnostic executions: actual owned actions or arbitrary environment steps
satisfying the explicit rely, or another component's guarantee and the observer's frame.
The candidate invariant and post-state imports never restrict reachability. Full states
are needed because different views need not determine one another. -/
def LocalReach (c : Component State) : Nat → State → Prop
  | 0, s => c.initial (c.view s)
  | n + 1, t => ∃ s, LocalReach c n s ∧ c.assumption (c.view s) ∧ (c.step s t ∨ c.environment s t)

/-- The recursive conjunction checks *every* depth up to the bound. -/
def Bounded (c : Component State) : Nat → Prop
  | 0 => ∀ s, c.background → LocalReach c 0 s → c.invariant (c.view s)
  | n + 1 => Bounded c n ∧ (∀ s, c.background → LocalReach c (n + 1) s → c.invariant (c.view s))

structure Decomposition (sys : System State Action) where
  count : Nat
  component : Fin count → Component State
  owner : Action → Fin count
  /-- A per-observer frame; proved on real steps, never assumed by a provider. -/
  frame : Fin count → Action → State → State → Prop := fun _ _ _ _ => True

end InVeil.RelyGuarantee
