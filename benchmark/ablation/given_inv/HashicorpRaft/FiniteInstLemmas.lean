import Veil
import Mathlib.Logic.Function.Basic

/-! # FiniteInst.lean's rewritten updates give the problem's field functions

Each `-- FINITE: rewritten update` region of `FiniteInst.lean` replaces one
update of `messages`, `electionHistory` or `commitHistory` written for every
record (`messages M := e M`) by updates at points. Veil runs the statements of
an action in order, each reading the state the one before it left, so a point
update `f x := v` is `Function.update f x v`, and a second one reads the first's
result. The theorems below state, for each form, that the point updates give
the function the problem's update gives. Only the `RequestVoteRequest`
broadcast needs one of the model's assumptions: `mdest (makeMessage … j) = j`,
a conjunct of `message_reads`, and that `server` is `Fin 2`, the instance's.

| Problem (every record `M`) | `FiniteInst.lean` | Theorem |
| --- | --- | --- |
| `messages M := messages M - [M = m] + [M = r]` | `let reply := r; messages m := messages m - 1; messages reply := messages reply + 1` | `consume_produce` |
| `messages M := messages M - [M = m]` | `messages m := messages m - 1` | `consume` |
| `messages M := messages M + [M = r]` | `let reply := r; messages reply := messages reply + 1` | `produce` |
| `Timeout`'s `messages M := messages M + [mdest M ≠ i ∧ mdest M ∈ targets ∧ M = request (mdest M)]` | for `j = 0, 1`: `if j ≠ i ∧ j ∈ targets then messages (request j) := messages (request j) + 1` | `broadcast`, `timeout_broadcast` |
| `after_init`: `messages M := 0`, `electionHistory E := false`, `commitHistory C := false` | nothing: the search's initial pre-state is Veil's `default`, whose field is the empty map | `initial_messages`, `initial_history` |

`[P]` is `if P then (1 : Int) else (0 : Int)`. -/

namespace HashicorpRaftFiniteInst

open Function

section Updates

variable {M : Type} [DecidableEq M]

/-- A reply in place of the consumed message: the two point updates, in order. -/
theorem consume_produce (f : M → Int) (m r : M) :
    (let f₁ := update f m (f m - 1); update f₁ r (f₁ r + 1)) =
      fun x => f x - (if x = m then (1 : Int) else (0 : Int)) + (if x = r then (1 : Int) else (0 : Int)) := by
  funext x
  simp only [update_apply]
  by_cases hm : x = m <;> by_cases hr : x = r <;> subst_vars <;> simp_all

theorem consume (f : M → Int) (m : M) :
    update f m (f m - 1) = fun x => f x - (if x = m then (1 : Int) else (0 : Int)) := by
  funext x
  simp only [update_apply]
  by_cases hm : x = m <;> simp_all

theorem produce (f : M → Int) (r : M) :
    update f r (f r + 1) = fun x => f x + (if x = r then (1 : Int) else (0 : Int)) := by
  funext x
  simp only [update_apply]
  by_cases hr : x = r <;> simp_all

/-- `SetToBag` of the requests to every server `j ≠ i` in a set, over two servers: one point
update per server, `request j` the request to `j`, `mem j` whether `j` is in the set. -/
theorem broadcast (f : M → Int) (i : Fin 2) (mem : Fin 2 → Bool) (request : Fin 2 → M)
    (dest : M → Fin 2) (hdest : ∀ j, dest (request j) = j) :
    (let f₀ := if (0 : Fin 2) ≠ i ∧ mem 0 = true then update f (request 0) (f (request 0) + 1) else f
     if (1 : Fin 2) ≠ i ∧ mem 1 = true then update f₀ (request 1) (f₀ (request 1) + 1) else f₀) =
      fun x => f x + if dest x ≠ i ∧ mem (dest x) = true ∧ x = request (dest x)
        then (1 : Int) else (0 : Int) := by
  have hne : request 0 ≠ request 1 := fun h => absurd ((hdest 0).symm.trans (h ▸ hdest 1)) (by decide)
  funext x
  have two : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  -- `x` is the request to `dest x`, or to no server.
  rcases two (dest x) with hd | hd
  · have hn1 : x ≠ request 1 := fun h => absurd (hd.symm.trans (h ▸ hdest 1)) (by decide)
    rw [hd]
    by_cases h0 : x = request 0
    · subst h0
      by_cases c0 : (0 : Fin 2) ≠ i ∧ mem 0 = true <;> by_cases c1 : (1 : Fin 2) ≠ i ∧ mem 1 = true <;>
        simp [c0, c1, hne, Ne.symm hne]
    · by_cases c0 : (0 : Fin 2) ≠ i ∧ mem 0 = true <;> by_cases c1 : (1 : Fin 2) ≠ i ∧ mem 1 = true <;>
        simp [c0, c1, update_apply, h0, hn1]
  · have hn0 : x ≠ request 0 := fun h => absurd (hd.symm.trans (h ▸ hdest 0)) (by decide)
    rw [hd]
    by_cases h1 : x = request 1
    · subst h1
      by_cases c0 : (0 : Fin 2) ≠ i ∧ mem 0 = true <;> by_cases c1 : (1 : Fin 2) ≠ i ∧ mem 1 = true <;>
        simp [c0, c1, Ne.symm hne]
    · by_cases c0 : (0 : Fin 2) ≠ i ∧ mem 0 = true <;> by_cases c1 : (1 : Fin 2) ≠ i ∧ mem 1 = true <;>
        simp [c0, c1, update_apply, h1, hn0]

/-- `broadcast` for `Timeout`'s requests, under `message_reads`' `mdest` conjunct. -/
theorem timeout_broadcast {K S L : Type}
    (makeMessage : K → S → Int → Int → Int → Bool → Int → Int → L → Int → Bool → Int → Fin 2 → Fin 2 → M)
    (mdest : M → Fin 2)
    (message_reads_mdest : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13,
      mdest (makeMessage a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) = a13)
    (f : M → Int) (i : Fin 2) (mem : Fin 2 → Bool)
    (k : K) (s : S) (newTerm lastT lastI : Int) (empty : L) :
    (let request0 := makeMessage k s newTerm lastT lastI false 0 0 empty 0 false 0 i 0
     let f₀ := if (0 : Fin 2) ≠ i ∧ mem 0 = true then update f request0 (f request0 + 1) else f
     let request1 := makeMessage k s newTerm lastT lastI false 0 0 empty 0 false 0 i 1
     if (1 : Fin 2) ≠ i ∧ mem 1 = true then update f₀ request1 (f₀ request1 + 1) else f₀) =
      fun x => f x + if mdest x ≠ i ∧ mem (mdest x) = true ∧
          x = makeMessage k s newTerm lastT lastI false 0 0 empty 0 false 0 i (mdest x)
        then (1 : Int) else (0 : Int) :=
  broadcast f i mem (fun j => makeMessage k s newTerm lastT lastI false 0 0 empty 0 false 0 i j) mdest
    (fun _ => message_reads_mdest _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Updates

section Initial

open Veil Veil.NotNecessarilyFinmapLikeUpdates

/-- A field over records has Veil's hybrid executable type; its `default` is the empty map. -/
theorem hybrid_default {α β γ : Type} [Inhabited β] [Inhabited γ] [FinmapLike α β γ]
    (e : Veil.Equiv (IteratedProd [α]) α) (hempty : ∀ a, FinmapLike.get (default : γ) a = (default : β)) :
    (HybridFinmapLike.get e (default : HybridFinmapLike γ [α] β) : α → β) = fun _ => default := by
  funext a
  exact hempty _

/-- `messages M := (0 : Int)`: the initial pre-state's `messages` is already `0` everywhere. -/
theorem initial_messages {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (e : Veil.Equiv (IteratedProd [α]) α) :
    (HybridFinmapLike.get e (default : HybridFinmapLike (Std.ExtTreeMap α Int cmp) [α] Int) : α → Int) =
      fun _ => (0 : Int) :=
  hybrid_default e fun a => by
    show (default : Std.ExtTreeMap α Int cmp).getD a default = default
    exact Std.ExtTreeMap.getD_empty

/-- `electionHistory E := false`, `commitHistory C := false`: the initial pre-state's history is
already empty. -/
theorem initial_history {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (e : Veil.Equiv (IteratedProd [α]) α) :
    (HybridFinmapLike.get e (default : HybridFinmapLike (Std.ExtTreeSet α cmp) [α] Bool) : α → Bool) =
      fun _ => false :=
  hybrid_default e fun a => by
    show (default : Std.ExtTreeSet α cmp).contains a = default
    exact Std.ExtTreeSet.contains_empty

end Initial

end HashicorpRaftFiniteInst
