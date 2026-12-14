import Lean

/-! The simp sets the chain's closers normalise leaves with (`VeilChain/Sim.lean`), each named so that
the design doc can list what it does. -/

/-- A clause over a `Bool`-valued set updated at one element: the new element's case on its own
(`(if e = x then True else s x)` as `e = x ∨ s x`, and `∀ x, e = x ∨ q x → p x` as
`p e ∧ ∀ x, q x → p x`), so that its reads meet the read laws. -/
register_simp_attr chain_set_update

/-- Step 0's enum maps (`inveil.chain_step0`): each constant's image, a map's value against a
constant and against another map's value as the arguments' equality, and a map of an `if`. The
`rename_enums` closer rewrites a leaf with them, so that a renamed leaf is its original. -/
register_simp_attr chain_step0

/-- Step 0's ghost definitions, both versions' (`inveil.chain_step0`): a guard or update reading an
enum through one (`∀ z, gathered z`) meets the maps' lemmas only once the definition is unfolded on
both sides, the path's hypothesis (version 0's) and the leaf (version 0′'s). -/
register_simp_attr chain_step0_unfold
