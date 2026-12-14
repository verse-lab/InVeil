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
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilChain
import ShrinkVCPremises

/-! Source CigaretteSmokers_proof.tla.
Ingredients and Offers are extensional predicates, allowing either to be empty.
ChooseOne uses its unique witness, otherwise one fixed chooseNone constant.
Offers and dealer are opaque extensional sets; data operations are first-order. -/

veil module CigaretteSmokers

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type ingredient
immutable relation Ingredients : ingredient → Bool
type ingredientSet
instantiate offered : TLA.FinSet ingredient ingredientSet
open TLA

immutable relation Offers : ingredientSet → Bool
immutable individual numIngredients : Int
immutable function ingredientIdx : ingredient → Int
immutable individual chooseNone : ingredient

relation smoking : ingredient → Bool
individual dealer : ingredientSet

#gen_state
prove_on_instantiation { ingredientSet := Finset ingredient }

assumption [ingredients_finite_range] ∀ i, Ingredients i → 0 ≤ ingredientIdx i ∧ ingredientIdx i < numIngredients
assumption [ingredients_finite_injective] ∀ i j,
  Ingredients i → Ingredients j → ingredientIdx i = ingredientIdx j → i = j
assumption [set_empty] ∀ i : ingredient, ¬ FinSet.mem i (FinSet.empty : ingredientSet)
assumption [set_insert] ∀ (s : ingredientSet) (i j : ingredient),
  FinSet.mem j (FinSet.insert i s) ↔ j = i ∨ FinSet.mem j s
assumption [set_extensional] ∀ s t : ingredientSet,
  (∀ i : ingredient, FinSet.mem i s = FinSet.mem i t) → s = t
-- For a finite Ingredients, the source cardinality equation is equivalent
-- to an offer being Ingredients minus exactly one ingredient.
assumption [OffersAssumption] ∀ o, Offers o →
  (∀ i, FinSet.mem i o → Ingredients i) ∧
  ∃ missing, Ingredients missing ∧ ¬ FinSet.mem missing o ∧
    ∀ i, Ingredients i → i ≠ missing → FinSet.mem i o

ghost relation uniqueSmoker (i : ingredient) :=
  Ingredients i ∧ smoking i ∧ ∀ j, Ingredients j → smoking j → j = i

after_init {
  smoking I := false
  let offer : ingredientSet :| Offers offer
  dealer := offer
}

action startSmoking {
  require dealer ≠ FinSet.empty
  smoking R := if Ingredients R ∧ ∀ x, Ingredients x ↔ x = R ∨ FinSet.mem x dealer then true else false
  dealer := FinSet.empty
}

action stopSmoking {
  require dealer = FinSet.empty
  if ∃ r : ingredient, uniqueSmoker r then
    -- This predicate has at most one witness, so the pick is fixed by its value.
    let r : ingredient :| uniqueSmoker r
    smoking I := if smoking I ∧ I ≠ r then true else false
  else
    -- The source predicate is empty; every such CHOOSE shares chooseNone.
    -- EXCEPT outside the Ingredients domain has no effect.
    smoking I := if smoking I ∧ ¬ (Ingredients chooseNone ∧ I = chooseNone) then true else false
  let offer : ingredientSet :| Offers offer
  dealer := offer
}

safety [AtMostOne]
  ∀ a b, Ingredients a → Ingredients b → smoking a ∧ smoking b → a = b

-- The build's draft invariant
-- startSmoking makes R smoke iff Ingredients = {R} ∪ dealer. When dealer is an
-- Offers set, its missing ingredient is the only such R, so AtMostOne holds.
-- A non-Offers dealer (e.g. all of Ingredients) would let two smokers start.
invariant [DealerOffer] dealer = FinSet.empty ∨ Offers dealer
-- startSmoking only lights Ingredients; stopSmoking only removes smokers.
invariant [SmokingIngredient] ∀ I, smoking I → Ingredients I
-- The dealer's set holds only ingredients (OffersAssumption on each offer).
invariant [DealerSubset] ∀ I, FinSet.mem I dealer → Ingredients I
-- While an offer is on the table nobody smokes: stopSmoking removes the
-- unique smoker (or nobody smokes) before the dealer offers again.
invariant [DealerIdle] dealer ≠ FinSet.empty → ∀ I, ¬ smoking I
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/cigarette-smokers-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end CigaretteSmokers
