import VeilRefinement.Frontend
import Mathlib.Data.Fintype.EquivFin

/-! Translation of `MissionariesAndCannibals_proof/MissionariesAndCannibals.tla`
    and `MissionariesAndCannibals_proofModel.tla` (`Spec`), with the theorem
    wrapper in `MissionariesAndCannibals_proof.tla`.

    `Missionaries` and `Cannibals` are subsets of the uninterpreted sort
    `person`, which upstream does not assume finite. `Next`'s
    `\E S \in SUBSET who_is_on_bank[bank_of_boat]` picks an arbitrary subset
    `S : person → Bool`. `Cardinality` is TLA+'s: a finite set has
    cardinality `n` iff it is in bijection with `n` consecutive naturals. On an
    infinite set TLA+'s `Cardinality` is unspecified, so the action treats each such
    comparison as an arbitrary value. -/

namespace MissionariesAndCannibalsProof

/-- `Cardinality(S) = n` for a finite `S`: `S` is in bijection with
    `0..n-1` (FiniteSets uses `1..n`; the shift changes nothing). -/
def cardIs {α : Type} (S : α → Bool) (n : Nat) : Prop :=
  ∃ f : α → Nat,
    (∀ x, S x → f x < n) ∧
    (∀ x y, S x → S y → f x = f y → x = y) ∧
    (∀ k, k < n → ∃ x, S x ∧ f x = k)

/-- `IsFiniteSet(S)`. -/
def isFinite {α : Type} (S : α → Bool) : Prop := ∃ n, cardIs S n

/-- `Cardinality(S) \in {1, 2}`. For an infinite `S` the value of
    `Cardinality(S)` is unspecified, so the test may come out either way;
    the action reads it as an arbitrary value, which as a guard admits `S`. -/
def cardInOneTwo {α : Type} (S : α → Bool) : Prop :=
  cardIs S 1 ∨ cardIs S 2 ∨ ¬ isFinite S

/-- `Cardinality(A) =< Cardinality(B)`, with the same arbitrary reading when
    either set is infinite. -/
def cardLe {α : Type} (A B : α → Bool) : Prop :=
  (∃ m n, cardIs A m ∧ cardIs B n ∧ m ≤ n) ∨ ¬ isFinite A ∨ ¬ isFinite B

/-- `IsSafe(T) == \/ T \subseteq Cannibals
                  \/ Cardinality(T \cap Cannibals) =< Cardinality(T \cap Missionaries)` -/
def isSafe {α : Type} (cannibal missionary T : α → Bool) : Prop :=
  (∀ x, T x → cannibal x) ∨
  cardLe (fun x => T x && cannibal x) (fun x => T x && missionary x)

end MissionariesAndCannibalsProof

veil module MissionariesAndCannibalsProofConcrete

open MissionariesAndCannibalsProof

type person
-- The string tags "E" and "W". Single capital letters would be read as
-- implicitly quantified variables, hence the `Bank` prefix.
enum bankT = {BankE, BankW}

immutable relation missionary : person → Bool
immutable relation cannibal : person → Bool

individual bankOfBoat : bankT
relation whoIsOnBank : bankT → person → Bool

#gen_state

-- No `ASSUME` in the upstream module.

after_init {
  bankOfBoat := BankE
  whoIsOnBank B X := if B = BankE then (cannibal X || missionary X) else false
}

-- `Next == \E S \in SUBSET who_is_on_bank[bank_of_boat] : Move(S, bank_of_boat)`
--
-- `Move(S,b) == /\ Cardinality(S) \in {1,2}
--               /\ LET newThisBank  == who_is_on_bank[b] \ S
--                      newOtherBank == who_is_on_bank[OtherBank(b)] \cup S
--                  IN  /\ IsSafe(newThisBank)
--                      /\ IsSafe(newOtherBank)
--                      /\ bank_of_boat' = OtherBank(b)
--                      /\ who_is_on_bank' =
--                           [i \in {"E","W"} |-> IF i = b THEN newThisBank
--                                                         ELSE newOtherBank]`
action Move {
  let b := bankOfBoat
  -- `OtherBank(b) == IF b = "E" THEN "W" ELSE "E"`
  let o := if b = BankE then BankW else BankE
  -- `S \in SUBSET who_is_on_bank[b]` with `Cardinality(S) \in {1,2}`
  let S : person → Bool :| (∀ x, S x → whoIsOnBank b x) ∧ cardInOneTwo S
  -- `IsSafe(newThisBank)`, `IsSafe(newOtherBank)`
  require isSafe cannibal missionary (fun x => whoIsOnBank b x && !S x)
  require isSafe cannibal missionary (fun x => whoIsOnBank o x || S x)
  bankOfBoat := o
  whoIsOnBank B X :=
    if B = b then (whoIsOnBank b X && !S X)
    else (whoIsOnBank o X || S X)
}

-- `TypeOK`. `bank_of_boat \in {"E","W"}` and the domain `{"E","W"}` of
-- `who_is_on_bank` are carried by `bankT`; what remains is
-- `who_is_on_bank[i] \subseteq Cannibals \cup Missionaries`.
safety [TypeOK] whoIsOnBank B X → (cannibal X ∨ missionary X)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end MissionariesAndCannibalsProofConcrete
