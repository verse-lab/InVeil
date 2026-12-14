import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«bufferedrandomaccessfile».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem BufferedRandomAccessFile

section
open Classical BufferedRandomAccessFile
open TLA
open BufferedFileGoals

variable (symbol : Type)
  [Inhabited symbol]
  [TLA.ArrayOutside symbol]

local notation "OriginalSystem" => relationalTransitionSystem symbol (Array symbol)

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BufferedrandomaccessfileChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ Inv1 th s ∧ Inv3 th s ∧ Inv4 th s ∧ Inv5 th s ∧ FlushBufferCorrect th s ∧
      SeekCorrect th s ∧ SeekEstablishesInv2 th s ∧ Write1Correct th s ∧ Read1Correct th s ∧
      WriteAtMostCorrect th s ∧ ReadCorrect th s ∧ NoThrow th s := by
  intro th s reached
  have inv := BufferedRandomAccessFile.HeadCorrect symbol th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that BufferedrandomaccessfileChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for BufferedRandomAccessFile.
#chain_audit BufferedrandomaccessfileChainSafety certificate BufferedRandomAccessFile
end
