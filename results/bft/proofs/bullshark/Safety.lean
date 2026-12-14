import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.bullshark.Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Bullshark

section
open Classical Bullshark
open TLA

variable (proc procSet rnd wave block vertex vset bseq wseq : Type)
  [Inhabited proc] [Inhabited procSet] [Inhabited rnd]
  [Inhabited wave] [Inhabited block] [Inhabited vertex]
  [Inhabited vset] [Inhabited bseq] [Inhabited wseq]
  [TLA.FinSet proc procSet]
  [TSet vertex vset]
  [TLA.LawfulTSet vertex vset]
  [TLA.TSeq block bseq]
  [TLA.TSeq wave wseq]

local notation "OriginalSystem" => relationalTransitionSystem proc procSet rnd wave block vertex
  vset bseq wseq

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTBullsharkSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      DagConsistency th s ∧ LeaderConsistency th s ∧ LeaderMonotonicity th s ∧ NoThrow th s :=
      by
  intro th s reached
  have inv := Bullshark.HeadCorrect proc procSet rnd wave block vertex vset bseq wseq th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that BFTBullsharkSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Bullshark.
#chain_audit BFTBullsharkSafety certificate Bullshark
end
