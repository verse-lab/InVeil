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
import VeilChain
import ShrinkVCPremises

/-! Translation of `spanning_proof/spanning.tla` (re-exported by
    `spanning_proofDefs.tla`) and its `SntMsg` property, asserted as theorem
    `SntMsgInv` in `spanning_proof.tla`.

    `NoPrnt \notin Proc` is a sentinel: `prnt[i]` is `prntOf i` plus the flag
    `prntSet i` (false = `NoPrnt`). The spec never assumes `root \in Proc`,
    so `root` is a `proc` plus the immutable flag `rootInProc`; `i = root`
    for `i \in Proc` becomes `rootInProc ∧ i = root`. -/

veil module Spanning

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type proc

-- CONSTANTS Proc, NoPrnt, root, nbrs
immutable individual root : proc
immutable individual rootInProc : Bool
-- nbrs \subseteq Proc \X Proc (by sort)
immutable relation nbrs : proc → proc → Bool

-- prnt : Proc -> Proc \cup {NoPrnt}
function prntOf : proc → proc
relation prntSet : proc → Bool
relation rpt : proc → Bool
-- msg \subseteq Proc \X Proc
relation msg : proc → proc → Bool

#gen_state

-- `i = root` for `i \in Proc`.
ghost relation isRoot (i : proc) := rootInProc ∧ i = root

-- `i # root /\ prnt[i] = NoPrnt /\ <<j, i>> \in msg`, the `IF` test of `Next`.
ghost relation adopt (i : proc) (j : proc) :=
  ¬ isRoot i ∧ ¬ prntSet i ∧ msg j i

-- Init: prnt = [i |-> NoPrnt], rpt = [i |-> FALSE], msg = {}
after_init {
  -- A hidden parent payload is irrelevant while the sentinel flag is false.
  prntOf I := root
  prntSet I := false
  rpt I := false
  msg I J := false
}

/-! `Next == \E i, j \in Proc : IF adopt(i, j) THEN Update(i, j)
    ELSE Send(i) \/ Parent(i) \/ UNCHANGED <<prnt, msg, rpt>>`.
    One action per non-stuttering branch; the `ELSE` actions carry
    `¬ adopt i j` for their own `j`. -/

action Update (i : proc) (j : proc) {
  require adopt i j
  prntOf i := j
  prntSet i := true
}

-- Send(i) == \E k \in Proc : CanSend(i, k) /\ <<i, k>> \notin msg /\ ...
-- CanSend(i, k) == <<i, k>> \in nbrs /\ (i = root \/ prnt[i] # NoPrnt)
action Send (i : proc) (j : proc) (k : proc) {
  require ¬ adopt i j
  require nbrs i k ∧ (isRoot i ∨ prntSet i)
  require ¬ msg i k
  msg i k := true
}

-- Parent(i) == prnt[i] # NoPrnt /\ ~ rpt[i] /\ rpt' = [rpt EXCEPT ![i] = TRUE]
action Parent (i : proc) (j : proc) {
  require ¬ adopt i j
  require prntSet i ∧ ¬ rpt i
  rpt i := true
}

-- SntMsg == \A i \in Proc :
--   (i # root /\ prnt[i] = NoPrnt => \A j \in Proc : <<i, j>> \notin msg)
safety [SntMsg]
  ∀ i, (¬ isRoot i ∧ ¬ prntSet i) → ∀ j, ¬ msg i j

-- The build's draft invariant
-- Supporting clauses for SntMsg on version 0 (the target).
-- SntMsg itself looks inductive alone: Update sets prntSet i, Send requires
-- isRoot i ∨ prntSet i before writing msg i k, Parent writes only rpt.

-- Parent i requires prntSet i before setting rpt i; prntSet is never reset.
invariant [RptImpPrnt] ∀ I, rpt I → prntSet I

-- Update i j requires ¬ isRoot i before setting prntSet i; isRoot is immutable.
invariant [PrntNotRoot] ∀ I, prntSet I → ¬ isRoot I

-- Update i j requires msg j i and sets prntOf i := j; msg only grows.
invariant [PrntMsg] ∀ I, prntSet I → msg (prntOf I) I

-- Send i j k requires nbrs i k before setting msg i k.
invariant [MsgNbrs] ∀ I J, msg I J → nbrs I J
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/spanning-tree-spanning-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Spanning
