import VeilRefinement.Frontend

/-! Translation of `spanning_proof/spanning.tla` (re-exported by
    `spanning_proofDefs.tla`) and its `SntMsg` property, asserted as theorem
    `SntMsgInv` in `spanning_proof.tla`.

    `NoPrnt \notin Proc` is a sentinel: `prnt[i]` is `prntOf i` plus the flag
    `prntSet i` (false = `NoPrnt`). The spec never assumes `root \in Proc`,
    so `root` is a `proc` plus the immutable flag `rootInProc`; `i = root`
    for `i \in Proc` becomes `rootInProc ∧ i = root`. -/
veil module SpanningConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpanningConcrete
