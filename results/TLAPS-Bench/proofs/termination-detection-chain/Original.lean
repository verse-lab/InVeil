import VeilRefinement.Frontend

/-! Translation of `Termination_proof/Termination.tla`
    (re-exported by `Termination_proofDefs.tla`) and its `Safety` property,
    asserted in `Termination_proof.tla`.

    `P` is the uninterpreted sort `proc`; the `P \X P`-indexed counters are
    binary `Int` functions; `visited \subseteq P` is a relation. `process`'s
    `\E Q \in SUBSET (P \ {self})` is a higher-order choice of a
    `proc → Bool` predicate, intersected with `≠ self`. -/

veil module Termination_v0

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
}

-- daemon, `THEN` branch: visited # P \/ ~ Consistent(P), then
-- `\E p \in P` snapshots row/column `p`.
action daemonVisit (p : proc) {
  require (∃ x, ¬ visited x) ∨ ¬ (∀ a b, ds a b = dr a b)
  ds A B := if A = p then s A B else ds A B
  dr A B := if B = p then r A B else dr A B
  visited p := true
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

#gen_spec

#register_module

end Termination_v0
