import VeilRefinement.Frontend

veil module TwoThreadMutex

enum tid = {A, B}
enum phase = {Waiting, Holding, Terminated}

individual lock : Bool
function threads : tid → phase

#gen_state

after_init {
  lock := false
  threads T := Waiting
}

action Acquire (t : tid) {
  require ¬ lock
  require threads t = Waiting
  lock := true
  threads t := Holding
}

action Release (t : tid) {
  require threads t = Holding
  lock := false
  threads t := Terminated
}

-- [Next]_vars admits stuttering at every state.
action stutter { pure () }

-- Acquire and Release always change the selected thread's phase, so their
-- labels coincide with the corresponding nonstuttering action predicates.
temporal [Liveness]
  (∀ t : tid, 𝒲ℱ (Acquire t) ∧ 𝒲ℱ (Release t)) →
    ◇ ⌜ ∀ t : tid, threads t = Terminated ⌝

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TwoThreadMutex
