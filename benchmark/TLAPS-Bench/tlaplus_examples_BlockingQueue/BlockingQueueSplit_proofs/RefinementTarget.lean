import VeilRefinement.Frontend

/-! Translation of `BlockingQueue_proofs/BlockingQueue.tla`
    (`Spec`, `Invariant`), as re-exported by `BlockingQueue_proofsDefs.tla` and
    asserted by `BlockingQueue_proofs.tla`.

    `Producers` and `Consumers` are disjoint (`ASSUME Assumption`), so they
    become two sorts and `waitSet \subseteq Producers \cup Consumers` is split
    into one relation per sort. `buffer : Seq(Producers)` is a list. -/
veil module BlockingQueueConcrete

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
-- `waitSet`, split by sort: `waitP p` is `p \in waitSet`, `waitC c` is `c \in waitSet`.
relation waitP : producer → Bool
relation waitC : consumer → Bool

#gen_state

-- `ASSUME Assumption`
assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

-- `Init == buffer = <<>> /\ waitSet = {}`
after_init {
  buffer := []
  waitP P := false
  waitC C := false
}

-- `\E p \in Producers : Put(p, p)`
action Put (p : producer) {
  require ¬ waitP p
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    -- `buffer' = Append(buffer, p)`
    buffer := buffer ++ [p]
    -- `NotifyOther(Consumers)`
    if t :| waitC t then
      waitC t := false
  else
    -- `Len(buffer) = BufCapacity /\ Wait(p)`
    waitP p := true
}

-- `\E c \in Consumers : Get(c)`
action Get (c : consumer) {
  require ¬ waitC c
  if buffer ≠ [] then
    -- `buffer' = Tail(buffer)`
    buffer := buffer.tail
    -- `NotifyOther(Producers)`
    if t :| waitP t then
      waitP t := false
  else
    -- `buffer = <<>> /\ Wait(c)`
    waitC c := true
}

-- `Invariant == waitSet # (Producers \cup Consumers)`
safety [Invariant]
  ¬ ((∀ p : producer, waitP p) ∧ (∀ c : consumer, waitC c))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BlockingQueueConcrete
