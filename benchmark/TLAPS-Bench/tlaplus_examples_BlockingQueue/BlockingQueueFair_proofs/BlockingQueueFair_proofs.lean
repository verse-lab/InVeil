import VeilRefinement.Frontend

/-! `BlockingQueueFair.tla`.
    The wait sequences encode FIFO notification. The source Spec has no
    temporal fairness condition. -/
veil module BlockingQueueFairConcrete

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
individual waitSeqP : List producer
individual waitSeqC : List consumer

#gen_state

assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

after_init {
  buffer := []
  waitSeqP := []
  waitSeqC := []
}

action Put (p : producer) {
  require p ∉ waitSeqP
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    buffer := buffer ++ [p]
    waitSeqC := waitSeqC.tail
  else
    waitSeqP := waitSeqP ++ [p]
}

action Get (c : consumer) {
  require c ∉ waitSeqC
  if buffer ≠ [] then
    buffer := buffer.tail
    waitSeqP := waitSeqP.tail
  else
    waitSeqC := waitSeqC ++ [c]
}

-- The source bracketed Next allows an unchanged state.
action stutter { pure () }

-- The split model observes the ranges of the two waiter sequences.
ghost relation waitsP (p : producer) := p ∈ waitSeqP
ghost relation waitsC (c : consumer) := c ∈ waitSeqC

ghost relation queueWaiters (oldP : producer → Bool) (oldC : consumer → Bool) :=
  (∀ p, waitsP p ↔ oldP p) ∧ (∀ c, waitsC c ↔ oldC c)

ghost relation queueStep (oldBuffer : List producer) (oldP : producer → Bool)
    (oldC : consumer → Bool) :=
  (buffer = oldBuffer ∧ queueWaiters oldP oldC) ∨
  (∃ p : producer, ¬ oldP p ∧
    ((oldBuffer.length < bufCapacity ∧ buffer = oldBuffer ++ [p] ∧
       (∀ q, waitsP q ↔ oldP q) ∧
       (((∀ c, ¬ oldC c) ∧ (∀ c, ¬ waitsC c)) ∨
        ∃ removed : consumer, oldC removed ∧ (∀ c, waitsC c ↔ oldC c ∧ c ≠ removed))) ∨
     (oldBuffer.length = bufCapacity ∧ buffer = oldBuffer ∧
       (∀ q, waitsP q ↔ oldP q ∨ q = p) ∧ (∀ c, waitsC c ↔ oldC c)))) ∨
  (∃ c : consumer, ¬ oldC c ∧
    ((oldBuffer ≠ [] ∧ buffer = oldBuffer.tail ∧
       (∀ d, waitsC d ↔ oldC d) ∧
       (((∀ p, ¬ oldP p) ∧ (∀ p, ¬ waitsP p)) ∨
        ∃ removed : producer, oldP removed ∧ (∀ p, waitsP p ↔ oldP p ∧ p ≠ removed))) ∨
     (oldBuffer = [] ∧ buffer = oldBuffer ∧
       (∀ d, waitsC d ↔ oldC d ∨ d = c) ∧ (∀ p, waitsP p ↔ oldP p))))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BlockingQueueFairConcrete
