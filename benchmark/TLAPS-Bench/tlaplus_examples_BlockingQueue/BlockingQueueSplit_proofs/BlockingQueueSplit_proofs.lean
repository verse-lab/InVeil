import VeilRefinement.Frontend

/-! Translation of `BlockingQueueSplit_proofs/BlockingQueueSplit.tla`
    (`Spec`) and of `A!Invariant`, where
    `A == INSTANCE BlockingQueue WITH waitSet <- (waitSetC \cup waitSetP)`
    (`BlockingQueueSplit_proofs/BlockingQueue.tla`), as asserted by
    `BlockingQueueSplit_proofs.tla`.

    `Producers` and `Consumers` are disjoint sorts. `waitSetP` only ever
    receives producers (`Put(p, p)`) and `waitSetC` only consumers (`Get(c)`),
    so each is a relation over its own sort. `buffer : Seq(Producers)` is a list. -/
veil module BlockingQueueSplitConcrete

type producer
type consumer

immutable individual bufCapacity : Nat

individual buffer : List producer
relation waitSetP : producer → Bool
relation waitSetC : consumer → Bool

#gen_state

-- `ASSUME Assumption`
assumption [producers_nonempty] ∃ p : producer, p = p
assumption [consumers_nonempty] ∃ c : consumer, c = c
assumption [buf_capacity_positive] bufCapacity > 0

-- `Init == buffer = <<>> /\ waitSetC = {} /\ waitSetP = {}`
after_init {
  buffer := []
  waitSetP P := false
  waitSetC C := false
}

-- `\E p \in Producers : Put(p, p)`
action Put (p : producer) {
  require ¬ waitSetP p
  require buffer.length ≤ bufCapacity
  if buffer.length < bufCapacity then
    -- `buffer' = Append(buffer, p)`
    buffer := buffer ++ [p]
    -- `NotifyOther(waitSetC)`: remove some element if non-empty
    if x :| waitSetC x then
      waitSetC x := false
  else
    -- `Len(buffer) = BufCapacity /\ Wait(waitSetP, p)`
    waitSetP p := true
}

-- `\E c \in Consumers : Get(c)`
action Get (c : consumer) {
  require ¬ waitSetC c
  if buffer ≠ [] then
    -- `buffer' = Tail(buffer)`
    buffer := buffer.tail
    -- `NotifyOther(waitSetP)`
    if x :| waitSetP x then
      waitSetP x := false
  else
    -- `buffer = <<>> /\ Wait(waitSetC, c)`
    waitSetC c := true
}

-- The source bracketed Next allows an unchanged state.
action stutter { pure () }

-- `A!Invariant == (waitSetC \cup waitSetP) # (Producers \cup Consumers)`
safety [Invariant]
  ¬ ((∀ p : producer, waitSetP p) ∧ (∀ c : consumer, waitSetC c))

ghost relation queueWaiters (oldP : producer → Bool) (oldC : consumer → Bool) :=
  (∀ p, waitSetP p ↔ oldP p) ∧ (∀ c, waitSetC c ↔ oldC c)

ghost relation queueStep (oldBuffer : List producer) (oldP : producer → Bool)
    (oldC : consumer → Bool) :=
  (buffer = oldBuffer ∧ queueWaiters oldP oldC) ∨
  (∃ p : producer, ¬ oldP p ∧
    ((oldBuffer.length < bufCapacity ∧ buffer = oldBuffer ++ [p] ∧
       (∀ q, waitSetP q ↔ oldP q) ∧
       (((∀ c, ¬ oldC c) ∧ (∀ c, ¬ waitSetC c)) ∨
        ∃ removed : consumer, oldC removed ∧ (∀ c, waitSetC c ↔ oldC c ∧ c ≠ removed))) ∨
     (oldBuffer.length = bufCapacity ∧ buffer = oldBuffer ∧
       (∀ q, waitSetP q ↔ oldP q ∨ q = p) ∧ (∀ c, waitSetC c ↔ oldC c)))) ∨
  (∃ c : consumer, ¬ oldC c ∧
    ((oldBuffer ≠ [] ∧ buffer = oldBuffer.tail ∧
       (∀ d, waitSetC d ↔ oldC d) ∧
       (((∀ p, ¬ oldP p) ∧ (∀ p, ¬ waitSetP p)) ∨
        ∃ removed : producer, oldP removed ∧ (∀ p, waitSetP p ↔ oldP p ∧ p ≠ removed))) ∨
     (oldBuffer = [] ∧ buffer = oldBuffer ∧
       (∀ d, waitSetC d ↔ oldC d ∨ d = c) ∧ (∀ p, waitSetP p ↔ oldP p))))

temporal (only := verify) [Implements]
  ⌜ buffer = [] ∧ (∀ p : producer, ¬ waitSetP p) ∧ (∀ c : consumer, ¬ waitSetC c) ⌝ ∧
  ∀ oldBuffer : List producer, ∀ oldP : producer → Bool, ∀ oldC : consumer → Bool,
    □ (⌜ buffer = oldBuffer ∧ queueWaiters oldP oldC ⌝ → ◯ ⌜ queueStep oldBuffer oldP oldC ⌝)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BlockingQueueSplitConcrete
