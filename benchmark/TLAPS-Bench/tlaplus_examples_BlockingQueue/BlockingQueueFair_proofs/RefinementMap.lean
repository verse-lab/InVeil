-- The TLA+ range of each notification queue is its wait set.
refinement_map SplitSpec {
  sorts
    producer := producer
    consumer := consumer
  theory_map th => { bufCapacity := th.bufCapacity }
  state_map c => {
    buffer := c.buffer
    waitSetP := fun p => decide (p ∈ c.waitSeqP)
    waitSetC := fun p => decide (p ∈ c.waitSeqC)
  }
}
