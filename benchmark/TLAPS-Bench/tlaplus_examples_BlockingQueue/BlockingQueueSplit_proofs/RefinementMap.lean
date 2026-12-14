-- Membership in the union of two sets over disjoint sorts.
refinement_map Implements {
  sorts
    producer := producer
    consumer := consumer
  theory_map th => { bufCapacity := th.bufCapacity }
  state_map c => { buffer := c.buffer, waitP := c.waitSetP, waitC := c.waitSetC }
}
