-- The MC_parity instance uses IDs 0..4 and the constant hash 0.
-- See PORTING_NOTES.md for the paired TLC search and its depth convention.
#model_check {
  node := Fin 5
  config := configuredSorts.config
  baker := configuredSorts.baker
  chain := configuredSorts.chain
  event := configuredSorts.event
  pending := configuredSorts.pending
  proposal := configuredSorts.proposal
  proposals := configuredSorts.proposals
  votes := configuredSorts.votes
} { cfg := configuredConfig 0 } (maxDepth := 5) (sequential := true)
