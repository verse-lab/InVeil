-- The search on FiniteInst.lean: tlc.cfg's instance (the types and functions
-- FiniteInst.lean defines, its theory `finiteTheory`), to depth 11, TLC's
-- (tlc-reference.json of ../HashicorpRaft). `concrete.finite.profile` of
-- inference.json: `inveil validate-protocol` splices it at the model's check
-- marker. FiniteInst.lean itself builds the executable model
-- (`#refinement_partial_executable`) and proves the assumptions of
-- `finiteTheory` (`#assumptions_hold_for`), so this search evaluates none.
set_option veil.violationIsError false in
#model_check {} { finiteTheory with } (maxDepth := 11) (parallelCfg := some { numSubTasks := 12 })
