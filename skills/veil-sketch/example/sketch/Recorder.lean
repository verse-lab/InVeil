import VeilRefinement.Frontend

veil module RecorderSketch

individual hot : Bool
individual cold : Bool
individual sampleHot : Bool
individual sampleCold : Bool
individual previousHot : Bool
individual captured : Bool

#gen_state

after_init {
  hot := false
  cold := false
  sampleHot := false
  sampleCold := false
  previousHot := false
  captured := false
}

-- The panel promises exclusive lamp readings. The recorder frame keeps the sample.
action env (h c : Bool) {
  require ¬ (h ∧ c)
  hot := h
  cold := c
  captured := false
}

action Capture {
  previousHot := hot
  captured := true
  sampleHot := hot
  sampleCold := cold
}

safety [consistent_sample] ¬ (sampleHot ∧ sampleCold)
safety [capture_guarantee] captured → sampleHot = previousHot

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end RecorderSketch
