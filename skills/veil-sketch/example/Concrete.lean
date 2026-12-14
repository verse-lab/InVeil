import VeilRefinement.Frontend

/-! Each station has hot and cold lamps on a panel. The recorder samples all
stations in one exposure, including any stations still blank. -/
veil module Thermogram

type station

relation hot : station → Bool
relation cold : station → Bool
relation sampleHot : station → Bool
relation sampleCold : station → Bool

#gen_state

after_init {
  hot S := false
  cold S := false
  sampleHot S := false
  sampleCold S := false
}

action Heat (loc : station) {
  hot loc := true
  cold loc := false
}

action Chill (loc : station) {
  hot loc := false
  cold loc := true
}

action Capture {
  sampleHot S := hot S
  sampleCold S := cold S
}

safety [consistent_sample] ¬ (sampleHot S ∧ sampleCold S)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end Thermogram
