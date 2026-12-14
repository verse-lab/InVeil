import VeilRefinement.Frontend

/-! Translation of HourClock_proof/HourClock.tla
    (with HourClock_proofDefs.tla and HourClock_proof.tla). Target: `HCini_Invariant == HC => []HCini`. -/
veil module SpecifyingSystemsComposingHourClockConcrete

-- `hr` is a TLA+ natural; `Int` keeps `hr \in 1..12` a real (violable) range.
individual hr : Int

#gen_state

-- HCini == hr \in (1 .. 12)
after_init {
  let initialHour : Int :| 1 ≤ initialHour ∧ initialHour ≤ 12
  hr := initialHour
}

-- HCnxt == hr' = IF hr # 12 THEN hr + 1 ELSE 1
action HCnxt {
  hr := if hr ≠ 12 then hr + (1 : Int) else (1 : Int)
}

safety [HCini]
  1 ≤ hr ∧ hr ≤ 12

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsComposingHourClockConcrete
