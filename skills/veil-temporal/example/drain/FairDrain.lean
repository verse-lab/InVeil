import Veil

veil module FairDrain
individual fuel : Nat
#gen_state
after_init { fuel := 9 }
action consume {
  require fuel > 0
  fuel := fuel - 2
}
action pause { pure () }
temporal (only := verify) [drained] 𝒲ℱ consume → ◇ ⌜ fuel = 0 ⌝
-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end FairDrain
