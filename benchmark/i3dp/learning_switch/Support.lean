/-! Executable support for `LearningSwitch.lean`. The model has one sort, `node`, no theory and no
    assumptions, and its two fields are relations over `node`, which Veil stores and enumerates
    itself; the instance (`instance.toml`) takes `node := Fin 2` for TLC's `Node = {n1, n2}`
    (`reference/tlc/MC_n2.cfg`). Nothing else needs an executable interpretation, a decision
    procedure or a candidate list, so this file declares nothing. -/
