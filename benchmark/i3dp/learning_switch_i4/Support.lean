/-! Executable support for `LearningSwitchI4.lean`. The model has no theory (no `immutable`
    field, no `assumption`) and no abstract collection sort: its sorts `packet` and `node` are
    instantiated as `Fin` types by `instance.toml`, its relations and functions use Veil's default
    field representations, and every choice (`src P := *`, `dst P := *`, `link N := *` in
    `after_init`) ranges over a finite sort. So Veil's extraction needs nothing from here. -/
