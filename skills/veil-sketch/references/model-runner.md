# Run a Veil model

A run selects a Lean model and a data-only instance. It can also load an
invariant clause file and executable support. The same entry point accepts
benchmark models and scratch models.

```sh
inveil run-model Protocol.lean --invariants candidate-invariants.lean \
  --support Support.lean --cfg instance.toml --max-depth 4
```

The model declares its initialization, transitions, assumptions and properties
in one Veil module and ends its specification with `#gen_spec`. The runner
loads support before extracting the executable model. Support can define
implementations for abstract operations, prove laws, decide bounded predicates
and supply complete candidate enumerations for nondeterministic choices.
It uses the executable-setup rules of the checker. Lean elaborates the
instance and checks the model assumptions before exploration. Imports must be
available in InVeil's Lake project.

```toml
[sorts]
node = { size = 3 }

[constants]
retries = 2
```

A sort can also name a type, for example
`peers = { ref = "OrdList", args = ["node"] }`. The top-level
`instantiation` and `theory` entries can name records or support functions.
A function entry such as
`instantiation = { ref = "Example.configuredSorts", args = ["node"] }`
passes the type `Fin 3` to `Example.configuredSorts`, which provides the
complete instantiation. Define an instantiation factory with Lean `abbrev`
so typeclass synthesis can see each concrete sort. Named implementations of theory fields go in
`[bindings]` and can override fields of a base `theory`.

The checker tool is `run_model(model=..., invariants=..., support=..., cfg=...)`
with Lean paths relative to the package. Pass `cfg` as a relative TOML path
or an object with the same fields.

The runner loads the optional `invariants` file before the model's
`#gen_spec`. The file accepts `invariant` and `derive` declarations, as in
an invariant check. The runner evaluates the added predicates as properties.

BFS, walk and BMC search for reachable violations of the model's `safety` and
`invariant` clauses. A counterexample gives the failing names in `violates`
when available. Read the termination reason and depth bound for the scope of
a run with no counterexample. For these three modes, the search budget
defaults to 5 minutes and can be set to at most 45 minutes with
`minutes` (CLI `--minutes`). Lean has up to 10 additional minutes to prepare
the model before search starts.

Guide a run with `pattern.stages` (action names, optional argument bindings,
and step windows). A named `pattern.goal` asks for that property to fail
after the stages. Guided search checks the returned witness and prefixes for
`safety` clauses even without a goal. Their `safety_violation` gives the first
state index and the failing clause names there, or `null` if all states in
that trace satisfy them. The result status still describes the pattern.
The CLI reads the same run options through `--input` as JSON.
BMC obtains its instance from the solver. For replay, give it the recorded
`trace` and the matching inputs. Use `encoding = "view"` in the options
for a symbolic trace.

Search results report how far the check got.

- `bfs` reports `explored_states`, the number of distinct states discovered,
  and `completed_depth`, the deepest fully explored layer, with initial states
  at depth 0. A timeout uses the last available progress snapshot. For a
  reported violation, `depth` gives the number of steps in its trace, when one
  is available. `exhaustive` identifies a search that reached every state in
  the instance.
- `walk` reports `state_visits`, counting each walk's initial state and each
  successful step, including repeat visits. When concrete state equality is
  available it also reports `distinct_states`. If `distinct_states_capped` is
  true, the distinct count stopped at 100,000 and is a lower bound.
- `bmc` reports `depth_checked`, the deepest depth through which the solver
  ruled out a counterexample, and `depth_bound`, the configured upper bound
  (`max_depth`, CLI `--max-depth`; default 50). `max_depth` applies to BFS and
  BMC only.
  `depth_checked` is `null` when no depth has been ruled out. A counterexample
  or inconclusive query is reported at `depth`.

A result identifies the model, support and clause file by content hash
and reports the Lean instance terms. To use a candidate trace as benchmark
evidence, submit it to `certify_trace` for replay on the recorded model.

The file runner works independently of the benchmark manifest.
`validate-protocol` still uses the validation profiles already recorded in
existing packages. Those packages can drop their separate finite model once
their protocol and support reproduce those checks.
