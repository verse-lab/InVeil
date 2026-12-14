# Ablation experiments

1. **[Abstraction](abstraction/)** — The refinement chain solved 10 cases and plain inference solved 9.
2. **[Premise selection and goal framing](premise-selection/)** — Enabling both features reduced total agent time by 14%.
3. **[Given invariant](given-invariant/)** — Both tools proved all 10 invariants. InVeil cost 40% less than the TLAPS harness.
4. **[LTL library](ltl-library/)** — The full library used 36% less agent time than syntax alone.

## Common settings

All four studies used AWS EC2 `r8i.4xlarge` instances, Claude Opus 5.5
with `max` effort and a 12-hour limit per run. Prover subagents, when
enabled, used Sonnet 5.5 or Opus 5.5 with `high` effort.

The abstraction and premise selection studies share ten refinement chain
runs with [TLAPS-Bench](../TLAPS-Bench/).

<details>
<summary>InVeil command-line options for reproducing the studies</summary>

To reproduce the InVeil settings, pass `--total-minutes 720 --effort max`
after the model path. Use `--pipeline direct` for plain
inference and supplied invariants, and `--pipeline chain` for abstraction.
To disable both premise selection and goal framing, add
`--smt-premise-selection-off --goal-framing-off` to the chain run.

</details>
