# InVeil

[Check out our website](https://verse-lab.org/InVeil/)

InVeil helps you verify distributed protocols. Give it a [Veil](https://github.com/verse-lab/veil)
model and a property you want to prove. An AI agent searches for a proof,
and Lean and SMT solvers check its reasoning.

## Key features

- **Push-button verification.** InVeil automatically infers invariants to
  prove safety properties and reports any violations it finds.
- **Abstraction through refinement.** InVeil simplifies a complex protocol
  so the agent can focus on what makes it safe. Each refinement proof
  justifies carrying the safety result back to the original model.
- **SMT premise selection.** A single proof step may need only a few facts
  from a large invariant. InVeil selects relevant facts for each SMT query
  to reduce solver timeouts.
- **Typeclass-based encoding.** One model supports both SMT automation and
  Lean proofs. Solvers reason from abstract laws, and Lean proofs can use
  library theorems about concrete data structures.
- **Liveness verification.** InVeil integrates Lentil, a Lean library for
  linear temporal logic, to prove that a protocol eventually makes progress
  under stated fairness assumptions.

## Repository structure

<pre>
InVeil/
├── <a href="benchmark/">benchmark/</a>                  Input models and properties
│   ├── <a href="benchmark/TLAPS-Bench/">TLAPS-Bench/</a>            Veil translations of TLAPS-Bench
│   ├── <a href="benchmark/ablation/">ablation/</a>               Inputs for ablation studies
│   ├── <a href="benchmark/bft/">bft/</a>                    Byzantine fault tolerance
│   └── <a href="benchmark/i3dp/">i3dp/</a>                   Endive and I3DP benchmarks
├── <a href="results/">results/</a>                    Experiment results and Lean proofs
│   ├── <a href="results/bft/">bft/</a>                    Byzantine fault tolerance case studies
│   ├── <a href="results/counterexamples/">counterexamples/</a>        Traces and replay instructions
│   ├── <a href="results/TLAPS-Bench/">TLAPS-Bench/</a>            Main comparison and saved proofs
│   └── <a href="results/ablation/">ablation/</a>               Four ablation studies
├── <a href="skills/">skills/</a>                     Agent instructions
│   ├── <a href="skills/veil-refinement-chain/SKILL.md">veil-refinement-chain/</a>  Abstraction through refinement
│   ├── <a href="skills/veil-invariant-direct/SKILL.md">veil-invariant-direct/</a>  Invariant inference without abstraction
│   └── <a href="skills/veil-temporal/SKILL.md">veil-temporal/</a>          Liveness proofs
├── <a href="src/inveil/">src/inveil/</a>                 Inference pipeline and checker service
│   └── <a href="src/inveil/pipeline/run.py">pipeline/run.py</a>         Driver that starts the inference pipeline
├── <a href="VeilHarness.lean">VeilHarness.lean</a>            SMT premise selection and proof feedback for agents
└── <a href="VeilChain/">VeilChain/</a>                  Safety proofs through abstraction
</pre>

### Benchmarks

1. **[TLAPS-Bench](benchmark/TLAPS-Bench/)** — Veil translations of TLA+ proof tasks.
   See [Allocator](benchmark/README.md#inside-an-example-package) for a guide to the files.
2. **[Byzantine fault tolerance](benchmark/bft/)** — 18 new Veil formalizations
   of BFT protocols and variants, including HotStuff, Tendermint and Mysticeti.
3. **[I3DP and Endive](benchmark/i3dp/)** — Five safety problems translated
   into Veil, covering consensus, reconfiguration and learning switches.
4. **[Liveness examples](benchmark/TLAPS-Bench/README.md#liveness-examples)** —
   A collection of progress properties, from preventing starvation in a ticket
   lock to ensuring that messages eventually arrive.

## Evaluations

### Main result — TLAPS-Bench

InVeil solved **92 of 94 specifications** and found three property violations.
[See the full results](results/TLAPS-Bench/).

### Ablation experiments

1. **[Abstraction](results/ablation/abstraction/).** Compared with plain inference, simplifying the model helped most on large specifications with many implementation details. It enabled the CCF Raft proof, cut HashiCorp Raft costs by **45%**, and added little overhead in most other cases.
2. **[Premise selection and goal framing](results/ablation/premise-selection/).** InVeil selects relevant facts and automatically proves which parts of the state stay unchanged. Across ten tasks, enabling both features saved **14% of agent time** and **10% of tokens**.
3. **[Given invariants](results/ablation/given-invariant/).** How much work remains once the invariant is known? InVeil and the TLAPS harness both proved all ten supplied invariants, with InVeil costing **40% less** overall.
4. **[LTL library](results/ablation/ltl-library/).** All four library configurations solved the same five liveness tasks. Using Lentil’s theorems and proof tactics together reduced **time by 36%** and **cost by 34%** compared with syntax alone.

### Liveness

InVeil proved **35 temporal goals** across **22 TLAPS-Bench specifications** and
found a [counterexample to commit liveness](results/counterexamples/etcd-raft/)
in the etcd Raft specification.

### Byzantine fault tolerance (BFT)

InVeil proved safety for nine models and found
violations in the PBFT and Tenderbake TLA+ models. [All 11 case studies](results/bft/)

## Set up InVeil

Start with a Git clone and run the commands below from the repository root.
Install [elan](https://github.com/leanprover/elan) for Lean, Node.js 22.12+
with npm, a C toolchain, curl, tar, xz and unzip.

**Build the checker.** Lake downloads the dependencies pinned in
[lake-manifest.json](lake-manifest.json). These include [Veil](https://github.com/verse-lab/veil/tree/inveil)
and [smgmt](https://github.com/verse-lab/smgmt/tree/lean-v4.35.0) for Lean 4.35.

```sh
lake exe cache get
lake build VeilHarness VeilHarness.PlainGrind VeilRefinement VeilChain
```

## How to read and replay the proofs

Both examples use Lean and Lake. You can check them without Python, an agent
or an API key. The `-Kreplay=true` option doubles the proof time limits.
Use `-R` to refresh Lake's cached configuration when switching replay mode on or off.

### Safety through refinement — Termination Detection

The [Termination Detection benchmark](benchmark/TLAPS-Bench/tlaplus_examples_Termination/Termination_proof.lean#L65-L66)
asks whether a detector can declare termination while a message is still in transit.
The final theorem in [Safety.lean](results/TLAPS-Bench/proofs/termination-detection-chain/Safety.lean#L24-L46)
rules this out for every reachable state and proves that no action can throw an exception.

The proof uses one refinement step.
[V1.lean](results/TLAPS-Bench/proofs/termination-detection-chain/V1.lean#L35-L40)
adds a ghost clock to track the order in which processes become active.
[ActivationOrder.lean](results/TLAPS-Bench/proofs/termination-detection-chain/Steps/ActivationOrder.lean#L29-L31)
lets us transfer the safety proof back to the [original model](results/TLAPS-Bench/proofs/termination-detection-chain/Original.lean).

```sh
lake -R -Kreplay=true build results/TLAPS-Bench/proofs/termination-detection-chain/Safety.lean
```

### Liveness — Ticket lock

Mutual exclusion alone still allows a thread to wait forever.
The [ticket lock benchmark](benchmark/TLAPS-Bench/ivy_examples_ticket/ivy_examples_ticket.lean#L50-L54)
asks whether every waiting thread eventually enters the critical section
under weak fairness. The `NonStarvation` proof in
[Liveness.lean](results/TLAPS-Bench/proofs/ticket-lock/Liveness.lean#L114)
counts how many tickets must be served before the waiting thread gets its turn.

```sh
lake -R -Kreplay=true lean results/TLAPS-Bench/proofs/ticket-lock/Liveness.lean
```

Large proofs can time out on macOS, so we recommend replaying them on Ubuntu
with [the configuration we used for verification](results/TLAPS-Bench/README.md#main-comparison-settings).

## Run inference

Install Python 3.11 or newer, or Python 3.10 with `tomli`. On Linux, install
bubblewrap and enable unprivileged user namespaces. Then install Lean Beam and precompile
the native checker dependencies before starting a timed run.

```sh
./scripts/install-lean-beam
./inveil native-setup
```

**Connect an agent.** Install [Claude Code](https://claude.com/product/claude-code) 2.1.284 or later
and set `ANTHROPIC_API_KEY` or `CLAUDE_CODE_OAUTH_TOKEN` in your environment.
Agent runs use your account and may incur charges.

**Set up the agent sandbox.** On Linux, install `socat` and `ripgrep` first.
The two checks below verify your tools and the agent's access restrictions.

```sh
npm install -g @anthropic-ai/sandbox-runtime
./inveil doctor
./inveil sandbox-check
```

### Starting from examples

Run the [Lock benchmark](benchmark/TLAPS-Bench/tlaplus_examples_locks_auxiliary_vars/Lock/)
to prove mutual exclusion. This example sets a 20-minute budget.
The default is six hours with `high` effort.

```sh
python3 scripts/infer benchmark/TLAPS-Bench/tlaplus_examples_locks_auxiliary_vars/Lock \
  --output ~/inveil-runs/lock --total-minutes 20
```

Use a new output directory for each run. To see the verdict, time and cost, run

```sh
./inveil report-run ~/inveil-runs/lock
```

If InVeil proves mutual exclusion, open
`~/inveil-runs/lock/Proofs/LocksAuxiliaryVarsLock/Safety.lean` to read the proof.

### Starting from your own model

Use a self-contained Lean file with one `veil module`, a named property
and `#gen_spec` on its own line.

```sh
python3 scripts/infer MyProtocol.lean
```
