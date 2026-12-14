# LTL library

We ran one agent without subagents on five [liveness tasks](../../../benchmark/ablation/liveness/),
using a fixed invariant and four configurations of [Lentil](https://github.com/verse-lab/Lentil).

**All four configurations solved all five tasks.** The full library used
36% less time than syntax alone. FLASH accounted for most of the savings.

| Specification | Full | No theorems | No proof mode | Syntax only |
| --- | --- | --- | --- | --- |
| FLASH Cache coherence | [$6.85 · 36.3 min](proofs/flash-cache-coherence-ltl-full) | [$8.37 · 49.8 min](proofs/flash-cache-coherence-ltl-no-theorems) | [$17.33 · 70.2 min](proofs/flash-cache-coherence-ltl-no-proof-mode) | [$18.57 · 119.8 min](proofs/flash-cache-coherence-ltl-syntax-only) |
| Ivy TLB | [$18.41 · 62.9 min](proofs/ivy-tlb-ltl-full) | [$22.90 · 60.9 min](proofs/ivy-tlb-ltl-no-theorems) | [$20.84 · 57.4 min](proofs/ivy-tlb-ltl-no-proof-mode) | [$22.70 · 56.6 min](proofs/ivy-tlb-ltl-syntax-only) |
| Hybrid reliable broadcast | [$6.45 · 19.1 min](proofs/hybrid-reliable-broadcast-ltl-full) | [$10.54 · 23.6 min](proofs/hybrid-reliable-broadcast-ltl-no-theorems) | [$8.06 · 21.3 min](proofs/hybrid-reliable-broadcast-ltl-no-proof-mode) | [$9.76 · 23.0 min](proofs/hybrid-reliable-broadcast-ltl-syntax-only) |
| Alternating-bit protocol | [$9.62 · 30.1 min](proofs/alternating-bit-protocol-ltl-full) | [$9.33 · 28.8 min](proofs/alternating-bit-protocol-ltl-no-theorems) | [$11.83 · 32.7 min](proofs/alternating-bit-protocol-ltl-no-proof-mode) | [$10.73 · 30.4 min](proofs/alternating-bit-protocol-ltl-syntax-only) |
| Peterson | [$4.23 · 11.4 min](proofs/peterson-ltl-full) | [$5.01 · 12.8 min](proofs/peterson-ltl-no-theorems) | [$6.94 · 20.8 min](proofs/peterson-ltl-no-proof-mode) | [$7.30 · 19.7 min](proofs/peterson-ltl-syntax-only) |
| **Total** | **5/5 solved · USD 45.56 · 159.8 min** | **5/5 solved · USD 56.15 · 175.9 min** | **5/5 solved · USD 65.00 · 202.4 min** | **5/5 solved · USD 69.06 · 249.5 min** |

## Experiment settings

Each configuration ran once per task. The agent’s instructions omitted
the features removed from that configuration.

| Configuration | What remained of the library |
| --- | --- |
| Full | The whole library. |
| No theorems | The temporal operators and the proof mode. Most LTL theorems were removed, including every rule for leads-to and fairness. |
| No proof mode | The temporal operators and the LTL theorems. The agent wrote proofs directly in Lean without the temporal proof tactics. |
| Syntax only | The syntax and definitions of the temporal operators. |

[Build the reduced configurations](../../../benchmark/ablation/liveness/README.md#configurations)
