# Ben-Or's Byzantine consensus (1983)

Prove agreement for Ben-Or's randomized Byzantine consensus protocol: no two
correct replicas decide different values.

`N` replicas, at most `T` of them Byzantine (`N > 5T`), run asynchronous
rounds of two message exchanges. In step 1 a replica broadcasts its value. In
step 2 it waits for `N - T` step-1 messages and proposes a value `v` (a `D`
message) if more than `(N + T) / 2` of them carry `v`, and sends `?` (a `Q`
message) otherwise. In step 3 it waits for `N - T` step-2 messages: it adopts
`v` if at least `T + 1` propose `v`, decides `v` if more than `(N + T) / 2` do,
and otherwise picks a value at random. The faulty replicas inject arbitrary
messages of both kinds in any round. The coin is modelled as a
nondeterministic choice, so the model covers safety only.

## Source

[`BenOr83.lean`](BenOr83.lean) translates Igor Konnov's TLA+ specification
`Ben_or83.tla` from
[konnov/apalache-examples](https://github.com/konnov/apalache-examples/tree/af360379b7cbcd1e16c1a801ff8ac64eb9aca038/ben-or83)
at `af360379b7cbcd1e16c1a801ff8ac64eb9aca038` (MIT; copied verbatim under
[`reference/`](reference/SOURCE.md)). The protocol is from M. Ben-Or,
*Another advantage of free choice: completely asynchronous agreement
protocols* (extended abstract), PODC 1983.
The property is the specification's `AgreementInv`.

The model adds one assumption the specification leaves out, `F ≤ T` (at most
`T` replicas are actually faulty). [PORTING_NOTES.md](PORTING_NOTES.md)
records this and the other translation decisions, the SMT comparison with
TLAPS, and the state counts compared with TLC.

The validation profile is N = 3, T = 0, F = 0, which closes in seconds. A
fault-tolerant instance, N = 6, T = 1, F = 1 with the faulty replica silent,
closes on both checkers with identical levels and reaches the branches the
profile does not (the `?` message, the coin, the round bound); it runs on a
copy of the model without the faulty step (see the porting notes).

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/ben_or83/inference.json
./inveil check-invariants benchmark/bft/ben_or83/inference.json concrete   # not_inductive
./inveil run-model benchmark/bft/ben_or83/BenOr83.lean \
  --support benchmark/bft/ben_or83/Support.lean \
  --cfg benchmark/bft/ben_or83/instance.toml --mode bfs
```
