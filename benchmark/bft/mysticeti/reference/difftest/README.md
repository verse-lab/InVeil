# Differential test against lean-dag

Inputs of the differential test of PORTING_NOTES.md ("Validation: differential test").

- `gen_dags.py [per-config]` writes `dags.json` and `DagData.lean` (the DAGs as a Lean literal):
  lean-dag's own `U7`/`V7`, the mutation witness, and random valid DAGs (seeded).
- lean-dag side, in a clone of gdanezis/lean-dag at `48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa`
  (after `lake exe cache get` and `lake build LeanDag.Mysticeti.Rule LeanDag.Scheme.Model.TryDecide
  LeanDag.Scheme.Model.LeastSel LeanDag.Scheme.Equiv.Proof LeanDag.Scheme.Loop.Proof`):
  `cat LeanDagHeader.lean.in DagData.lean LeanDagBody.lean.in > MystDiff/Diff.lean`, append
  `#eval main`, run `lake env lean MystDiff/Diff.lean > leandag_out.txt`.
- Veil side, in InVeil: `cat VeilHeader.lean.in DagData.lean VeilBody.lean.in > VeilDiff.lean`,
  append `#eval VeilDiff.main`, insert `Support.lean` and `VeilDiff.lean` after the
  `-- INVEIL_CHECK` line of a copy of `Mysticeti.lean`, run it with `lake env lean`, keep the lines
  starting `{"dag"` as `veil_out.txt`.
- `python3 compare.py DIR` compares `DIR/leandag_out.txt` with `DIR/veil_out.txt` slot by slot.
