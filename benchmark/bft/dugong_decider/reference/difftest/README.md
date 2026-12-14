# Differential test against lean-dag

Inputs of the differential test of PORTING_NOTES.md ("Validation").

## Data

`gen_dags.py PER OUT [MODE]` writes `OUT/dags.json` and the DAGs as Lean literals
(`DagData.lean`, and `DagData_NN.lean` chunks); each data file also sets `dagsOnlyDfs`, which makes
both sides run only the depth-first vote.

- no mode, `PER = 1`: round r2, the three Blue Bottle witnesses (`witnesses()`) and seeded random
  DAGs for every row and committee of `configs()`, chunks of three. (In the run reported, the tie
  witness ran as a separate chunk and the chunks of the deep rows 08, 10, 12 and 14 ran on the
  lean-dag side with `dagsOnlyDfs := true`, the Veil side's output filtered to the depth-first
  vote; lean-dag's `leastSel` recomputes a history per vote.)
- `buffer`, `PER = 2`: round r3, the buffer-round rows of `configs_buffer()`, `R = 2W − 1`, views
  that are histories of top blocks, depth-first vote only, chunks of two.
- `buffer2`, `PER = 3`: round r3b, as `buffer` with one more round.
- `bufwit`: the four Mahi-Mahi witnesses of `buffer_witness()`.
- `gaps`: the five witnesses of `gap_witnesses()`.
- `build_hyp.py OUT`: the hypothesis-mutant data (the link and skip witnesses, each with its row
  and with the mutated row `blueBottlePS_link2` or `blueBottlePS_skip4`).

## Running

- lean-dag side, in the clone of gdanezis/lean-dag at `48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa`
  (after `lake exe cache get` and `lake build LeanDag.Scheme.Helpers.VotedBlock
  LeanDag.Scheme.Sufficiency.Proof LeanDag.Scheme.Safety.Proof LeanDag.Scheme.Loop.Proof
  LeanDag.Scheme.Model.TryDecide LeanDag.Scheme.Model.LeastSel`):
  `cat LeanDagHeader.lean.in DagData_NN.lean LeanDagBody.lean.in > LD.lean`, append `#eval main`,
  and run `lake env lean /path/to/LD.lean > ld_NN.txt` from the clone (the file may live outside
  it). The header also checks that `Sufficiency.coveredAgree` applies at the model's validity
  `ValidAt q Clause.none`.
- Veil side, in InVeil: `cat VeilHeader.lean.in DagData_NN.lean VeilBody.lean.in > vd.lean`, append
  `#eval VeilDiff.main`, insert `Support.lean` and then `vd.lean` after the `-- INVEIL_CHECK` line of
  a copy of `DugongDecider.lean`, and run it with `lake env lean` (`veil_NN.txt`).
- `cat ld_*.txt > leandag_out.txt; cat veil_*.txt > veil_out.txt`, then `python3 compare.py DIR`
  compares the two slot by slot, and `python3 agree_check.py DIR` lists, per side, the slots that
  two views decide differently.
- Mutants: a Veil-only mutant edits the Veil side's `Support.lean` (PORTING_NOTES.md lists the
  edits) and is compared with the unmutated lean-dag output: `python3 fieldsum.py ld.txt veil.txt`
  counts the mismatches by field. The hypothesis mutants run `build_hyp.py`'s data on both sides.
