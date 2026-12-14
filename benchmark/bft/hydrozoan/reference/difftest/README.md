# Differential test inputs

Inputs of the differential test of PORTING_NOTES.md ("Differential test"), which compares the
package's executable decision relation (`Support.lean`) with the source's own definitions
(`Model/*.lean` of the Hydrozoan formalisation, SOURCE.md) on the same configurations.

- `gen_dags.py SEED COUNT > random.json`: random valid configurations (universe and views) over
  several fault settings (Byzantine and crashed replicas, slack), with Byzantine equivocation and
  sub-views. The run used `gen_dags.py 7 100`.
- `fixed_dags.py > fixed.json`: the non-vacuity universes `U5` and `UW`, and the mutation
  witness `MW`.
- The input file of the run is `fixed.json` followed by `random.json` (103 configurations).

## The harness

The harness is a Lean program built against the source's `Model/` files (on Lean and Mathlib
v4.35.0, InVeil's toolchain) and against the executable section of `Support.lean`, cut out
verbatim. It is not part of this package: it rests on proved lemmas about the source's relation
(that its computable decider gives exactly `Decided`), and a benchmark package holds no lemmas.
For each configuration it

1. builds the source's `Faults`, `Slots` (`uniformSingle 1` with the configuration's leader table),
   `BlockUniverse` and `View`s, and checks their fields with the source's `Decidable` instances;
2. builds the same configuration as Support's ladder blocks and theory (`cfgOf`);
3. compares, for every slot, every leader block `L` of the slot (Support's `isLeaderE`) and
   every block `A` of the universe, Support's `CertifiedIn` and `WeakLinked` with the source's;
   then, for each view and slot, the full verdict set of `decidedCommit`/`decidedSkip` (every
   block, and the skip) with the full verdict set of `Decided`, and counts the source's verdicts
   by route (direct fast, slow, skip; indirect by certificate, weak link, skip);
4. repeats step 3 for a mutant theory (a threshold lowered by one) and counts slots whose verdicts
   differ, and slots given two different verdicts across the views.

It is compiled to native code and prints one line per configuration.
