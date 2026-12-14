# Proving a fixed refinement map

Read the concrete and abstract models and the map named by
`concrete.refinement_goal`. The checker puts both modules, the map and the
concrete baseline clauses in scope. The [lamp package](example/lamp/inference.json)
projects a two-field state onto one display bit. Read its
[map](example/lamp/Map.lean) alongside the [complete proof](example/lamp/refinement-proofs.json).

**What to submit.** At the package root, `refinement-proofs.json` maps the
refinement name and each declared temporal name to a string of Lean tactics.
For the fixed map the checker supplies the theorem header and `by`. Start with
`intro hInv`, then introduce the symbolic sorts and instance binders if any.
`constructor` opens the three fields of `VeilChain.Simulation`.

| Branch | Lamp example after introducing the binders |
| --- | --- |
| assumptions | Given `Lamp.relationalTransitionSystem.assumptions th`, prove `Display.relationalTransitionSystem.assumptions (Panel.theoryMap th)`. |
| init | Given concrete assumptions and `hi : Lamp.relationalTransitionSystem.init th s`, prove `Display.relationalTransitionSystem.init (Panel.theoryMap th) (Panel.stateMap th s)`. Reduce the initializer to its updates, substitute the initial state and reduce the map. |
| step | Given assumptions, `hr : Lamp.relationalTransitionSystem.reachable th s` and `hs : Lamp.relationalTransitionSystem.tr th s lbl post`, prove `Display.relationalTransitionSystem.next (Panel.theoryMap th) (Panel.stateMap th s) (Panel.stateMap th post) ∨ Panel.stateMap th s = Panel.stateMap th post`. |

**Working on one action.** Split the concrete label with `cases lbl`. For a
visible step, choose the left disjunct and supply an abstract label with its
parameters. For stutter, choose the right disjunct and prove equality of
the entire projected record. The example shows both. Reducing `Next` and
`NextTr` selects the action. The `nextSimp` and `substateSimp` simp sets
expose updates and frames under the generated `getFrom` and `setIn` substate
operations. Substitute the resulting post-state equation. Reduce the map
where the projection remains opaque. For functional fields use `funext` to
prove pointwise equality.

**Using clauses.** Apply `hInv` to the model sorts, theory, pre-state and
reachability proof. Unfold the concrete module's `Invariants` in that fact to
get the conjunction of safety and baseline clauses in declaration order.
The lamp map observes whether either bit is on. The sample action copies the
current light into the sample bit. To prove stutter, its branch uses the
baseline clause that a positive sample implies the light is on. The driver separately
checks the baseline certificate. A successful simulation body alone proves
the conditional theorem.

**Checking a branch.** Pass the map's name as `goal` to `check_refinement_goal`.
The selection is by theorem. While developing one label, put `trace_state`
in that branch and temporarily close unfinished branches with `sorry` to
inspect `attempts`. The audit rejects placeholders in a final proof. Use
`show` with a hypothesis name to expand a compact diagnostic. Try definitional
equality, substitution or targeted simplification on frame goals. Use
`grind` or reconstructing SMT after reducing the transition to first-order
facts. The top-level simulation still requires the label witness or the
stutter disjunct. Omit `goal` to check the whole submission.
