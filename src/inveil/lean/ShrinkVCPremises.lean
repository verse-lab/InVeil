import VeilHarness

/- # The certificate's premises in the final lift check (`inveil.lift`)

`inveil.lift` splices this file, but its imports, into the staged
first-order module of a final lift check, where the check goes: no Lake
library holds it, so it is no input of any other check. (Spliced, not
imported: whatever imports the first-order module would need it too.)

`#shrink_vc_premises "<file>"`, right before `#inveil_gen_theorems`, gives each
goal the file names the attempts the nested target's certificate proved it
with, as `#harness_check … selecting` does (`harnessRungs`): its clauses (all
of them, or the picked ones, kept by `harness_keep_clauses`) under its solver
limit, without and then with finite model finding, before any discharger
starts. `#inveil_gen_theorems` then waits for them as for any discharger: a goal
one of them proves is an SMT answer of this check, declared as its axiom. The
file is only a recipe: an attempt from fewer clauses proves no more than the
solver does, and a wrong premise list fails, it never proves. A goal it names
no attempt for keeps its own. -/

section InveilShrinkVCPremises
open Lean Elab Command Veil

syntax (name := shrinkVCPremises) "#shrink_vc_premises " str : command

@[command_elab shrinkVCPremises]
private def elabShrinkVCPremises : CommandElab := fun stx => do
  let some file := stx[1].isStrLit? | throwUnsupportedSyntax
  let mod ← getCurrentModule (errMsg := "#shrink_vc_premises must be used inside a Veil module, after #gen_spec")
  let mod ← mod.ensureVerificationSpec stx
  -- The file is written before Lean starts: one that is missing or unreadable fails this command.
  let (_, rungs) ← liftIO <| awaitSelection file (seconds := 1)
  -- As `#harness_check` does: the primary goals only (an alternative is derived from its primary).
  Verifier.withVCManager fun ref => do ref.set (← primaryOnly (← ref.get))
  -- What each listed goal was before: a hand proof's goal, or one already started, keeps its own attempts.
  let before ← Verifier.readVCManager
  let mut state : Std.HashMap (String × String) String := {}
  for (_, vc) in before.nodes.toArray do
    let .induction i := vc.metadata | continue
    let key := (nameKey i.action, nameKey i.property)
    unless rungs.contains key do continue
    state := state.insert key <|
      if vc.dischargers.any (·.isInteractive) then "interactive"
      -- A derived clause's VC (`derive`) gets no attempt: its sources decide it.
      else if InVeil.isDerivedVC vc then "derived"
      else if !vc.dischargers.all (fun d => before.dischargerStatus vc d matches .notStarted) then "started"
      else "pending"
  let models ← IO.mkRef (#[] : Array (String × Json))
  -- Their limits, for `#inveil_gen_theorems` to enforce.
  rungLimits.set (← harnessRungs mod rungs models)
  -- Before `fmfPortfolio`, a discharger named `…_fmf_off`/`…_fmf_on` is a rung's, and so is the frame
  -- proof (`…_FRAME`) of a VC the harness made over (`harnessMadeOver`).
  let mgr ← Verifier.readVCManager
  let mut attempts := 0
  for (_, vc) in mgr.nodes.toArray do
    let .induction i := vc.metadata | continue
    let key := (nameKey i.action, nameKey i.property)
    unless state[key]? == some "pending" do continue
    let madeOver := harnessMadeOver vc
    let named := vc.dischargers.filter fun d =>
      let n := d.id.name.toString
      !d.isInteractive && (n.endsWith "_fmf_off" || n.endsWith "_fmf_on" || (madeOver && n.endsWith "_FRAME"))
    if named.isEmpty then state := state.insert key "not_installed"
    else
      state := state.insert key "installed"
      attempts := attempts + named.size
  let count := fun (s : String) => (state.toArray.filter (·.2 == s)).size
  let missing := rungs.toArray.filter (fun (k, _) => !state.contains k) |>.map (fun ((a, p), _) => s!"{a}/{p}")
  let notInstalled := state.toArray.filter (·.2 == "not_installed") |>.map (fun ((a, p), _) => s!"{a}/{p}")
  IO.println (Json.mkObj [("kind", "shrink_vc_premises"), ("result", "installed"), ("listed", toJson rungs.size),
    ("installed", toJson (count "installed")), ("attempts", toJson attempts),
    ("skipped_interactive", toJson (count "interactive")), ("skipped_started", toJson (count "started")),
    ("skipped_derived", toJson (count "derived")),
    ("not_installed", toJson (notInstalled.extract 0 20)), ("no_vc", toJson (missing.extract 0 20)),
    ("no_vc_count", toJson missing.size)]).compress

end InveilShrinkVCPremises
