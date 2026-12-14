import Veil
import Std.Time.DateTime.Timestamp
import VeilHarness.Smgmt
import VeilChain.SimpSets
import VeilHarness.ReplayTime

/-!
# `chain_sim`: one simulation obligation, split into named leaves

`chain_sim` proves the step obligation of one concrete action, as the obligation generator
states it:

    C.Assumptions th → J th s → C.a.tr ps th s s' → A.b.tr ws (tm th) (α s) (α s') ∨ α s = α s'

(the initializer's obligation has no `J` and no stutter). It works in three stages, and records
every leaf it makes.

1. **The concrete step.** After unfolding (`unfold`), it takes the concrete transition apart:
   - an `∃` local, under its own name;
   - `∧` conjuncts, as hypotheses;
   - `if` branches: each branch is its own path, with its condition as a hypothesis;
   - the post-state equation, substituted for `s'`.
2. **The abstract step.** On each path it takes the goal apart:
   - the stutter disjunct (`stutter`), or the abstract step;
   - `∃` locals: reuse concrete picks by type and order, or find a witness from the context
     and the pick's condition;
   - `∧`: one leaf per guard conjunct;
   - `if`: decided from the path's hypotheses, else split;
   - the state equation: one leaf per field, by the abstract state's extensionality lemma (`ext`).
3. **Leaves.** Attached proofs run first. A bounded pass tries each automatic closer, then
   unresolved leaves share the remaining obligation budget. A leaf none closes is a **residual**: it is admitted, so
   that every residual is reported in one run, and the step is not accepted (`sorryAx` in its axioms).

Each obligation reports its leaves as one JSON line on stdout (`"kind": "chain_obligation"`, with
the action and the number of paths); a leaf has:
- `name`: `<action>/<path>/<leaf>`;
- `path`: the branch conditions;
- `status`: `closed`, or `residual`;
- `closer`: the closer that closed it;
- `goal`: the residual's goal, pretty-printed;
- `ms`: the time its closers took.

The obligation's `ms` is its whole time: splitting into leaves (generation) and closing them.
-/

namespace VeilChain.Sim
open Lean Elab Tactic Meta

initialize registerTraceClass `chain_sim
initialize registerTraceClass `chain_sim.step0

/-- The result of one closer (or SMT backend) on a residual. -/
structure CloserAnswer where
  closer : String
  stage : String := ""
  outcome : String
  message : String := ""
  deriving ToJson

/-- One leaf of an obligation. -/
structure Leaf where
  name : String
  closer : Option String
  goal : String
  /-- For a residual: what the step's kind expects of this leaf, which it does not meet. -/
  expectation : String := ""
  /-- Milliseconds spent on this leaf's closers (all tried, for a residual). -/
  ms : Nat := 0
  /-- For a residual: a theorem stub whose proof, tagged `@[chain_leaf "<name>"]`, closes it. -/
  stub : String := ""
  /-- How the stub's statement is printed so that it elaborates back to the leaf's statement:
  `plain`, `analyze` (the delaborator's analysis), `explicit`, or `none` (no printing did). -/
  stubPrint : String := ""
  /-- For a residual: why the solver did not close it (its message), if it was tried. -/
  solver : String := ""
  closerAnswers : Array CloserAnswer := #[]
  premisesDropped : Nat := 0
  /-- For a residual, with `chain.solverGoals`: the goal each solver closer sent to the solver. -/
  solverGoal : String := ""
  /-- For a residual: the leaf as `chain_prepare` leaves it (the `smt` closer's preparation), its
  hypotheses with their names and types and its target, each line trimmed: what an attached tactic
  that starts with `chain_prepare` sees. -/
  prepared : String := ""
  /-- The records the solver closers made variables (`chain_generalize_records`), by closer. -/
  generalized : String := ""
  /-- For a residual with a tactic given for it (`#chain_prove`): why that tactic did not close it
  (its error, or the goals it left). -/
  proofError : String := ""
  remainingGoals : Array String := #[]
  proofErrors : Array String := #[]
  proofMessages : Array String := #[]
  sourceConditions : Array String := #[]
  targetConditions : Array String := #[]
  deriving ToJson

/-! ## Attached proofs and lemmas

A residual is fixed by an agent in one of three ways. (a) A coupling clause is the step's
`coupled_by`. (b) A single-state lemma, a theorem tagged `@[chain_lemma "<step>"]`, becomes a
hypothesis of every leaf of that step, for the solver. (c) A direct proof of one leaf, a theorem
tagged `@[chain_leaf "<leaf name>"]` and stated as the leaf's stub, closes that leaf (closer
`proof`). Both are ordinary Lean theorems, replayed with the step; their number per step is
reported, a cost signal. -/

/-- Leaf name → the theorem that proves it. -/
initialize leafProofs : SimplePersistentEnvExtension (String × Name) (Std.HashMap String Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {} }

/-- Leaf name → a tactic proving it (`#chain_prove`), run in the leaf's own context. -/
initialize leafTactics : SimplePersistentEnvExtension (String × Syntax) (Std.HashMap String Syntax) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {} }

/-- `#chain_prove "<leaf>" by tac`: a proof of one leaf as a tactic, with no statement to write: it
runs on the leaf when its step is elaborated, in the leaf's context (the goal a residual's report
prints), before any other closer, and its proof is checked like theirs: one that logs an error or
uses `sorry` does not close the leaf. It runs under `open Veil M…` (the leaf's modules), with the
leaf's `if`s carrying `Classical.propDecidable`. Place it before the step. -/
syntax (name := chainProve) "#chain_prove " str " by " tacticSeq : command

@[command_elab chainProve] def elabChainProve : Lean.Elab.Command.CommandElab := fun stx => do
  let some leaf := stx[1].isStrLit? | throwError "#chain_prove: a leaf name"
  modifyEnv (leafTactics.addEntry · (leaf, stx[3]))

/-- `#chain_prove_key "<key>" by tac`: a proof carried from an earlier batch, for the leaf whose content
key (`leafContentKey`: its action, clause and path conditions) is `<key>`, whatever its path's index
now. It runs and is checked as `#chain_prove`'s. -/
syntax (name := chainProveKey) "#chain_prove_key " str " by " tacticSeq : command

@[command_elab chainProveKey] def elabChainProveKey : Lean.Elab.Command.CommandElab := fun stx => do
  let some key := stx[1].isStrLit? | throwError "#chain_prove_key: a leaf key"
  modifyEnv (leafTactics.addEntry · ("key:" ++ key, stx[3]))

/-- A path's conditions as a short stable key (FNV-1a, 64 bits, of their text): a coupling leaf's
results are carried by it, since a path's index shifts when an action's branches change. -/
def pathKey (conditions : Array String) : String :=
  let h := ("\n".intercalate conditions.toList).toUTF8.foldl
    (fun (h : UInt64) (b : UInt8) => (h ^^^ b.toUInt64) * (1099511628211 : UInt64)) (14695981039346656037 : UInt64)
  String.ofList (Nat.toDigits 16 h.toNat)

/-- A coupling leaf's content key: `action|clause|pathKey`, from its name (`Set/action/i/clause`) and its
path's key (none outside a coupling set). -/
def leafContentKey (name pathKey : String) : String :=
  if pathKey.isEmpty then "" else
    match name.splitOn "/" with
    | _ :: act :: _ :: rest =>
      let clause := "/".intercalate rest
      act ++ "|" ++ clause ++ "|" ++ pathKey
    | _ => ""

/-- Step name → its single-state lemmas. -/
initialize stepLemmas : SimplePersistentEnvExtension (String × Name) (Std.HashMap String (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, v) => m.insert k ((m.getD k #[]).push v)
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k ((m.getD k #[]).push v)) m) {} }

syntax (name := chain_leaf) "chain_leaf " str : attr
syntax (name := chain_lemma) "chain_lemma " str : attr

initialize
  registerBuiltinAttribute {
    name := `chain_leaf
    descr := "a direct proof of one residual leaf of a refinement-chain step, by its name"
    add := fun decl stx _ => do
      let some leaf := stx[1].isStrLit? | throwError "chain_leaf: expected the leaf's name"
      modifyEnv (leafProofs.addEntry · (leaf, decl)) }
  registerBuiltinAttribute {
    name := `chain_lemma
    descr := "a single-state lemma: a hypothesis of every leaf of one refinement-chain step"
    add := fun decl stx _ => do
      let some step := stx[1].isStrLit? | throwError "chain_lemma: expected the step's name"
      modifyEnv (stepLemmas.addEntry · (step, decl)) }

/-- An identifier for a leaf name, injective: its characters other than letters and digits become
`_`, and a hash of the full name tells apart names that would then coincide (`a/b_c`, `a_b/c`). -/
def leafIdent (name : String) : String :=
  let base := name.map fun c => if c.isAlphanum then c else '_'
  s!"{base}_{String.ofList <| Nat.toDigits 16 ((hash name).toNat % 0x100000000)}"

/-- The binders of a stub: an inaccessible or hygienic name becomes `h<i>`, so the stub parses. -/
partial def cleanBinders (e : Expr) (i : Nat := 0) : Expr :=
  match e with
  | .forallE n ty b bi =>
    let n := if n.hasMacroScopes || n.isInaccessibleUserName then Name.mkSimple s!"h{i}" else n
    .forallE n ty (cleanBinders b (i + 1)) bi
  | _ => e

/-- The leaf `g` as a closed statement: its local context universally quantified, with the step's
own definitions (`<step>.α`, `.tm`, `.J`, …) unfolded, so that a proof of it can be stated before
the step. Also the local context's free variables, in order, to apply such a proof to. -/
def leafStatement (g : MVarId) (step : Name) : MetaM (Expr × Array Expr) := g.withContext do
  let fvars := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.toExpr
  let e ← mkForallFVars fvars (← instantiateMVars (← g.getType))
  let e ← deltaExpand e (step.isPrefixOf ·)
  return (cleanBinders (← Core.betaReduce e), fvars)

/-- What a step of kind `kind` expects of the leaf named `name` (`<step>/<action>/<path>/<leaf>`, the
leaf `guard.i`, `field.f`, `witness.x`, `exists`, `erased.f`; `<step>/assumptions/<clause>`): the residual
report's reason, specific to the leaf's kind and to where it is (an action or the initializer). -/
def expectation (kind name : String) : String :=
  let parts := name.splitOn "/"
  let leaf := parts.getLast!
  let where_ := if parts.contains "initializer" then "the initial state" else "this action"
  let after (p : String) := (leaf.drop p.length).toString
  if kind == "coupling" then
    if parts[1]? == some "initializer" then
      "the clause holds in the initial state under the theory assumptions"
    else
      "the clause holds in the post-state from the set in the pre-state, the theory assumptions and the path conditions"
  else if kind == "assumptions" || parts.contains "assumptions" then
    "the new version's assumption follows from the previous version's under the theory map"
  else if leaf.startsWith "witness." then
    s!"the new version's choice `{after "witness."}` (a `let … :|` pick, an `∃`) needs a witness of the pick’s type satisfying its condition"
  else if leaf.startsWith "pick." && parts.contains "aligned" then
    "the value used by the previous update satisfies the new pick condition"
  else if leaf == "else_then" then
    "the old else arm implies the new then arm when the wider condition changes the decision"
  else if leaf == "then_else" then
    "the old then arm implies the new else arm when the narrower condition changes the decision"
  else if leaf == "exists" then
    "an `∃` of the new version with no pick of the previous version to witness it"
  else if leaf.startsWith "erased." then
    s!"after {where_}, the original field `{after "erased."}` of the ghost version equals the original's: the ghost version updates it exactly as the original does, reading no ghost state"
  else if leaf.startsWith "guard" then
    match kind with
    | "delete_field" => "this guard of the new version must follow on this path after projecting away the deleted field"
    | "modify_action" => "this changed guard follows from the previous version's guard and the coupling clauses"
    | "abstract_type" => "instantiated with the instance, this guard is the previous version's"
    | "add_ghost" => "this guard of the ghost version is the original's: it may not read ghost state"
    | _ => "this guard of the new version follows from the previous version's"
  else if leaf.startsWith "field." then
    let f := after "field."
    match kind with
    | "delete_field" => s!"`{f}` must agree after {where_} with the previous version’s update projected onto the retained state"
    | "modify_action" => s!"`{f}`'s changed update by {where_} equals the previous version's, under the coupling clauses and the path's conditions"
    | "abstract_type" => s!"instantiated with the instance, `{f}`'s update by {where_} is the previous version's"
    | "add_ghost" => s!"the ghost field `{f}` is assigned once by {where_}, in every branch"
    | _ => s!"`{f}` after {where_} is the image of the previous version's"
  else ""


/-- The closers a leaf tries, in order: a name (reported) and a tactic. -/
abbrev Closer := String × TSyntax `tactic

/-- One writer at a time on the report file (`emitLine`): obligations run in parallel. -/
initialize emitLock : Std.BaseMutex ← Std.BaseMutex.new

/-- Print the line `s` of a chain report. Lean collects what a command prints and shows it when the
command ends, so a run stopped at its time limit (killed) would lose the lines of every obligation
that finished. Under InVeil's runner (`INVEIL_CHAIN_REPORT=<file>`), the line is appended to that file
at once, whole (one writer at a time), and read by the runner after the run; not to the process's
output, where Lean's own messages, printed as they come, would cut into it. Elsewhere (an editor's
Lean server), as Lean prints. -/
def emitLine (s : String) : IO Unit := do
  if let some path ← IO.getEnv "INVEIL_CHAIN_REPORT" then
    emitLock.lock
    try
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn s
      h.flush
      return
    catch _ => pure ()
    finally emitLock.unlock
  IO.println s

/-- `x`, with every exception it throws (an interrupt and a runtime one too) handled by `h`: caught
in the `EIO` under `CoreM`, whose own `try`/`catch` rethrows interrupts. -/
def tryCatchAll {α} (x : TacticM α) (h : Exception → TacticM α) : TacticM α :=
  controlAt CoreM fun run =>
    let core (y : CoreM _) (k : Exception → CoreM _) : CoreM _ := fun ctx s =>
      tryCatch (m := EIO Exception) (y ctx s) (fun e => k e ctx s)
    core (run x) (fun e => run (h e))

/-- `x` with a monotonic deadline in milliseconds (0 disables it): `none` when it is reached. A timer
sets a cancel token, which also passes on the enclosing one (an obligation's limit, the user's
cancel); the interrupt is caught below `CoreM` and kept only when it is this limit's. -/
private def withDeadline {α} (deadline : Nat) (x : TacticM α) : TacticM (Option α) := do
  if deadline == 0 then return some (← x)
  if (← IO.monoMsNow) ≥ deadline then return none
  let outer := (← readThe Core.Context).cancelTk?
  let tk ← IO.CancelToken.new
  let timedOut ← IO.mkRef false
  let done ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      if ← done.get then break
      if let some o := outer then
        if ← o.isSet then tk.set; break
      let left := deadline - (← IO.monoMsNow)
      if left == 0 then timedOut.set true; tk.set; break
      IO.sleep (min 20 left).toUInt32
  let r ← tryCatchAll (withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) do
      return some (← x)) fun e => do
    done.set true
    if e.isInterrupt && (← timedOut.get) then return none
    throw e
  done.set true
  if (← IO.monoMsNow) ≥ deadline then return none
  return r

register_option chain.leafSeconds : Nat := {
  defValue := 60
  descr := "wall-clock budget shared by all closer attempts on one leaf, in seconds (0: no leaf budget)"
}

register_option chain.closerDeadline : Nat := {
  defValue := 0
  descr := "internal: monotonic deadline of a budgeted closer in ms, used to limit cvc5"
}

private def earlierDeadline (a b : Nat) : Nat :=
  if a == 0 then b else if b == 0 then a else min a b

private def leafDeadline (start : Nat) : TacticM Nat := do
  let opts ← getOptions
  let secs := InVeil.replayTime opts (chain.leafSeconds.get opts)
  return if secs == 0 then 0 else start + secs * 1000

private def leafTimeUp (deadline : Nat) : TacticM Bool := do
  return deadline != 0 && (← IO.monoMsNow) ≥ deadline

private def leafTimeLimit (opts : Options) : String :=
  s!"time limit: {InVeil.replayTime opts (chain.leafSeconds.get opts)} s (chain.leafSeconds)"

private def proofErrorChars := 3000

/-- Whether a constant of the file being elaborated depends on `sorryAx`, by name (`collectAxioms`,
once per constant). -/
initialize sorriedConstants : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Whether constant `c` of the file being elaborated depends on `sorry`, through the file's own
constants (an imported one was built without errors). Each constant is looked up by itself
(`find?` waits for that constant only): `collectAxioms` would wait for the whole environment to be
checked, i.e. for every obligation elaborated before this one, which serialises them under
`chain.parallel`. -/
partial def sorried (env : Environment) (c : Name) (seen : NameSet := {}) : IO Bool := do
  if (env.getModuleIdxFor? c).isSome || seen.contains c then return false
  if let some b := (← sorriedConstants.get)[c]? then return b
  let some info := env.find? c | return false
  let value := (info.value? (allowOpaque := true)).getD (mkConst ``True)
  let mut b := info.type.hasSorry || value.hasSorry
  unless b do
    for d in info.type.getUsedConstants ++ value.getUsedConstants do
      if ← sorried env d (seen.insert c) then b := true; break
  sorriedConstants.modify (·.insert c b)
  return b

/-- A constant of the file being elaborated (not an imported one: those were built without errors)
that `e` refers to and that depends on `sorry`, if any. -/
def sorriedConstant? (e : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  for c in e.getUsedConstants do
    if ← sorried env c then return some c
  return none

/-- The imported constants whose names satisfy `p`, from the modules' headers: `env.constants`
would wait for the whole environment to be checked (every obligation before this one). -/
def importedConstants (env : Environment) (p : Name → Bool) : Array Name := Id.run do
  let mut out := #[]
  for d in env.header.moduleData do
    for n in d.constNames do
      if p n then out := out.push n
  return out

/-- The names of the file's own constants, without waiting for their proofs or kernel checks. -/
def localConstants (env : Environment) : BaseIO (Array Name) :=
  return (← env.getLocalConstantInfos (skipTheoremSubDecls := true)).map (·.name)

private structure ProofFeedback where
  goals : Array String := #[]
  errors : Array String := #[]
  messages : Array String := #[]

private def feedbackChars := 120000

private def clipFeedback (s : String) (chars : Nat) : String :=
  if s.length ≤ chars then s else (s.take chars).toString ++ "…"

private def goalTargetFirst (g : MVarId) : MetaM String := do
  let text := toString (← ppGoal g)
  match text.splitOn "\n⊢ " with
  | context :: target :: rest => return s!"⊢ {"\n⊢ ".intercalate (target :: rest)}\n{context}"
  | _ => return text

private def printFeedback (msgs : List Message) (goals : List MVarId := [])
    (exception : Option MessageData := none) : TacticM ProofFeedback := do
  let render {α} (print : α → TacticM String) (items : List α) : TacticM (Array String) := do
    let chars := feedbackChars / max 1 items.length
    return (← items.mapM fun item => do
      let text ← tryCatchRuntimeEx (withCurrHeartbeats (print item)) fun e => do
        if e.isInterrupt then throw e else pure "(not printed: Lean exceeded its printing budget)"
      return clipFeedback text chars).toArray
  let errors ← render (fun msg => msg.toString)
    ((msgs.filter (·.severity == .error)).map (·.data) ++ exception.toList)
  let messages ← render (fun (msg : Message) => do
    return s!"{msg.severity}: {← msg.data.toString}") (msgs.filter (·.severity != .error))
  let goals ← render (fun g => goalTargetFirst g) goals
  return { goals, errors, messages }

/-- Run `tac` on `g` alone: the goals it leaves, or why it failed. It runs without error recovery
and with its own heartbeat budget, so the leaves of a large action do not share one. Tactic
errors, including errors logged before a tactic aborts, and runtime limits fail this closer
while allowing the obligation to continue. -/
def tryOn (g : MVarId) (tac : TSyntax `tactic) (secs : Nat := 0) (deadline : Nat := 0)
    (feedback : Option (IO.Ref ProofFeedback) := none) :
    TacticM (Except String (List MVarId)) := do
  let saved ← saveState
  let start ← IO.monoMsNow
  let secs := InVeil.replayTime (← getOptions) secs
  let limit := earlierDeadline deadline (if secs == 0 then 0 else start + secs * 1000)
  let enclosing := chain.closerDeadline.get (← getOptions)
  let run := withOptions (chain.closerDeadline.set · (earlierDeadline limit enclosing)) <| tryOnCore saved g tac
  -- The enclosing attempt already has a timer. Give this closer one only for a shorter deadline.
  let r? ← if enclosing != 0 && enclosing ≤ limit then some <$> run else withDeadline limit run
  match r? with
  | some r => return r
  | none =>
    saved.restore
    return .error (if deadline == 0 then s!"time limit: {secs} s" else s!"time limit: {limit - start} ms")
where
  tryOnCore (saved : Tactic.SavedState) (g : MVarId) (tac : TSyntax `tactic) :
      TacticM (Except String (List MVarId)) := do
    let messagesBefore := (← Core.getMessageLog).toList.length
    let newMessages : TacticM (List Message) := return (← Core.getMessageLog).toList.drop messagesBefore
    -- Leaves of a large model are deep terms: simp needs more than the default recursion depth.
    let depth := 8192
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with
          maxRecDepth := max c.maxRecDepth depth
          options := maxRecDepth.set c.options (max (maxRecDepth.get c.options) depth) }) <| withCurrHeartbeats do
        setGoals [g]
        withoutRecover <| evalTactic tac
        -- An elaborator that logs an error and goes on (an instance it could not synthesize, left
        -- as a gap) has not closed the leaf: the error would also stay in the file's output.
        if let err :: _ := (← newMessages).filter (·.severity == .error) then
          throwError "{← err.data.toString}"
        let rest ← getUnsolvedGoals
        -- A closed leaf's proof is type-checked here: a solver's reconstructed proof can elaborate
        -- and still be ill-typed, which the kernel would reject at the theorem (losing it whole).
        -- A closer that leaves goals has not closed the leaf: undo what it assigned.
        unless rest.isEmpty do
          if let some report := feedback then
            report.set (← printFeedback (← newMessages) rest)
            saved.restore
            return .error s!"{rest.length} goal(s) left"
          let first ← rest.head!.withContext do return toString (← ppGoal rest.head!)
          saved.restore
          -- Its end: the conclusion and the hypotheses nearest it.
          let tail := if first.length ≤ 1500 then first else "…" ++ (first.drop (first.length - 1500)).toString
          return .error s!"{rest.length} goal(s) left; the first:\n{tail}"
        let pf ← instantiateMVars (mkMVar g)
        unless (← observing? (g.withContext (check pf))).isSome do
          throwError "the closer's proof does not type-check"
        -- A gap does not close a leaf (the audit would refuse the step for it anyway).
        if pf.hasSorry then throwError "the proof uses `sorry`"
        -- Nor does a constant of this file whose value has one: a lemma of the agent's attachments that
        -- did not elaborate is added with `sorry`, and a leaf it closes would close on it.
        if let some c ← sorriedConstant? pf then
          throwError "the proof uses `{c}`, which depends on `sorry` (it did not elaborate)"
        if let some report := feedback then
          report.set (← printFeedback (← newMessages))
        return .ok [])
      fun e => do
        if e.isInterrupt then throw e
        -- Some tactics (including `exact`) log their diagnostic and throw `abortTactic`.
        -- Preserve those messages for the leaf report before restoring the goal and message log.
        let messages ← newMessages
        if let some report := feedback then
          let exception ← if isAbortTacticException e && messages.any (·.severity == .error) then
            pure none
          else pure (some (← addMessageContext e.toMessageData))
          report.set (← printFeedback messages (exception := exception))
        let errors := messages.filter (·.severity == .error)
        saved.restore
        -- Printing the error (an `unsolved goals` carries the whole goal) has its own budget, and
        -- falls back to a note: past the leaf's budget, it would escape this handler.
        let msg ← tryCatchRuntimeEx (withCurrHeartbeats do
            if errors.isEmpty then
              (← addMessageContext e.toMessageData).toString
            else
              -- A long error about the enclosing application can hide a later message about the
              -- argument that actually failed. Give each diagnostic part of the report's space.
              let maxChars := proofErrorChars / errors.length
              let messages ← errors.mapM fun err => do
                let s ← err.data.toString
                return if s.length < maxChars then s else (s.take (maxChars - 2)).toString ++ "…"
              return "\n".intercalate messages)
          fun ex => do if ex.isInterrupt then throw ex else pure "(the error was too large to print)"
        return .error msg

register_option chain.injectFailure : String := {
  defValue := ""
  descr := "a chain obligation's name (`<step>/<action>`) whose proof fails at once, or, with `:hang` \
    after it, never ends; or a leaf's name with `:slow` after it, which takes its obligation's time: tests \
    that a failure or a time limit is reported as a residual"
}

register_option chain.onlyLeaves : String := {
  defValue := ""
  descr := "(debugging) close only these leaves (comma-separated names); the others are admitted unattempted \
    and reported with closer `skipped`: to work on a few leaves of a large obligation"
}

register_option chain.relativeProofNames : Bool := {
  defValue := false
  descr := "match proofs by the leaf name within the step or coupling set"
}

register_option chain.proofOnly : Bool := {
  defValue := false
  descr := "check the given leaf proof without running the automatic closers on it"
}

register_option chain.inspectLeaf : Bool := {
  defValue := false
  descr := "internal: inspect a tactic prefix in the named proof-only leaf context"
}

private def emitObligation (report : String) : TacticM Unit := do
  if chain.proofOnly.get (← getOptions) then logInfo report else emitLine report

private abbrev Preparation := Bool → Array Ident → TacticM Unit

register_option chain.preparationId : Nat := {
  defValue := 0
  descr := "the preparation belonging to the current chain obligation"
}

private initialize preparationIds : IO.Ref Nat ← IO.mkRef 0
private initialize preparations : IO.Ref (Std.HashMap Nat Preparation) ← IO.mkRef {}

/-- Theorems for different obligations can elaborate concurrently, each with its own unfoldings. -/
private def withPreparation (prepare : Preparation) (work : TacticM α) : TacticM α := do
  let id ← preparationIds.modifyGet fun id => (id + 1, id + 1)
  preparations.modify (·.insert id prepare)
  try
    withOptions (chain.preparationId.set · id) work
  finally
    preparations.modify (·.erase id)

/-- Prepare a leaf with the first solver query's premises. `transitive` follows shared symbols to
a fixed point. `keep` retains the listed locals even when pruning cannot reach them. -/
syntax (name := chainPrepare) "chain_prepare" (&" transitive")? (&" keep " "[" ident,* "]")? : tactic

@[tactic chainPrepare] def evalChainPrepare : Tactic := fun stx => do
  let id := chain.preparationId.get (← getOptions)
  let some prepare := (← preparations.get)[id]?
    | throwError "chain_prepare: no step is being elaborated"
  let keep := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  prepare (!stx[1].isNone) keep

/-- Clear the listed locals that are still present, in dependency order. -/
elab "chain_clear " ids:(colGt ident)+ : tactic => withMainContext do
  let lctx ← getLCtx
  let names := ids.map (·.getId)
  let mut g ← getMainGoal
  for decl in lctx.decls.toArray.reverse do
    let some d := decl | continue
    if names.contains d.userName then g ← g.clear d.fvarId
  replaceMainGoal [g]

/-- Preserve the tactic context and its local names. -/
register_option chain.legacyContext : Bool := {
  defValue := false
  descr := "use the original names and context when replaying a chain proof"
}

register_option chain.solverGoals : Bool := {
  defValue := false
  descr := "record, for each residual leaf, the goal each solver closer sent to the solver (after its \
    unfolding, splitting and instantiation)"
}

/-- The goals sent to the solver, by leaf name (`chain.solverGoals`). -/
initialize solverGoals : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- The prepared goals (`Leaf.prepared`), by leaf name: the `smt` closer's, before the solver. -/
initialize preparedGoals : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- A prepared goal as a residual's report keeps it: each line at most this long. -/
def preparedLine : Nat := 300

register_option chain.currentLeaf : String := {
  defValue := ""
  descr := "internal: the leaf whose closers run"
}

register_option chain.goalChars : Nat := {
  defValue := 3000
  descr := "the characters of a residual's goal its report keeps (the end: the conclusion and the nearest \
    hypotheses)"
}

register_option chain.smtRlimit : Nat := {
  defValue := 6000000
  descr := "the `smt` closer's limit per query, in cvc5's resource units (`veil.smt.rlimit`): it decides \
    the same way under any load, unlike a wall-clock limit. At the solver's measured rate (at most about \
    300k units a second) the default is about 20 s of its own work"
}

register_option chain.smtSeconds : Nat := {
  defValue := 120
  descr := "the wall-clock backstop shared by both SMT backends on one leaf, in seconds (0: none)"
}

register_option chain.nativeSeconds : Nat := {
  defValue := 15
  descr := "the wall-clock limit of the `native` closer on one leaf, in seconds (0: none): tried before the \
    solver, it gives a Lean proof with no reconstruction, and fails fast when it cannot"
}

/-- The terms `chain_generalize_records` made variables, by leaf and closer (reported with the leaf). -/
initialize generalizedTerms : IO.Ref (Std.HashMap String (Array String)) ← IO.mkRef {}

/-- The stage each closer reached, by leaf and closer (its failure is reported with it). -/
initialize closerStages : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- SMT backend answers and the count of hypotheses removed from the displayed preparation. -/
initialize solverAnswers : IO.Ref (Std.HashMap String (Array CloserAnswer)) ← IO.mkRef {}
initialize prunedPremises : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

register_option chain.unprunedRetry : Bool := {
  defValue := false
  descr := "internal: the SMT retry with all prepared premises"
}

/-- `chain_stage s`: note that the running closer reached stage `s`. -/
elab "chain_stage " s:str : tactic => do
  let opts ← getOptions
  let stage := if chain.unprunedRetry.get opts then s.getString ++ " with unpruned premises" else s.getString
  closerStages.modify (·.insert (chain.currentLeaf.get opts) stage)

register_option chain.reuseSeconds : Nat := {
  defValue := 15
  descr := "wall-clock budget of the witness-reuse closer (`chain_reuse_walk`) on one leaf, in seconds, on \
    top of the other closers' (0: the closer is off)"
}

register_option chain.pathKey : String := {
  defValue := ""
  descr := "internal: the key of the path whose leaves are queued (`pathKey`)"
}

register_option chain.carryClosers : String := {
  defValue := ""
  descr := "carried results: lines `<leaf key>=<closer>`; a leaf with one runs only that closer first"
}

register_option chain.reuseFirst : Bool := {
  defValue := false
  descr := "run the witness-reuse closer before the first automatic pass (default: after it, before the pool)"
}

register_option chain.firstPassSeconds : Nat := {
  defValue := 10
  descr := "maximum seconds for a leaf's first automatic pass"
}

register_option chain.obligationSeconds : Nat := {
  defValue := 1800
  descr := "wall-clock ceiling for splitting and proving an obligation, in seconds (0: only the runner deadline)"
}

register_option chain.obligationDeadline : Nat := {
  defValue := 0
  descr := "internal: hard monotonic deadline, including the runner's reporting margin"
}

-- The split has a wall-clock watchdog. Once it has produced its jobs, each proof
-- can run to its own deadline. The watchdog continues forwarding user cancellation.
register_option chain.watchdogId : Nat := { defValue := 0, descr := "internal obligation watchdog" }
private initialize watchdogIds : IO.Ref Nat ← IO.mkRef 0
private initialize splitWatchdogs : IO.Ref (Std.HashMap Nat (IO.Ref Bool)) ← IO.mkRef {}

private def endSplit : TacticM Unit := do
  if let some active := (← splitWatchdogs.get)[chain.watchdogId.get (← getOptions)]? then
    active.set false

/-- Time available before the obligation must report. -/
def obligationMsLeft : TacticM (Option Nat) := do
  let d := chain.obligationDeadline.get (← getOptions)
  if d == 0 then return none
  return some (d - (← IO.monoMsNow))

/-- Bound a closer by its stage and the leaf's remaining time. -/
private def closerWallDeadline (name : String) (leafEnd : Nat) : TacticM Nat := do
  let opts ← getOptions
  let now ← IO.monoMsNow
  let secs := if name == "coupling" then 1 else if name == "native" then chain.nativeSeconds.get opts
    else if name == "smt" then chain.smtSeconds.get opts else 0
  let mut deadline := if secs == 0 then 0 else now + InVeil.replayTime opts secs * 1000
  if leafEnd != 0 && name == "smt" && chain.leafSeconds.get opts != 0 then
    let share := InVeil.replayTime opts (chain.leafSeconds.get opts) * 500
    deadline := earlierDeadline deadline (now + share)
  return earlierDeadline deadline leafEnd

register_option chain.leafHeartbeats : Nat := {
  defValue := 200000
  descr := "the heartbeat budget (in thousands) of each leaf of a chain obligation (set by chain_guard)"
}

/-- Whether `s`, parsed as a term and elaborated in the current scope, is definitionally `e`. -/
def elaboratesBackTo (s : String) (e : Expr) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term s | return false
  let saved ← saveState
  try
    let ok ← withCurrHeartbeats do
      let e' ← Term.TermElabM.run' do
        let e' ← Term.elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e'
      if e'.hasSyntheticSorry || e'.hasExprMVar then return false
      withNewMCtxDepth <| isDefEq e' e
    saved.restore
    return ok
  catch _ =>
    saved.restore
    return false

/-- The longest stub a residual's report carries. -/
def stubLimit : Nat := 20000

/-- A statement printed so that it elaborates back to itself: plain, else with the delaborator's
analysis (`pp.analyze`, which adds the annotations a re-elaboration needs). Large models need the
second: plain printing drops implicit arguments that elaboration cannot recover (a field update's
index, `default`'s type). Not fully explicit: on a large model that is tens of kilobytes a stub,
and slow to check. A stub over `stubLimit` characters is not given. -/
def printBack (e : Expr) : MetaM (String × String) := do
  let modes : List (String × (Options → Options)) :=
    [("plain", id), ("analyze", (·.setBool `pp.analyze true))]
  let mut last := ""
  for (mode, f) in modes do
    -- Each mode with its own budget; printing a large term with `pp.analyze` may run out of it.
    let s? ← tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with options := f c.options }) do
        return some (toString (← ppExpr e)))
      fun ex => do if ex.isInterrupt then throw ex else return none
    let some s := s? | continue
    if s.length > stubLimit then return ("", "too large")
    if ← elaboratesBackTo s e then return (s, mode)
    last := s
  return (last, "none")

/-- A step's lemma (`@[chain_lemma]`, stated over every sort, instance and theory) at the leaf's own:
its non-propositional binders matched against the leaf's locals by type (the theory, the state; the
sorts follow), its instances against the leaf's, its premises against the leaf's hypotheses. The
lemma is applied to the longest such prefix of its binders; what follows the first premise with no
hypothesis stays an implication. None if a binder before it is left open. -/
def instantiateLemma (g : MVarId) (lem : Name) : MetaM (Option Expr) := g.withContext do
  let c ← mkConstWithFreshMVarLevels lem
  let (xs, _, _) ← forallMetaTelescopeReducing (← inferType c)
  let locals := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let mut used := 0
  for x in xs do
    let xty ← instantiateMVars (← inferType x)
    if (← isProp xty) then
      -- A premise: a hypothesis of the leaf, else stop here.
      let mut found := false
      for d in locals.reverse do
        unless ← isProp d.type do continue
        let saved ← saveState
        if ← isDefEq xty d.type then
          x.mvarId!.assign d.toExpr; found := true; break
        else saved.restore
      unless found do break
    else if !(← instantiateMVars x).isMVar then
      pure ()  -- assigned already, by unification of an earlier binder
    else if xty.isSort then
      pure ()  -- a sort: assigned through a later binder (the theory's type), checked below
    else
      -- The theory, the state, an instance: a local of that type. A value of a sort (`∀ a : node`)
      -- stays quantified, and so does everything after it.
      let head := (← whnfR xty).getAppFn
      let env ← getEnv
      let isCls := (← isClass? xty).isSome
      let structural := match head.constName? with
        | some n => isStructure env n || isCls
        | none => false
      unless structural do break
      for d in locals.reverse do
        if ← isProp d.type then continue
        let saved ← saveState
        if ← isDefEq xty d.type then
          x.mvarId!.assign d.toExpr; break
        else saved.restore
    used := used + 1
  let args ← (xs.extract 0 used).mapM instantiateMVars
  if args.any (·.hasExprMVar) then return none
  let e := mkAppN c args
  if (← instantiateMVars (← inferType e)).hasExprMVar then return none
  return some e

/-- A set (a `Bool`-valued field) updated at one element reads `if e = x then True else s x`. -/
@[chain_set_update] theorem ite_true_else_or (c q : Prop) [Decidable c] : (if c then True else q) = (c ∨ q) := by
  by_cases c <;> simp_all

/-- A clause over a set updated at `e`: the clause at `e`, and over the old set. Unfolded, a step's
leaf about every element of a set it adds to hides the new element's case, whose reads (`f (mk …)`)
the read laws and the solver then see. -/
@[chain_set_update] theorem forall_eq_or_imp_left {α : Sort _} {p q : α → Prop} {e : α} :
    (∀ a, e = a ∨ q a → p a) ↔ p e ∧ ∀ a, q a → p a := by
  constructor
  · intro h; exact ⟨h e (Or.inl rfl), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨he, h⟩ a (rfl | ha)
    · exact he
    · exact h a ha

attribute [chain_set_update] forall_eq_or_imp

/-- The Veil modules a leaf is about: the namespaces of its constants that are a module (a `State`
and a `relationalTransitionSystem`). -/
def leafModules (g : MVarId) : MetaM (Array Name) := do
  let env ← getEnv
  let mut found : Array Name := #[]
  for c in (← instantiateMVars (← g.getType)).getUsedConstants do
    let mut p := c.getPrefix
    while !p.isAnonymous do
      if !found.contains p && env.contains (p ++ `State) && env.contains (p ++ `relationalTransitionSystem) then
        found := found.push p
      p := p.getPrefix
  return found

private def answerLine (answer : CloserAnswer) : String :=
  let stage := if answer.stage.isEmpty then "" else s!" (at {answer.stage})"
  let details := if answer.message.isEmpty then "" else s!": {answer.message}"
  s!"{answer.closer}{stage}: {answer.outcome}{details}"

private def timeoutMessage (msg : String) : Bool :=
  let msg := msg.toLower
  msg.contains "time limit" || msg.contains "timed out" || msg.contains "timeout" ||
    msg.contains "time budget exhausted" || msg.contains "resourceout" ||
    msg.contains "maximum number of heartbeats"

private def failedAnswer (closer stage msg : String) : CloserAnswer := Id.run do
  let first := ((msg.splitOn "\n").head!).trimAscii.toString
  let outcome :=
    if closer == "smt" || closer == "smgmt" then
      if msg.contains "reconstruction failed" || msg.contains "reconstruction incomplete" ||
          (closer == "smt" && stage.startsWith "solver" &&
            (msg.contains "Tactic `assumption` failed" || msg.contains "goal(s) left")) then "reconstruction failed"
      else if msg.contains "unable to prove goal, either it is false" || msg.contains "solver returned `sat`" then "sat"
      else if timeoutMessage msg then "timeout"
      else if msg.contains "Reason:" || msg.contains "solver returned `unknown`" then "unknown"
      else if msg.contains "not enough time" then "not attempted"
      else "failed"
    else if timeoutMessage msg then "timeout" else "failed"
  let message := match msg.splitOn "Here is a potential counter-example:" with
    | _ :: model :: _ =>
      let rows := (model.splitOn "\n").map (fun line => line.trimAscii.toString) |>.filter (fun line => !line.isEmpty)
      if rows.isEmpty then first else s!"model for the submitted premises: {"; ".intercalate (rows.take 4)}"
    | _ => first
  let cap := if closer == "smt" || closer == "smgmt" then 320 else 120
  return { closer, stage, outcome, message := if message.length > cap then (message.take (cap - 1)).toString ++ "…" else message }

/-- Split the model's records along their constructor fields. Keep the normal Lean case split so
the kernel checks the proof in the original record context. -/
private partial def splitLeafRecords (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← whnfR d.type
      if let some n := ty.getAppFn.constName? then
        let last := n.componentsRev.head?
        if (last == some `State || last == some `Theory) && isStructure (← getEnv) n then
          let #[sg] ← g.cases d.fvarId | throwError "chain: expected a record for {n}"
          return ← splitLeafRecords sg.mvarId
  return g

/-- Keep a readable, unique name for every user-facing local. Lean case splits and intros add
macro scopes even to the model's declared field names. Allocate names before pruning, so removing
an unrelated local does not change the remaining names. -/
private def nameLeafLocals (g : MVarId) : MetaM MVarId := g.withContext do
  let original ← getLCtx
  let mut lctx := original
  let mut seen : NameSet := {}
  let mut changed := false
  for d in original do
    if d.isImplementationDetail then continue
    let n := d.userName
    let base := n.eraseMacroScopes
    if n != base || seen.contains n then
      let new := lctx.getUnusedName base
      lctx := lctx.setUserName d.fvarId new
      seen := seen.insert new
      changed := true
    else
      seen := seen.insert n
  unless changed do return g
  let named ← mkFreshExprMVarAt lctx (← getLocalInstances) (← g.getType) .syntheticOpaque (← g.getTag)
  g.assign named
  return named.mvarId!

/-- Give the pre-state coupling's conjuncts their clause names while their definitions are still
folded. The generated step and inductiveness statements both call this hypothesis `hJ`. -/
private def nameCoupling (g : MVarId) : MetaM MVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? `hJ | return g
  unless d.type.isAppOfArity ``And 2 do return g
  let mut pending := #[d.toExpr]
  let mut parts := #[]
  while let some pf := pending.back? do
    pending := pending.pop
    let ty ← instantiateMVars (← inferType pf)
    if ty.isAppOfArity ``And 2 then
      pending := pending.push (mkProj ``And 1 pf) |>.push (mkProj ``And 0 pf)
    else if let some c := ty.getAppFn.constName? then
      unless c == ``True do
        parts := parts.push (c.componentsRev.head!, ty, pf)
    else
      return g
  let mut g := g
  for (n, ty, pf) in parts do
    let n ← g.withContext do getUnusedUserName n
    let (_, next) ← (← g.assert n ty pf).intro1P
    g := next
  g.tryClear d.fvarId

private def namedLeafContext (g : MVarId) : MetaM MVarId := do
  nameCoupling (← nameLeafLocals (← splitLeafRecords g))

elab "chain_name_context" : tactic =>
  unless chain.legacyContext.get (← getOptions) do
    replaceMainGoal [← namedLeafContext (← getMainGoal)]

elab "chain_name_locals" : tactic =>
  unless chain.legacyContext.get (← getOptions) do
    replaceMainGoal [← nameLeafLocals (← getMainGoal)]

/-- The split records the local proof ID from every source and target by-cases.
Only those IDs may supply path conditions to coupling-based automation. -/
private def withPathConditions (locals : Array (FVarId × Name)) (work : TacticM α) : TacticM α :=
  withOptions (fun opts => locals.foldl (init := opts) fun o (id, origin) =>
    if origin == `hcond then o.setBool (`chain.pathCondition ++ id.name) true else o) work

/-- Close a leaf with the first applicable proof or closer. A quick attempt leaves a residual
unassigned for the full ladder and omits expensive goal and stub printing. -/
private def attemptLeaf (closers : Array Closer) (name : String) (path : Array String) (g : MVarId)
    (kind : String) (legacyNames : Array (FVarId × Name)) (sourcePathSize : Nat)
    (explain : MVarId → MetaM String) (tryWitness : Array Closer → Nat → TacticM (Option String))
    (quickEnd : Nat) (started : Option Nat := none)
    (completed : Option (IO.Ref (Array CloserAnswer)) := none)
    (firstPass := false) (attachments := true) (attachmentOnly := false) (contentKey : String := "") :
    TacticM Leaf := g.withContext do
  -- Heartbeats are one global count. Give each attempt its own budget.
  let hb := chain.leafHeartbeats.get (← getOptions)
  withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000, options := maxHeartbeats.set c.options hb }) <|
    withCurrHeartbeats do
  let start ← match started with | some ms => pure ms | none => IO.monoMsNow
  let leafEnd ← if quickEnd == 0 then leafDeadline start else pure quickEnd
  let quick := firstPass
  let close (closer : String) : IO Leaf := do
    return { name, closer := some closer, goal := "", ms := (← IO.monoMsNow) - start }
  let admitResidual (goal : MVarId) : TacticM Unit :=
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) goal.admit
  let skipped (closer reason : String) : CloserAnswer := { closer, outcome := "not attempted", message := reason }
  let proofOnly := chain.proofOnly.get (← getOptions)
  let inspect := chain.inspectLeaf.get (← getOptions)
  -- The witness-reuse closer runs in a pass of its own, with its own budget (`runLeafJobs`).
  let witnessClosers := closers.filter (·.1 != "reuse")
  let closers := if proofOnly then #[] else witnessClosers
  if !proofOnly && !attachmentOnly && ((chain.injectFailure.get (← getOptions)).splitOn ",").contains (name ++ ":slow") then
    while !(← leafTimeUp leafEnd) do
      IO.sleep 20
      Core.checkInterrupted
  let step := Name.mkSimple ((name.splitOn "/").head!)
  let relative := chain.relativeProofNames.get (← getOptions)
  let proofName := if relative then
    "/".intercalate (name.splitOn "/").tail! else name
  -- (c) An attached proof of this leaf.
  let env ← getEnv
  let registeredTactic := if attachments then
      (leafTactics.getState env)[proofName]? <|>
        (if contentKey.isEmpty then none else (leafTactics.getState env)["key:" ++ contentKey]?)
    else none
  let proof? ← if !attachments || (proofOnly && registeredTactic.isSome) || (← leafTimeUp leafEnd) then pure none
    else pure (leafProofs.getState (← getEnv))[proofName]?
  if let some thm := proof? then
    let (_, fvars) ← leafStatement g step
    let proof := mkAppN (← mkConstWithFreshMVarLevels thm) fvars
    -- A theorem with a gap does not close the leaf: it stays a residual, which says so.
    let gap ← sorried (← getEnv) thm
    if !gap && (← isDefEq (← inferType proof) (← g.getType)) && !(← leafTimeUp leafEnd) then
      g.assign proof
      return ← close "proof"
  -- (b) The step's single-state lemmas, as hypotheses of the leaf (before a given tactic, which may
  -- use them by name).
  let mut g := g
  for lem in (stepLemmas.getState (← getEnv)).getD step.toString #[] do
    if ← leafTimeUp leafEnd then break
    -- A lemma with a gap (one that did not elaborate) is not given: a leaf would close on it unseen,
    -- since the closers' proof refers to the hypothesis, not the lemma.
    if (← sorriedConstant? (mkConst lem)).isSome then continue
    -- At the leaf's sorts, instances and theory: over all of them, no solver could use it.
    let some e ← observing? (instantiateLemma g lem) | continue
    let some e := e | continue
    let (_, g') ← g.note (lem.componentsRev.head!) e
    g := g'
  -- (c') A tactic given for this leaf (`#chain_prove`).
  let mut proofError := ""
  let feedback ← IO.mkRef ({} : ProofFeedback)
  let tactic? ← if ← leafTimeUp leafEnd then pure none else pure registeredTactic
  if let some tacSeq := tactic? then
    -- As in the modules' own files: their scoped instances (field representations) and Veil's names.
    -- The leaf's `if`s with their decidability instances made `Classical.propDecidable` (Veil's
    -- neutralizer): a lemma stated under `open Classical` then unifies with them (left to
    -- unification, Veil's own instances gave an internal error).
    let neutral ← `(tactic| try __veil_neutralize_decidable_inst at *)
    let given ← `(tactic| ($(⟨tacSeq⟩):tacticSeq))
    -- A module's declaration with the name of one of this file's own (a lemma the step's file
    -- declares, which the gate's head, inference's certificate, also has from its lemma library) is
    -- hidden: the tactic means the file's, as when the step was made.
    let env ← getEnv
    let own := (← localConstants env).filter fun n => n.isAtomic && !n.isInternal
    let mut tac ← `(tactic| ($neutral:tactic <;> $given:tactic))
    for m in (← leafModules g).reverse do
      let hide := own.filter fun n => env.contains (m ++ n)
      tac ← if hide.isEmpty then `(tactic| open $(mkIdent m):ident in $tac:tactic)
        else `(tactic| open $(mkIdent m):ident hiding $(hide.map mkIdent)* in $tac:tactic)
    let deadline := leafEnd
    let proofTac ← `(tactic| open Veil in $tac:tactic)
    let namedTac ← `(tactic| (chain_name_context; $proofTac:tactic))
    let mut result ← tryOn g namedTac (deadline := deadline)
      (feedback := if proofOnly then some feedback else none)
    if let .error _ := result then
      unless inspect do
        -- All attempts at this leaf share one deadline.
        let legacyTac ← `(tactic| set_option chain.legacyContext true in $proofTac:tactic)
        if !(← leafTimeUp deadline) then
          if let .ok [] ← tryOn g legacyTac (deadline := deadline) then
            result := .ok []
        if let .error _ := result then
          if !legacyNames.isEmpty && !(← leafTimeUp deadline) then
            let lctx := (← g.getDecl).lctx
            let names := legacyNames.filter fun (id, _) => lctx.contains id
            unless names.isEmpty do
              let saved ← saveState
              let mut legacy := g
              for (id, oldName) in names do
                legacy ← legacy.rename id oldName
              if let .ok [] ← tryOn legacy legacyTac (deadline := deadline) then
                result := .ok []
              else
                saved.restore
    match result with
    | .ok [] =>
      let report ← feedback.get
      return { (← close "proof") with proofMessages := report.messages }
    | .error msg => proofError := (msg.take proofErrorChars).toString
    | .ok _ => pure ()
  if attachmentOnly && !proofOnly then
    return { name, goal := "", closer := none, proofError, ms := (← IO.monoMsNow) - start }
  let autoStart := start
  let witnessEnd := if leafEnd == 0 then 0 else autoStart + (leafEnd - autoStart) / (if quick then 5 else 2)
  if !proofOnly then
    if let some closer ← tryWitness witnessClosers witnessEnd then return ← close s!"witness:{closer}"
  let sourceConditions := path.extract 0 sourcePathSize
  let targetConditions := path.extract sourcePathSize path.size
  let smtKey := s!"{name} smt"
  let prepareForReport : TacticM (String × Nat) := do
    -- Some step kinds and proof-only diagnostics have no solver closer.
    if relative && !(← leafTimeUp leafEnd) && !(← preparedGoals.get).contains name then
      let saved ← saveState
      let prep ← `(tactic| (set_option chain.currentLeaf $(Syntax.mkStrLit smtKey) in chain_prepare))
      let _ ← tryOn g prep (deadline := leafEnd)
      saved.restore
    return ((← preparedGoals.get).getD name "", (← prunedPremises.get).getD smtKey 0)
  if proofOnly then
    let report ← feedback.get
    -- Draft checks reuse the last submission's preparation. A diagnostic run without a
    -- draft must compute it here, while the leaf's default preparation is still in scope.
    let (prepared, premisesDropped) ← if relative && registeredTactic.isNone then
        preparedGoals.modify (·.erase name)
        prunedPremises.modify (·.erase smtKey)
        prepareForReport
      else pure ("", 0)
    admitResidual g
    return {
      name, closer := none, goal := "", expectation := expectation kind name,
      prepared, premisesDropped,
      proofError, remainingGoals := report.goals, proofErrors := report.errors, proofMessages := report.messages,
      sourceConditions, targetConditions, ms := (← IO.monoMsNow) - start
    }
  let generalizedOf (closer : String) : IO String := do
    let some terms := (← generalizedTerms.get).get? s!"{name} {closer}" | return ""
    return s!"{closer}: {"; ".intercalate terms.toList}\n"
  let previous ← if quick then pure #[] else completed.elim (pure #[]) (·.get)
  let mut answers : Array CloserAnswer := #[]
  let native := closers.findIdx? (·.1 == "native")
  let smt := closers.findIdx? (·.1 == "smt")
  let reservePerSolver := if quick then (leafEnd - autoStart) * 2 / 5 else (leafEnd - autoStart) / 4
  for ((cname, tac), i) in closers.zipIdx do
    if let some answer := previous.find? (·.closer == cname) then
      answers := answers.push answer
      continue
    let key := s!"{name} {cname}"
    closerStages.modify (·.erase key)
    if cname == "native" then
      generalizedTerms.modify (·.erase key)
      solverGoals.modify (·.erase key)
    if cname == "smt" then
      solverAnswers.modify (·.erase key)
      prunedPremises.modify (·.erase key)
    if ← leafTimeUp leafEnd then
      answers := answers.push (skipped cname "leaf time budget")
      continue
    let tac ← `(tactic| (set_option chain.currentLeaf $(Syntax.mkStrLit s!"{name} {cname}") in
      ($tac:tactic)))
    let reserve := (if smt.any (i < ·) then reservePerSolver else 0) + (if native.any (i < ·) then reservePerSolver else 0)
    let deadline ← closerWallDeadline cname (leafEnd - reserve)
    let attempt := tryOn g tac (deadline := deadline)
    let result ← if cname == "coupling" then withPathConditions legacyNames attempt else attempt
    match result with
    | .ok [] =>
      return { (← close cname) with generalized := ← generalizedOf cname }
    | .error msg =>
      let stage := (← closerStages.get).getD key ""
      let backends := (← solverAnswers.get).getD key #[]
      answers := answers ++ backends
      if backends.isEmpty || timeoutMessage msg && !msg.startsWith "veil_smt:" then
        let answer := failedAnswer cname stage msg
        answers := answers.push answer
        -- A completed failure on the same goal gets the same inputs and heartbeats in either pass.
        -- A closer interrupted by a deadline may still succeed with its full allowance.
        if quick && answer.outcome == "failed" && !(← leafTimeUp deadline) then
          if let some completed := completed then completed.modify (·.push answer)
      if cname == "smt" && timeoutMessage msg && !stage.endsWith "unpruned premises" &&
          !backends.any (fun answer => answer.stage.endsWith "unpruned premises") &&
          (← prunedPremises.get).getD key 0 > 0 then
        answers := answers.push {
          closer := "smt", stage := "solver with unpruned premises"
          outcome := "not attempted", message := "closer time budget"
        }
    | .ok _ => pure ()
  let solver := "\n".intercalate (answers.toList.map answerLine)
  if quick then
    return {
      name, closer := none, goal := "", expectation := expectation kind name
      ms := (← IO.monoMsNow) - start, solver, proofError, sourceConditions, targetConditions, closerAnswers := answers
    }
  let solver ← if ← leafTimeUp leafEnd then
      pure (solver ++ s!"\n{leafTimeLimit (← getOptions)}")
    else pure solver
  let (prepared, premisesDropped) ← prepareForReport
  let solverGoal := (← solverGoals.get).fold (init := "") fun acc k v =>
    if k.startsWith (name ++ " ") then acc ++ s!"{(k.drop (name.length + 1)).toString}:\n{v}\n" else acc
  let ms := (← IO.monoMsNow) - start
  -- Printed only for a residual (in a large model's context, printing is not cheap), each part with
  -- its own budget, and a report without it if it runs out.
  let report {α} (x : TacticM α) (dflt : α) : TacticM α :=
    tryCatchRuntimeEx (withCurrHeartbeats x) fun ex => do if ex.isInterrupt then throw ex else return dflt
  -- The goal's end (its conclusion and the hypotheses nearest it), at most `chain.goalChars`.
  let goalChars := chain.goalChars.get (← getOptions)
  let goal ← report (do
      let saved ← saveState
      try
        let s := toString (← ppGoal (← namedLeafContext g))
        return if s.length ≤ goalChars then s else "…" ++ (s.drop (s.length - goalChars)).toString
      finally
        saved.restore)
    "(not printed: out of heartbeats)"
  let ident := leafIdent name
  let (stub, stubPrint) ← report (do
      let (stmt, _) ← leafStatement g step
      let (printed, mode) ← printBack stmt
      return (s!"@[chain_leaf \"{name}\"]\ntheorem {ident} : {printed} := by\n  sorry", mode))
    ("", "none")
  let expectation := expectation kind name ++ (← report (explain g) "")
  let generalized ← generalizedOf "smt"
  -- Admitting computes the goal's level (a whnf of a large type), outside the leaf's heartbeat budget.
  admitResidual g
  return {
    name, closer := none, goal, expectation, ms, stub, stubPrint, solver
    solverGoal, prepared, proofError, generalized, premisesDropped, sourceConditions, targetConditions, closerAnswers := answers
  }

private def selectedLeaf (name : String) : TacticM Bool := do
  let selected := chain.onlyLeaves.get (← getOptions)
  return selected.isEmpty || (selected.splitOn ",").any (·.replace " " "" == name)

/-- Close a single leaf using the full ladder. -/
def closeLeaf (acc : IO.Ref (Array Leaf)) (closers : Array Closer) (name : String) (path : Array String)
    (g : MVarId) (kind : String := "") (started : Option Nat := none)
    (legacyNames : Array (FVarId × Name) := #[]) (sourcePathSize : Nat := 0)
    (explain : MVarId → MetaM String := fun _ => pure "") : TacticM Unit := do
  let leaf ← if ← selectedLeaf name then
    attemptLeaf closers name path g kind legacyNames sourcePathSize explain (fun _ _ => pure none) 0 started
  else
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) g.admit
    pure { name, closer := some "skipped", goal := "" }
  acc.modify (·.push leaf)

/-- The name of an application's head: a constant, or the structure field a projection reads
(`S.f`, as a projection function or a `.proj`). -/
private def headName? (e : Expr) : MetaM (Option Name) := do
  match e.getAppFn.consumeMData with
  | .const n _ => return some n
  -- A model's field or theory symbol, bound by its record's `casesOn` (`openCases`): by its name.
  | .fvar f => return some (`field ++ (← f.getDecl).userName.eraseMacroScopes)
  | .proj s i _ =>
    let fields := getStructureFields (← getEnv) s
    return fields[i]?.map (s ++ ·)
  | _ => return none

/-- The head of an atom, through `= true` (a `Bool`-valued predicate's atom `f ā = true`). -/
private def atomHead? (e : Expr) : MetaM (Option Name) := do
  match e.eq? with
  | some (_, l, r) => if r.isConstOf ``Bool.true then headName? l else headName? e
  | none => headName? e

/-- The head names `e` applies anywhere (constants, projected fields). -/
private def appliedHeads (e : Expr) : MetaM NameSet := do
  let mut out : NameSet := {}
  let mut stack := #[e]
  let mut seen : Std.HashSet UInt64 := {}
  while let some x := stack.back? do
    stack := stack.pop
    if seen.contains x.hash then continue
    seen := seen.insert x.hash
    if let some n ← headName? x then out := out.insert n
    match x with
    | .app f a => stack := stack.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return out

/-- `e` past its records' `casesOn`s (a Veil clause or law reads its theory and state that way), the
records' fields bound as locals named after them. -/
private partial def openCases {α} (e : Expr) (k : Expr → MetaM α) : MetaM α := do
  let e := e.headBeta
  if let .const n _ := e.getAppFn then
    if n.isStr && n.getString! == "casesOn" then
      if let some minor := e.getAppArgs.back? then
        if minor.isLambda then
          return ← lambdaTelescope minor fun _ body => openCases body k
  k e

private def mentionsExists (e : Expr) : Bool := (e.find? (·.isAppOfArity ``Exists 2)).isSome

/-- A constant of Lean's or Mathlib's own library (an operation such as `≤`), never unfolded by the
walk: only the model's own definitions are. -/
def libraryConstant (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => [`Init, `Std, `Lean, `Mathlib, `Batteries, `Veil, `VeilRefinement].contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => false

/-- Per clause (its constant): whether it has an `∃`, in its statement or one layer down. -/
initialize reuseClauseHasExists : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Why the closer `reuse` is not attempted on `g`, or none: the leaf is a clause with an `∃` in
its statement, or one layer down (a definition it applies, or a law in the context defining a symbol
it applies by an `↔` or `=` whose other side has one). Cheap: no preparation; cached per clause. -/
def reuseSkipReason? (g : MVarId) : MetaM (Option String) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some c := tgt.getAppFn.consumeMData.constName? | return some "the leaf is not a clause"
  let env ← getEnv
  let some body := (env.find? c).bind (·.value?) | return some "the leaf is not a clause"
  if let some has := (← reuseClauseHasExists.get)[c]? then
    return if has then none else some "no ∃ in the clause"
  let has ← lambdaTelescope body fun _ b => openCases b fun b => do
   let mut has := mentionsExists b
   unless has do
    let heads ← appliedHeads b
    for n in heads.toList do
      if libraryConstant env n then continue
      if let some v := (env.find? n).bind (·.value?) then
        if mentionsExists v then has := true; break
    unless has do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        unless ← isProp d.type do continue
        let ty ← instantiateMVars d.type
        let ty := (← unfoldDefinition? ty).getD ty
        let found ← openCases ty fun ty => forallTelescopeReducing ty fun _ law => do
          let (lhs, rhs) ← match law.iff? with
            | some p => pure p
            | none => match law.eq? with
              | some (_, l, r) => pure (l, r)
              | none => return false
          let lhs := match lhs.eq? with | some (_, l, _) => l | none => lhs
          let some n ← headName? lhs | return false
          return heads.contains n && mentionsExists rhs
        if found then has := true; break
   return has
  reuseClauseHasExists.modify (·.insert c has)
  return if has then none else some "no ∃ in the clause"

private inductive LeafPass where
  | attachment | firstPass | pool
  deriving BEq

private structure PendingLeaf where
  attached : Bool
  run : LeafPass → Nat → TacticM (Leaf × Bool)
  /-- The witness-reuse closer alone, by a deadline: the closed leaf, or its answer (the leaf left as
  it was); none when the leaf's ladder has no such closer. -/
  reuse : Nat → TacticM (Option (Except CloserAnswer Leaf))
  finish : Option Leaf → String → TacticM Leaf
  /-- The leaf's content key (`leafContentKey`; empty outside a coupling set). -/
  contentKey : String := ""
  /-- One closer of the leaf's ladder alone, by a deadline: the closed leaf, or none (the leaf left as
  it was). -/
  runOnly : String → Nat → TacticM (Option Leaf) := fun _ _ => pure none

private inductive LeafJob where
  | skipped (leaf : Leaf)
  | pending (job : PendingLeaf)

private def queueLeaf (jobs : IO.Ref (Array LeafJob)) (closers : Array Closer) (name : String)
    (path : Array String) (g : MVarId) (kind : String := "") (legacyNames : Array (FVarId × Name) := #[])
    (sourcePathSize : Nat := 0) (explain : MVarId → MetaM String := fun _ => pure "")
    (tryWitness : Array Closer → Nat → TacticM (Option String) := fun _ _ => pure none) : TacticM Unit := do
  unless ← selectedLeaf name do
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) g.admit
    jobs.modify (·.push (.skipped { name, closer := some "skipped", goal := "" }))
    return
  let completed ← IO.mkRef #[]
  let relative := chain.relativeProofNames.get (← getOptions)
  let key := if relative then "/".intercalate (name.splitOn "/").tail! else name
  let contentKey := leafContentKey name (chain.pathKey.get (← getOptions))
  let attached := (leafTactics.getState (← getEnv)).contains key || (leafProofs.getState (← getEnv)).contains key ||
    (!contentKey.isEmpty && (leafTactics.getState (← getEnv)).contains ("key:" ++ contentKey))
  let base : Leaf := {
    name, goal := "", closer := none, expectation := expectation kind name,
    sourceConditions := path.extract 0 sourcePathSize, targetConditions := path.extract sourcePathSize path.size }
  let run (pass : LeafPass) (deadline : Nat) : TacticM (Leaf × Bool) := do
    let saved ← saveState
    let start ← IO.monoMsNow
    let checkProof := pass == .attachment
    let result ← withDeadline deadline <| withOptions (fun opts =>
      chain.closerDeadline.set opts deadline) <|
      attemptLeaf closers name path g kind legacyNames sourcePathSize explain tryWitness deadline
        (completed := some completed) (firstPass := pass == .firstPass) (attachments := checkProof) (attachmentOnly := checkProof)
        (contentKey := contentKey)
    if let some leaf := result then
      if leaf.closer.isNone then saved.restore
      return (leaf, false)
    saved.restore
    return ({ base with
      ms := (← IO.monoMsNow) - start, solver := "time limit reached",
      proofError := if checkProof then "attached proof time limit reached" else "",
      closerAnswers := ← completed.get }, true)
  let finish (previous : Option Leaf) (reason : String) : TacticM Leaf := do
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) g.admit
    let leaf := previous.getD base
    return { leaf with solver := String.intercalate "\n" ([leaf.solver, reason].filter (!·.isEmpty)) }
  let reuse (deadline : Nat) : TacticM (Option (Except CloserAnswer Leaf)) := do
    let some (_, tac) := closers.find? (·.1 == "reuse") | return none
    -- A clause with no `∃` is not attempted, before any preparation and at no cost.
    if let some reason ← reuseSkipReason? g then
      return some (.error { closer := "reuse", outcome := "not attempted", message := reason })
    let start ← IO.monoMsNow
    let hb := chain.leafHeartbeats.get (← getOptions)
    let tac ← `(tactic| (set_option chain.currentLeaf $(Syntax.mkStrLit s!"{name} reuse") in ($tac:tactic)))
    -- `tryOn` restores the state on any failure: the leaf is left exactly as before.
    let result ← g.withContext <| withTheReader Core.Context (fun c =>
        { c with maxHeartbeats := hb * 1000, options := maxHeartbeats.set c.options hb }) <|
      withCurrHeartbeats <| tryOn g tac (deadline := deadline)
    let ms := (← IO.monoMsNow) - start
    return some <| match result with
      | .ok [] => .ok { base with closer := some "reuse", ms }
      | .ok rest => .error (failedAnswer "reuse" "" s!"{rest.length} goal(s) left ({ms} ms)")
      | .error msg => .error (failedAnswer "reuse" "" s!"{((msg.splitOn "\n").head!)} ({ms} ms)")
  let runOnly (closer : String) (deadline : Nat) : TacticM (Option Leaf) := do
    if closer == "reuse" then
      return match ← reuse deadline with
        | some (.ok leaf) => some leaf
        | _ => none
    let single := closers.filter (·.1 == closer)
    if single.isEmpty then return none
    let saved ← saveState
    let result ← withDeadline deadline <| withOptions (fun opts => chain.closerDeadline.set opts deadline) <|
      attemptLeaf single name path g kind legacyNames sourcePathSize explain tryWitness deadline (attachments := false)
    if let some leaf := result then
      if leaf.closer.isSome then return some leaf
    saved.restore
    return none
  jobs.modify (·.push (.pending { attached, run, finish, reuse, contentKey, runOnly }))

private def reportSize (actionName : String) (count openCount : Nat) (available : Option Nat) : TacticM Unit := do
  let opts ← getOptions
  if !actionName.isEmpty && !chain.proofOnly.get opts then
    let estimate := openCount * InVeil.replayTime opts (chain.leafSeconds.get opts) * 1000
    let advice := if available.any (estimate > ·) then "Split the step by action." else ""
    emitLine (Json.mkObj [("kind", "chain_size"), ("action", toJson actionName), ("leaves", toJson count),
      ("open_after_first_pass", toJson openCount), ("pool_available_ms", toJson available),
      ("advice", toJson advice)]).compress

private def reportPool (actionName : String) (ms : Nat) : TacticM Unit := do
  if !actionName.isEmpty && !chain.proofOnly.get (← getOptions) then
    emitLine (Json.mkObj [("kind", "chain_pool"), ("action", toJson actionName), ("pool_used_ms", toJson ms)]).compress

private def runLeafJobs (jobs : IO.Ref (Array LeafJob)) (actionName := "") : TacticM (Array Leaf) := do
  endSplit
  let jobs ← jobs.get
  let opts ← getOptions
  let hard := chain.obligationDeadline.get opts
  let proofOnly := chain.proofOnly.get opts
  let mut results : Array (Option Leaf) := Array.replicate jobs.size none
  let mut pending := #[]
  for (job, i) in jobs.zipIdx do
    match job with
    | .skipped leaf => results := results.set! i (some leaf)
    | .pending job =>
      if proofOnly || job.attached then
        if ← leafTimeUp hard then
          results := results.set! i (some (← job.finish none "shared time spent; attachment not checked"))
          continue
        let deadline := earlierDeadline hard (← leafDeadline (← IO.monoMsNow))
        let (leaf, interrupted) ← job.run .attachment deadline
        results := results.set! i (some leaf)
        if leaf.closer.isSome then continue
        if proofOnly then
          let reason := if interrupted && (← leafTimeUp hard) then "shared time spent" else ""
          results := results.set! i (some (← job.finish (some leaf) reason))
          continue
      pending := pending.push (i, job)
  -- Carried results: a leaf with a recorded closer runs only that closer first, with a leaf's budget. A
  -- leaf it does not close goes on as any other.
  let carried : Std.HashMap String String := (chain.carryClosers.get opts).splitOn "\n" |>.foldl (init := {})
    fun m line => match line.splitOn "=" with
      | [k, c] => m.insert k c
      | _ => m
  let mut carriedClosed := #[]
  let mut carriedFailed := #[]
  if !proofOnly && !carried.isEmpty then
    let mut rest := #[]
    for (i, job) in pending do
      let some closer := carried[job.contentKey]? | rest := rest.push (i, job); continue
      if ← leafTimeUp hard then
        rest := rest.push (i, job)
        continue
      let deadline := earlierDeadline hard (← leafDeadline (← IO.monoMsNow))
      match ← job.runOnly closer deadline with
      | some leaf =>
        results := results.set! i (some leaf)
        carriedClosed := carriedClosed.push job.contentKey
      | none =>
        carriedFailed := carriedFailed.push job.contentKey
        rest := rest.push (i, job)
    pending := rest
  if !(carriedClosed.isEmpty && carriedFailed.isEmpty) && !actionName.isEmpty then
    emitLine (Json.mkObj [("kind", "chain_carry"), ("action", toJson actionName),
      ("closed", toJson carriedClosed), ("failed", toJson carriedFailed)]).compress
  let merge (before : Option Leaf) (leaf : Leaf) : Leaf :=
    match before with
    | none => leaf
    | some prev => { leaf with
        ms := prev.ms + leaf.ms,
        proofError := if leaf.proofError.isEmpty then prev.proofError else leaf.proofError,
        closerAnswers := if leaf.closerAnswers.isEmpty then prev.closerAnswers else leaf.closerAnswers }
  -- The witness-reuse closer, with its own budget per leaf: before the first pass, or after it (before
  -- the pool's long solver attempts). A leaf it does not close is left as it was; its answer is reported.
  let reuseSecs := InVeil.replayTime opts (chain.reuseSeconds.get opts)
  let mut reuseAnswers : Std.HashMap Nat CloserAnswer := {}
  let reuseStage (stage : Array (Nat × PendingLeaf)) (results : Array (Option Leaf))
      (answers : Std.HashMap Nat CloserAnswer) :
      TacticM (Array (Nat × PendingLeaf) × Array (Option Leaf) × Std.HashMap Nat CloserAnswer) := do
    if reuseSecs == 0 || proofOnly then return (stage, results, answers)
    let mut rest := #[]
    let mut results := results
    let mut answers := answers
    let mut tried := 0
    let mut closed := 0
    let mut failedMs := 0
    for (i, job) in stage do
      if ← leafTimeUp hard then
        rest := rest.push (i, job)
        continue
      let deadline := earlierDeadline hard ((← IO.monoMsNow) + reuseSecs * 1000)
      let started ← IO.monoMsNow
      match ← job.reuse deadline with
      | some (.ok leaf) =>
        tried := tried + 1
        closed := closed + 1
        results := results.set! i (some (merge results[i]! leaf))
      | some (.error answer) =>
        if answer.outcome != "not attempted" then
          tried := tried + 1
          failedMs := failedMs + ((← IO.monoMsNow) - started)
        answers := answers.insert i answer
        rest := rest.push (i, job)
      | none => rest := rest.push (i, job)
    if tried > 0 && !actionName.isEmpty then
      emitLine (Json.mkObj [("kind", "chain_reuse"), ("action", toJson actionName), ("tried", toJson tried),
        ("closed", toJson closed), ("failed_ms", toJson failedMs)]).compress
    return (rest, results, answers)
  if chain.reuseFirst.get opts then
    (pending, results, reuseAnswers) ← reuseStage pending results reuseAnswers
  let mut openJobs := #[]
  for (i, job) in pending do
    let start ← IO.monoMsNow
    if !(← leafTimeUp hard) then
      let deadline := earlierDeadline hard (start + InVeil.replayTime opts (chain.firstPassSeconds.get opts) * 1000)
      let (leaf, _) ← job.run .firstPass deadline
      results := results.set! i (some (merge results[i]! leaf))
      if leaf.closer.isSome then continue
    openJobs := openJobs.push (i, job)
  reportSize actionName jobs.size (results.foldl (fun n l => if (l.bind (·.closer)).isNone then n+1 else n) 0)
    (← obligationMsLeft)
  if !chain.reuseFirst.get opts then
    (openJobs, results, reuseAnswers) ← reuseStage openJobs results reuseAnswers
  let poolStart ← IO.monoMsNow
  while !openJobs.isEmpty do
    let mut retry := #[]
    for (i, job) in openJobs do
      if ← leafTimeUp hard then
        results := results.set! i (some (← job.finish results[i]! "shared time spent"))
        continue
      let deadline := earlierDeadline hard (← leafDeadline (← IO.monoMsNow))
      let (leaf, interrupted) ← job.run .pool deadline
      let leaf := merge results[i]! leaf
      results := results.set! i (some leaf)
      if leaf.closer.isNone then
        if interrupted && hard != 0 then retry := retry.push (i, job)
        else results := results.set! i (some (← job.finish (some leaf) ""))
    openJobs := retry
  reportPool actionName ((← IO.monoMsNow) - poolStart)
  results.zipIdx.mapM fun (result, i) => do
    let some leaf := result | throwError "chain: missing scheduled leaf report"
    -- A residual reports the witness-reuse closer's answer with the other closers'.
    let some answer := reuseAnswers[i]? | return leaf
    if leaf.closer.isSome then return leaf
    return { leaf with closerAnswers := #[answer] ++ leaf.closerAnswers,
                       solver := "\n".intercalate ([answerLine answer, leaf.solver].filter (!·.isEmpty)) }

/-- The condition `c` of an `ite`/`dite` at the head of `e`, if any. -/
def iteCond? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then some (e.getArg! 1) else none

/-- A path through the concrete action and the guard hypotheses in action order. -/
structure StepPath where
  goal : MVarId
  conditions : Array String := #[]
  guards : Array FVarId := #[]
  picks : Array FVarId := #[]
  arbitraryPicks : Array FVarId := #[]
  legacyNames : Array (FVarId × Name) := #[]

/-- Take the concrete step hypothesis `h` apart, keeping the guard hypotheses that correspond
to the mapped action's guards. -/
partial def splitStep (g : MVarId) (h : FVarId) (path : Array String)
    (guards : Array FVarId := #[]) (picks : Array FVarId := #[])
    (legacyNames : Array (FVarId × Name) := #[]) (arbitraryPicks : Array FVarId := #[])
    (lawsOnly := false) : MetaM (Array StepPath) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  -- A singleton or final source law may itself be existential or conditional.
  -- Keep its proof intact so an inherited instance law can reuse it.
  if lawsOnly && !ty.isAppOfArity ``And 2 then
    return #[{ goal := g, conditions := path, guards, picks, legacyNames, arbitraryPicks }]
  if ty.isAppOfArity ``Exists 2 then
    let .lam n _ _ _ := ty.getArg! 1 | return #[{ goal := g, conditions := path, guards, picks, arbitraryPicks, legacyNames }]
    let #[sg] ← g.cases h | throwError "chain_sim: unexpected ∃"
    let #[x, hx] := sg.fields | throwError "chain_sim: unexpected ∃ fields"
    let (g, names) ← sg.mvarId.withContext do
      let pickedName ← getUnusedUserName (if n.isInaccessibleUserName || n.isAnonymous then `pick else n)
      let mut names := legacyNames.push (hx.fvarId!, (← hx.fvarId!.getDecl).userName)
      if pickedName != n then names := names.push (x.fvarId!, n)
      let g ← sg.mvarId.rename x.fvarId! pickedName
      let g ← g.rename hx.fvarId! (← getUnusedUserName (Name.mkSimple s!"hpick{picks.size}"))
      pure (g, names)
    let arbitrary ← g.withContext do
      return !(← whnfR (← hx.fvarId!.getType)).isAppOfArity ``And 2
    let arbitraryPicks := if arbitrary then arbitraryPicks.push x.fvarId! else arbitraryPicks
    return ← splitStep g hx.fvarId! path guards (picks.push x.fvarId!) names arbitraryPicks
  if ty.isAppOfArity ``And 2 then
    let #[sg] ← g.cases h | throwError "chain_sim: unexpected ∧"
    let #[ha, hb] := sg.fields | throwError "chain_sim: unexpected ∧ fields"
    let (g, oldName) ← sg.mvarId.withContext do
      let oldName := (← ha.fvarId!.getDecl).userName
      let g ← sg.mvarId.rename ha.fvarId! (← getUnusedUserName (Name.mkSimple s!"hguard{guards.size}"))
      pure (g, oldName)
    return ← splitStep g hb.fvarId! path (guards.push ha.fvarId!) picks (legacyNames.push (ha.fvarId!, oldName)) arbitraryPicks lawsOnly
  if let some c := iteCond? ty then
    let cs := toString (← ppExpr c)
    let condName ← getUnusedUserName (Name.mkSimple s!"hcond{path.size}")
    let (pos, neg) ← g.byCases c condName
    let pos' ← splitIteHyp pos.mvarId h pos.fvarId true
    let neg' ← splitIteHyp neg.mvarId h neg.fvarId false
    -- Substitution of the post-state can reintroduce the branch hypothesis
    -- with a fresh ID. Keep its position in the list of branch hypotheses.
    let descend (next : MVarId × FVarId) (id : FVarId) (label : String) := do
      let branches ← splitStep next.1 next.2 (path.push label) guards picks
        (legacyNames.push (id, `hcond)) arbitraryPicks
      branches.mapM fun p => p.goal.withContext do
        let some d := (← getLCtx).findFromUserName? condName | return p
        return { p with legacyNames := p.legacyNames.set! legacyNames.size (d.fvarId, `hcond) }
    return (← descend pos' pos.fvarId cs) ++ (← descend neg' neg.fvarId s!"¬ ({cs})")
  let g ← if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isFVar then subst g h else pure g
  return #[{ goal := g, conditions := path, guards, picks, arbitraryPicks, legacyNames }]
where
  /-- Rewrite the `ite` in `h` by the branch hypothesis `hc` (`c` or `¬ c`). -/
  splitIteHyp (g : MVarId) (h : FVarId) (hc : FVarId) (pos : Bool) : MetaM (MVarId × FVarId) := g.withContext do
    let ty ← whnfR (← h.getType)
    let some c := iteCond? ty | throwError "chain_sim: expected an if"
    let lem := if ty.isAppOfArity ``ite 5 then (if pos then ``if_pos else ``if_neg) else
      (if pos then ``dif_pos else ``dif_neg)
    let eq ← mkAppOptM lem #[c, ty.getArg! 2, mkFVar hc, none, ty.getArg! 3, ty.getArg! 4]
    -- `replaceLocalDecl` takes the equation `old type = new type`. `h`'s stated type may be the
    -- `ite` only up to reducible unfolding, so the equation is cast to it first.
    let eq ← mkExpectedTypeHint eq (← mkEq (← h.getType) (← inferType eq).eq?.get!.2.2)
    let r ← g.replaceLocalDecl h (← inferType eq).eq?.get!.2.2 eq
    return (r.mvarId, r.fvarId)

/-- Split a goal `a ∧ b` into two goals, made by hand: `apply` would also return the holes of a
witness still to be chosen. -/
def splitAnd (g : MVarId) (a b : Expr) : MetaM (MVarId × MVarId) := g.withContext do
  let ga ← mkFreshExprSyntheticOpaqueMVar a (← g.getTag)
  let gb ← mkFreshExprSyntheticOpaqueMVar b (← g.getTag)
  g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
  return (ga.mvarId!, gb.mvarId!)

/-- The terms a pick's spec `fun x => B` equates its variable with (`x = t` or `t = x`, anywhere in
`B`, `t` not mentioning `x` or a binder of `B`): candidate witnesses, in order, without repeats. -/
partial def equatedTerms (spec : Expr) : Array Expr :=
  match spec with
  | .lam _ _ body _ => (go body 0).foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  | _ => #[]
where
  go (e : Expr) (depth : Nat) : Array Expr :=
    let here : Array Expr :=
      if e.isAppOfArity ``Eq 3 then
        let l := e.getArg! 1
        let r := e.getArg! 2
        if l == .bvar depth && !r.hasLooseBVars then #[r]
        else if r == .bvar depth && !l.hasLooseBVars then #[l] else #[]
      else #[]
    here ++ match e with
      | .app f a => go f depth ++ go a depth
      | .lam _ t b _ => go t depth ++ go b (depth + 1)
      | .forallE _ t b _ => go t depth ++ go b (depth + 1)
      | .letE _ t v b _ => go t depth ++ go v depth ++ go b (depth + 1)
      | .mdata _ b => go b depth
      | _ => #[]

/-- Find a witness fixed by a positive equality in the pick's condition. A disjunction
fixes the witness only when both sides require the same term. -/
private partial def fixedWitness? (spec : Expr) : Option Expr :=
  match spec with
  | .lam _ _ body _ => go body
  | _ => none
where
  go (e : Expr) : Option Expr :=
    let e := e.consumeMData
    if e.isAppOfArity ``Eq 3 then
      let lhs := e.getArg! 1
      let rhs := e.getArg! 2
      if lhs == .bvar 0 && !rhs.hasLooseBVars then some rhs
      else if rhs == .bvar 0 && !lhs.hasLooseBVars then some lhs
      else none
    else if e.isAppOfArity ``And 2 then
      go (e.getArg! 0) <|> go (e.getArg! 1)
    else if e.isAppOfArity ``Or 2 then
      match go (e.getArg! 0), go (e.getArg! 1) with
      | some lhs, some rhs => if lhs == rhs then some lhs else none
      | _, _ => none
    else none

/-- Normalize a mapped guard using the maps and their transport lemmas, then use its source
guard directly. Only the target is simplified, and only the supplied source proof is used. -/
elab "chain_step0_guard " h:term " unfold " "[" maps:ident,* "]" : tactic => do
  let lemmas ← maps.getElems.mapM fun m => `(Lean.Parser.Tactic.simpLemma| $m:ident)
  evalTactic (← `(tactic| ((try dsimp only [$lemmas,*, getFrom, readFrom, id]) <;>
    (try simp only [nextSimp, chain_step0, reduceCtorEq, ite_true, ite_false, ite_self,
      implies_true, and_self, and_true, true_and]) <;> exact $h)))
  trace[chain_sim.step0] "transported {(chain.currentLeaf.get (← getOptions))} from its source guard"

/-- A ghost transition with its erasure constraint. Keeping the existential around the two
predicates lets each pick or conditional branch choose its own post-state. -/
def GhostPost (eraseOk transition : σ → Prop) : Prop :=
  ∃ s, eraseOk s ∧ transition s

theorem ghostInit {e t : σ → Prop} (h : GhostPost e t) : ∃ s, e s ∧ t s := h

theorem ghostAction {e : σ → Prop} {t : L → σ → Prop} (label : L)
    (h : GhostPost e (t label)) : ∃ s, e s ∧ ∃ l, t l s := by
  obtain ⟨s, he, ht⟩ := h
  exact ⟨s, he, label, ht⟩

theorem ghostPost_exists (e : σ → Prop) (t : σ → α → Prop) :
    GhostPost e (fun s => ∃ x, t s x) ↔ ∃ x, GhostPost e (fun s => t s x) := by
  constructor
  · rintro ⟨s, he, x, ht⟩
    exact ⟨x, s, he, ht⟩
  · rintro ⟨x, s, he, ht⟩
    exact ⟨s, he, x, ht⟩

theorem ghostPost_and (e t : σ → Prop) (p : Prop) :
    GhostPost e (fun s => p ∧ t s) ↔ p ∧ GhostPost e t := by
  constructor
  · rintro ⟨s, he, hp, ht⟩
    exact ⟨hp, s, he, ht⟩
  · rintro ⟨hp, s, he, ht⟩
    exact ⟨s, he, hp, ht⟩

theorem ghostPost_eq (e : σ → Prop) (s : σ) :
    GhostPost e (fun s' => s = s') ↔ e s := by
  constructor
  · rintro ⟨_, he, rfl⟩
    exact he
  · exact fun he => ⟨s, he, rfl⟩

theorem ghostPost_eq_rev (e : σ → Prop) (s : σ) :
    GhostPost e (fun s' => s' = s) ↔ e s := by
  simpa only [eq_comm (b := s)] using ghostPost_eq e s

theorem ghostPost_ite (e t u : σ → Prop) (p : Prop) [Decidable p] :
    GhostPost e (fun s => if p then t s else u s) ↔
      (if p then GhostPost e t else GhostPost e u) := by
  by_cases h : p <;> simp [h]

theorem ghostPost_dite (e : σ → Prop) (p : Prop) [Decidable p]
    (t : p → σ → Prop) (u : ¬p → σ → Prop) :
    GhostPost e (fun s => if h : p then t h s else u h s) ↔
      (if h : p then GhostPost e (t h) else GhostPost e (u h)) := by
  by_cases h : p <;> simp [h]

/-- The witness selected without using a source pick. Retain it along this branch so an
erasure failure can point to the picks whose values differ across its equality. -/
private structure GhostWitness where
  name : String
  term : Expr
  reason : String
  guardProof : Option Expr := none

private def ghostErasureHint (witnesses : Array GhostWitness) (g : MVarId) : MetaM String := do
  if witnesses.isEmpty then return ""
  let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq? | return ""
  let mentions (w : Expr) (e : Expr) := (e.find? (· == w)).isSome
  return String.join <| witnesses.toList.filterMap fun w =>
    if mentions w.term lhs == mentions w.term rhs then none else
      some s!". The ghost pick `{w.name}` used {w.reason} instead of a source pick, and its witness occurs on only one side of this equality."

/-- Build a subsequent witness from the cases of one existential guard. Restrict
case splitting to the selected evidence before searching logical constructors. -/
elab "chain_guard_witness " h:term : tactic => withMainContext do
  let proof ← Tactic.elabTerm h none
  let mut unused := #[]
  for d in ← getLCtx do
    if d.toExpr != proof && !d.isImplementationDetail && (← isProp d.type) then
      unused := unused.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany unused]
  evalTactic (← `(tactic| (
    try chain_prepare
    try veil_cases_type* And Or Exists
    all_goals solve_by_elim (maxDepth := 16) only [Exists.intro, Or.inl, Or.inr, And.intro, rfl, *])))

syntax (name := coupledPath) "chain_coupled_path" (&" decision")? : tactic

register_option chain.pruneCoupledBranches : Bool := {
  defValue := true
  descr := "decide target branches using the source path and pre-state coupling"
}

private def prestateCoupling? : MetaM (Option LocalDecl) := do
  return (← getLCtx).decls.toArray.reverse.findSome? fun d =>
    d.filter fun decl => decl.userName.eraseMacroScopes == `hJ

/-- The goal side of one path: split `g` into leaves and queue them. `stutter`: the action maps to
a stutter (prove `α s = α s'`), else to the abstract step. `ext`: the abstract state's
extensionality lemma, one hypothesis per field (named after the field). -/
private partial def splitGoal (kind : String) (jobs : IO.Ref (Array LeafJob)) (closers : Array Closer) (ext : Name) (stutter : Bool) (actName : String)
    (pathId : Nat) (path : Array String) (g : MVarId) (sourceGuards : Array FVarId := #[])
    (maps : Array Ident := #[]) (sourcePicks : Array FVarId := #[])
    (legacyNames : Array (FVarId × Name) := #[]) (sourceArbitraryPicks : Array FVarId := #[]) :
    TacticM Unit := do
  let hasCoupling ← g.withContext do
    return (← prestateCoupling?).any fun d => !d.type.isConstOf ``True
  let closers ← if hasCoupling then do
    let coupled ← `(tactic| first
      | (exfalso; chain_coupled_path)
      | chain_coupled_path
      | fail "the coupling and branch conditions did not close this leaf")
    let index := closers.findIdx fun (n, _) => n == "rewrite" || n == "native"
    pure (closers.insertIdx! index ("coupling", coupled))
  else pure closers
  let sourcePathSize := path.size
  let ghost := kind == "add_ghost"
  let guardIdx ← IO.mkRef 0
  -- The concrete locals already taken as witnesses on this path.
  let usedWitnesses ← IO.mkRef (#[] : Array FVarId)
  let witnessNames ← IO.mkRef (#[] : Array Name)
  let leafName (branch leaf : String) := s!"{actName}/{pathId}{branch}/{leaf}"
  -- `top`: the goal is still the step-or-stutter disjunction; any `∨` below it (a disjunctive guard or
  -- pick spec) is a leaf of its own, for the closers, not a choice of its left side.
  let closeGuard (g : MVarId) (path : Array String) (pos : Nat) (branch : String)
      (legacyNames : Array (FVarId × Name)) : TacticM Unit := g.withContext do
    let i ← guardIdx.modifyGet fun i => (i, i + 1)
    let mut tactics := closers
    if let some source := sourceGuards[pos]? then
      if (← getLCtx).contains source then
        let proof ← Term.exprToSyntax (mkFVar source)
        let direct ← `(tactic| chain_step0_guard $proof unfold [$maps,*])
        tactics ← closers.mapM fun (name, tac) => do
          if name != "enum" then return (name, tac)
          return (name, ← `(tactic| first | $direct:tactic | $tac:tactic))
    queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames) jobs tactics (leafName branch s!"guard.{i}") path g
  let rec go (g : MVarId) (path : Array String) (pos : Nat) (branch : String)
      (legacyNames : Array (FVarId × Name)) (witnesses : Array GhostWitness) (top : Bool := false) :
      TacticM Unit := g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    trace[chain_sim] "go: {ty.getAppFn} assigned={← g.isAssigned}"
    if top && ty.isAppOfArity ``Or 2 then
      let gs ← g.apply (mkConst (if stutter then ``Or.inr else ``Or.inl))
      for g' in gs do go g' path pos branch legacyNames witnesses
      return
    if ty.isAppOfArity ``Exists 2 then
      let .lam n bty _ _ := ty.getArg! 1 | queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames) jobs closers (leafName branch "exists") path g; return
      let predicate := ty.getArg! 1
      let useWitness (g : MVarId) (predicate w : Expr) : MetaM MVarId := do
        let body := predicate.beta #[w]
        let gb ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
        g.assign (mkApp4 (mkConst ``Exists.intro [← getLevel bty]) bty predicate w gb)
        return gb.mvarId!
      let used ← usedWitnesses.get
      let arbitrary ← if ghost then withLocalDeclD n bty fun w => do
        return !(← whnfR (predicate.beta #[w])).isAppOfArity ``And 2
        else pure false
      -- Match picks in source order by type. Parameters and other locals can still be derived
      -- witnesses below. For a ghost-only pick, a same-type source pick must also match its spec.
      let specAt (w : Expr) : MetaM Expr := do
        let body ← whnfR (predicate.beta #[w])
        return if ghost && body.isAppOfArity ``And 2 then body.getArg! 0 else body
      let matchesSpec (w : Expr) : MetaM Bool := do
        let want ← specAt w
        for d in ← getLCtx do
          if !d.isImplementationDetail && (← withNewMCtxDepth (isDefEq d.type want)) then
            return true
        return false
      let mut found : Option Expr := none
      for f in sourcePicks do
        unless (← getLCtx).contains f && !used.contains f do continue
        let w := mkFVar f
        unless ← withNewMCtxDepth (isDefEq (← inferType w) bty) do continue
        if !ghost || (arbitrary && sourceArbitraryPicks.contains f) || (← matchesSpec w) then
          found := some w
          break
      if found.isNone then
        let noteWitness (term : Expr) (reason : String) (guardProof : Option Expr := none) :=
          if ghost then witnesses.push { name := toString n, term, reason, guardProof } else witnesses
        -- A concrete guard can itself assert the existence of the pick. Try the guard's
        -- witness (if already opened) before searching for an unopened existential.
        for c in ← getLCtx do
          if c.isImplementationDetail || used.contains c.fvarId then continue
          unless ← withNewMCtxDepth (isDefEq c.type bty) do continue
          if ← matchesSpec c.toExpr then
            usedWitnesses.modify (·.push c.fvarId)
            go (← useWitness g predicate c.toExpr) path pos branch legacyNames
              (noteWitness c.toExpr "a local value")
            return
        let mut byType : Option LocalDecl := none
        let mut bySpec : Option LocalDecl := none
        let spec ← withLocalDeclD n bty fun w => do mkLambdaFVars #[w] (← specAt w)
        for d in ← getLCtx do
          if d.isImplementationDetail || used.contains d.fvarId then continue
          let t ← whnfR (← instantiateMVars d.type)
          unless t.isAppOfArity ``Exists 2 do continue
          unless ← withNewMCtxDepth (isDefEq (t.getArg! 0) bty) do continue
          if byType.isNone then byType := some d
          if ← withNewMCtxDepth (isDefEq (t.getArg! 1) spec) then
            bySpec := some d
            break
        if let some d := bySpec <|> (if ghost then none else byType) then
          usedWitnesses.modify (·.push d.fvarId)
          -- By cases on a copy: a later guard leaf that states the same `∃` keeps the hypothesis.
          let (copy, g) ← (← g.assert `chain_guard d.type d.toExpr).intro1
          usedWitnesses.modify (·.push copy)
          let subgoals ← g.cases copy
          for sg in subgoals do
            let w := sg.fields[0]!
            let guardProof := sg.fields[1]!
            usedWitnesses.modify (·.push w.fvarId!)
            sg.mvarId.withContext do
              let ty' ← whnfR (← instantiateMVars (← sg.mvarId.getType))
              let sg ← sg.mvarId.rename w.fvarId! (← getUnusedUserName n)
              go (← sg.withContext (useWitness sg (ty'.getArg! 1) w)) path pos branch legacyNames
                (noteWitness w "a witness from a guard" (some guardProof))
          return
        let seen ← witnessNames.modifyGet fun ns => (ns.count n, ns.push n)
        let pickLabel := if seen == 0 then toString n else s!"{n}.{seen}"
        let name := leafName branch s!"witness.{pickLabel}"
        let noteWitness (term : Expr) (reason : String) :=
          witnesses.push { name := pickLabel, term, reason }
        if ghost then
          -- A constrained ghost pick can be witnessed independently of its continuation.
          -- Prefer a term fixed by its condition, so agents can prove the condition directly.
          if arbitrary then
            -- Unconstrained writes shared by both versions reuse the source value, so their erased
            -- fields still agree. Additional ghost-only writes can use any value of the type.
            if let some w ← observing? (mkAppOptM ``default #[bty, none]) then
              go (← useWitness g predicate w) path pos branch legacyNames
                (noteWitness w "`default`")
            else
              queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames) jobs closers name path g
            return
          let finishPick (g : MVarId) (w : Expr) (condition : Option Expr) : TacticM Unit := g.withContext do
            let gb ← useWitness g predicate w
            let conjunction ← whnfR (← gb.getType)
            let (cond, rest) ← splitAnd gb (conjunction.getArg! 0) (conjunction.getArg! 1)
            if let some proof := condition then cond.assign proof
            else queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames) jobs closers name path cond
            go rest path (pos + 1) branch legacyNames (noteWitness w "a witness from its condition")
          if let some term := fixedWitness? spec then
            finishPick g term none
          else
            -- Open the existence proof as a local witness and condition. The erased-field leaves
            -- depend on the local value, so they can close even if the existence leaf is open.
            let existence ← mkAppM ``Exists #[spec]
            let proof ← mkFreshExprSyntheticOpaqueMVar existence
            -- A later pick may select a value supplied by a case of the preceding
            -- guard's condition. Search just that proof and the logical constructors.
            let mut conditionClosers := closers
            if let some prev := witnesses.reverse.findSome? (·.guardProof) then
              let hyp ← Term.exprToSyntax prev
              conditionClosers := conditionClosers.push ("guard witness", ← `(tactic| chain_guard_witness $hyp))
            queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames)
              jobs conditionClosers name path proof.mvarId!
            let (h, next) ← g.note `ghost_witness proof
            let #[sg] ← next.cases h | throwError "chain_ghost: cannot open witness at {name}"
            let #[w, hw] := sg.fields | throwError "chain_ghost: unexpected witness at {name}"
            let next ← sg.mvarId.withContext do
              let next ← sg.mvarId.rename w.fvarId! (← getUnusedUserName n)
              next.rename hw.fvarId! (← getUnusedUserName `hpick)
            finishPick next w (some hw)
          return
        let failedWitnessClosers ← IO.mkRef ({} : Std.HashSet (Expr × String))
        let tryWitness (closers : Array Closer) (leafEnd : Nat) : TacticM (Option String) := g.withContext do
          let mut locals : Array Expr := #[]
          for c in (← getLCtx).decls.toArray.reverse do
            let some c := c | continue
            if c.isImplementationDetail || used.contains c.fvarId || locals.size ≥ 2 then continue
            if ← withNewMCtxDepth (isDefEq c.type bty) then locals := locals.push c.toExpr
          let candidates := ((equatedTerms (ty.getArg! 1)).toList.take 3) ++ locals.toList
          for t in candidates do
            if (← leafTimeUp leafEnd) then break
            let saved ← saveState
            let body := (ty.getArg! 1).beta #[t]
            let gb ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
            g.assign (mkApp4 (mkConst ``Exists.intro [← getLevel bty]) bty (ty.getArg! 1) t gb)
            let mut closedBy : Option String := none
            for (cname, tac) in closers do
              if (← leafTimeUp leafEnd) then break
              let key := (t, cname)
              if (← failedWitnessClosers.get).contains key then continue
              let tac ← `(tactic| (set_option chain.currentLeaf $(Syntax.mkStrLit s!"{name} {cname}") in ($tac:tactic)))
              let deadline ← closerWallDeadline cname leafEnd
              match ← tryOn gb.mvarId! tac (deadline := deadline) with
              | .ok [] =>
                closedBy := some cname
                break
              | .error msg =>
                if cname != "smt" && !(timeoutMessage msg) && !(← leafTimeUp deadline) then
                  failedWitnessClosers.modify (·.insert key)
              | .ok _ => pure ()
            if let some cname := closedBy then
              return some cname
            saved.restore
          return none
        queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames)
          (tryWitness := tryWitness) jobs closers name path g
        return
      let some w := found | return
      usedWitnesses.modify (·.push w.fvarId!)
      go (← useWitness g predicate w) path pos branch legacyNames witnesses
      return
    if ty.isAppOfArity ``And 2 then
      let (gl, gr) ← splitAnd g (ty.getArg! 0) (ty.getArg! 1)
      closeGuard gl path pos branch legacyNames
      go gr path (pos + 1) branch legacyNames witnesses
      return
    if let some c := iteCond? ty then
      -- Decided by a hypothesis of the path, else split.
      -- The condition is the abstract side's (it reads `α s`), the hypothesis the path's (it reads
      -- `s`): they agree up to unfolding, so they are compared by definitional equality.
      let mut positive : Option Expr := none
      let mut neg : Option Expr := none
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        if positive.isNone && (← withNewMCtxDepth <| isDefEq d.type c) then positive := some d.toExpr
        else if neg.isNone && (← withNewMCtxDepth <| isDefEq d.type (mkNot c)) then neg := some d.toExpr
      let isIte := ty.isAppOfArity ``ite 5
      let rewriteBy (hc : Expr) (posBranch : Bool) : MetaM MVarId := do
        let lem := if isIte then (if posBranch then ``if_pos else ``if_neg) else
          (if posBranch then ``dif_pos else ``dif_neg)
        let eq ← mkAppOptM lem #[c, ty.getArg! 2, hc, none, ty.getArg! 3, ty.getArg! 4]
        g.replaceTargetEq (← inferType eq).eq?.get!.2.2 eq
      if let some h := positive then go (← rewriteBy h true) path pos branch legacyNames witnesses; return
      if let some h := neg then go (← rewriteBy h false) path pos branch legacyNames witnesses; return
      let cs := toString (← ppExpr c)
      let used ← usedWitnesses.get
      let condName ← getUnusedUserName (Name.mkSimple s!"hcond{path.size}")
      if (hasCoupling || kind == "modify_action") && chain.pruneCoupledBranches.get (← getOptions) then
        -- A decision is an ordinary kernel proof of c or ¬c in this path's
        -- context. Retain the hypothesis for the selected branch.
        for posBranch in #[true, false] do
          let saved ← saveState
          let claim := if posBranch then c else mkNot c
          let proof ← mkFreshExprSyntheticOpaqueMVar claim
          let decide ← `(tactic| chain_coupled_path decision)
          let bounded (ctx : Core.Context) := { ctx with
            maxHeartbeats := 20000 * 1000
            options := maxHeartbeats.set ctx.options 20000 }
          if let .ok [] ← withTheReader Core.Context bounded <| withCurrHeartbeats <|
              withPathConditions legacyNames <| tryOn proof.mvarId! decide then
            let term ← instantiateMVars proof
            if !term.hasExprMVar && !term.hasSorry then
              let next ← rewriteBy term posBranch
              let (id, next) ← next.note condName term
              let label := if posBranch then cs else s!"¬ ({cs})"
              let suffix := if posBranch then ".0" else ".1"
              go next (path.push label) pos (branch ++ suffix) (legacyNames.push (id, `hcond)) witnesses
              return
          saved.restore
      let (gp, gn) ← g.byCases c condName
      go gp.mvarId (path.push cs) pos (branch ++ ".0") (legacyNames.push (gp.fvarId, `hcond)) witnesses
      usedWitnesses.set used
      go gn.mvarId (path.push s!"¬ ({cs})") pos (branch ++ ".1") (legacyNames.push (gn.fvarId, `hcond)) witnesses
      return
    if ty.isAppOfArity ``Eq 3 then
      let ok ← observing? (g.apply (← mkConstWithFreshMVarLevels ext))
      if let some gs := ok then
        let names := (← getConstInfo ext).type.getForallBinderNames
        let fieldNames := names.drop (names.length - gs.length)
        let fieldKind := if ghost then "erased" else "field"
        for (g', f) in gs.zip fieldNames do
          queueLeaf (sourcePathSize := sourcePathSize) (kind := kind) (legacyNames := legacyNames)
            (explain := ghostErasureHint witnesses) jobs closers (leafName branch s!"{fieldKind}.{f}") path g'
        return
    if ghost then
      -- Normalization can discharge a reflexive erasure under a conditional before the split
      -- reaches that branch. The resulting terminal proposition is already true.
      if ty.isConstOf ``True then
        g.assign (mkConst ``True.intro)
        return
      let where_ := leafName branch "post_state"
      if ty.isAppOfArity ``GhostPost 3 then
        throwError "chain_ghost: expected `erase post = originalPost` after selecting the post-state at {where_}.\n\
          Erasure constraint: {ty.getArg! 1}\nRemaining transition: {ty.getArg! 2}"
      throwError "chain_ghost: expected an erasure equation `erase post = originalPost` at {where_}, got:\n{ty}"
    closeGuard g path pos branch legacyNames
  go g path 0 "" legacyNames #[] (top := true)

/-- The Veil modules a goal mentions: the namespaces of its constants that have an assembled
transition system. -/
def mentionedModules (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for c in e.getUsedConstants do
    let root := c.getPrefix
    -- `M.f` or `M.a.ext.tr`: try every prefix.
    let mut p := root
    while !p.isAnonymous do
      if env.contains (p ++ `relationalTransitionSystem) && !out.contains p then out := out.push p
      p := p.getPrefix
  return out

/-- A module's own definitions to unfold before the solver: its clauses, assumptions, ghost
functions and relations (which Veil leaves semireducible), and its transition system (so that a
folded `(M.relationalTransitionSystem …).assumptions th` becomes the laws, the projection reduced
after). Not the definitions that assemble the transitions (`Next`, `NextAct`, `Init`), nor the
actions and programs (their result is one of Veil's types), nor instances, projections or
type-valued definitions (the state's field types). -/
def unfoldableIn (mods : Array Name) (c : Name) : MetaM Bool := do
  let env ← getEnv
  -- A private definition of the model's file (`private def`, inside the module or before it) is
  -- the model's own: its defining module is the version's.
  let user := (privateToUserName? c).getD c
  let fileModule := (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)
  let privateOfModel := isPrivateName c && fileModule.any mods.contains
  let some m := (mods.find? (·.isPrefixOf user)).orElse (fun _ => if privateOfModel then fileModule else none)
    | return false
  if user.isInternalDetail then return false
  let some (.defnInfo info) := env.find? c | return false
  -- A recursive definition stays folded: unfolded, it would unfold again under itself.
  if info.value.getUsedConstants.any (fun d => d == c || d.isStr && (d.getString! == "brecOn" ||
      d == ``WellFounded.fix || d.getString!.endsWith "_unary")) then return false
  if ← isInstance c then return false
  if (← getProjectionFnInfo? c).isSome then return false
  if c == m ++ `relationalTransitionSystem then return true
  if [`Next, `NextAct, `Init].any (c == m ++ ·) then return false
  if (← getReducibilityStatus c) == .reducible then
    return true
  -- Semireducible: only a definition directly under the module (`M.f`, not an action's
  -- `M.a.ext.tr`) whose result is a value or a proposition outside Veil's own types.
  unless user.getPrefix == m || privateOfModel do return false
  forallTelescopeReducing info.type fun _ b => do
    if b.isSort && !b.isProp then return false
    let some h := b.getAppFn.constName? | return true
    return !(`Veil).isPrefixOf h

/-- The modules a chain step was elaborated in (`#chain_step`, `#chain_ghost`). Where one is imported (the
gate's file imports every step's module), its definitions count as the file's own (`localDefinition`), as
when the steps were elaborated in that file: the composition's closers unfold the steps' maps. -/
initialize stepModules : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es => es.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {} }

/-- Record the current module as a step's (`stepModules`). -/
def recordStepModule : CoreM Unit := do
  let m ← getMainModule
  unless (stepModules.getState (← getEnv)).contains m do modifyEnv (stepModules.addEntry · m)

/-- A value-valued definition of the file being elaborated (not imported, or imported from a step's
module: `stepModules`), not an instance, a projection or an auxiliary: a helper of the step's maps. -/
def localDefinition (c : Name) : MetaM Bool := do
  let env ← getEnv
  if c.isInternalDetail then return false
  if let some idx := env.getModuleIdxFor? c then
    let some m := env.header.moduleNames[idx.toNat]? | return false
    unless (stepModules.getState env).contains m do return false
  let some (.defnInfo info) := env.find? c | return false
  if ← isInstance c then return false
  if (← getProjectionFnInfo? c).isSome then return false
  -- (A proposition's definition stays: `Prop` is a sort, but not a type of types.)
  forallTelescopeReducing info.type fun _ b => return !(b.isSort && !b.isProp)

/-- Prove `ty` by `tac` (a closed tactic block), or nothing. -/
def proveBy (ty : Expr) (tac : TSyntax `tactic) : TacticM (Option Expr) := do
  let saved ← saveState
  let m ← mkFreshExprMVar ty
  try
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    unless gs.isEmpty do saved.restore; return none
    return some (← instantiateMVars m)
  catch _ =>
    saved.restore
    return none

/-- The applications and free variables of `e` (with repetitions), outside binders' bodies too:
the candidates for an enum's terms. -/
partial def subterms (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app f a => go f (go a (acc.push e))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b (acc.push e)
    | .fvar .. => acc.push e
    | _ => acc

/-- The constants of an enum sort `T`, with how to prove facts about them: a Veil `enum` sort's
constants (fields of its class instance `inst`, with its `distinct` and `complete`), or an
inductive whose constructors all take no arguments. -/
inductive EnumSort where
  | cls (cls : Name) (sort inst : Expr)
  | ind (sort : Expr) (consts : Array Expr)

def EnumSort.sort : EnumSort → Expr | .cls _ s _ => s | .ind s _ => s

/-- The enum sorts of the context: each local instance of a Veil enum class, and each nullary
inductive type of a term in the leaf. -/
def enumSorts (atomTypes : Array Expr) (ctorTypes : Array Expr := #[]) : MetaM (Array EnumSort) := do
  let env ← getEnv
  let mut out : Array EnumSort := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some c := ty.getAppFn.constName? | continue
    unless c.toString.endsWith "_EnumClass" && isStructure env c do continue
    let fields := getStructureFields env c
    unless fields.contains `distinct && fields.contains `complete do continue
    let sort := ty.appArg!
    out := out.push (.cls c sort d.toExpr)
  for ty in atomTypes ++ ctorTypes do
    let some n := ty.constName? | continue
    -- The solver knows `Bool`.
    if n == ``Bool then continue
    let some (.inductInfo info) := env.find? n | continue
    if info.numParams != 0 || info.numIndices != 0 || info.ctors.length < 2 || info.ctors.length > 16 then continue
    let ok ← info.ctors.allM fun k => do
      let some (.ctorInfo ci) := env.find? k | return false
      return ci.numFields == 0
    if ok && !out.any (·.sort == ty) then
      out := out.push (.ind ty (info.ctors.toArray.map (mkConst ·)))
  return out

/-- For a Veil enum, prove distinctness for the constants already mentioned in the leaf.
Reuse the list lemma at their indices. Each proof needs just the enum's `distinct` projection
and proofs of closed index comparisons. -/
private def classEnumDistinctFacts (distinctProof : Expr) (used : ExprSet) :
    MetaM (Array (Name × Expr × Expr)) := do
  let ty ← inferType distinctProof
  let_expr distinctN sort values := ty | return #[]
  let some cs ← getListLit? values | return #[]
  let neqAt := mkConst ``distinctN_getElem_ne ty.getAppFn.constLevels!
  let mut indexed := #[]
  for (c, i) in cs.zipIdx do
    unless used.contains c do continue
    let idx := mkNatLit i
    let bound ← mkDecideProof (← mkLt idx (mkNatLit cs.size))
    indexed := indexed.push (c, idx, bound)
  let mut facts := #[]
  for i in [:indexed.size] do
    let (x, ix, hx) := indexed[i]!
    for j in [i+1:indexed.size] do
      let (y, iy, hy) := indexed[j]!
      let ne ← mkAppM ``Ne #[ix, iy]
      let proof := mkAppN neqAt #[sort, values, distinctProof, ix, iy, hx, hy, ← mkDecideProof ne]
      facts := facts.push (`enum_ne, ← mkAppM ``Ne #[x, y], proof)
  return facts

/-- `chain_enum_facts`: give the solvers ground facts about enum sorts. For a Veil class enum,
instantiate `complete` at the ground atoms of that sort and add disequalities between the
constants already in the leaf. The remaining values appear only in the case disjunctions.
For a small nullary inductive, obtain the facts by cases on its constructors. -/
elab "chain_enum_facts" : tactic => withMainContext do
  let mut atoms : Array (Expr × Expr) := #[]
  let mut used : ExprSet := {}
  let mut tys := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do tys := tys.push (← instantiateMVars d.type)
  for ty in tys do
    for e in subterms ty do
      if e.hasLooseBVars || e.isSort || used.contains e then continue
      used := used.insert e
      -- Atoms only: a local, or a local applied (a field or a theory function at its arguments).
      unless e.getAppFn.isFVar do continue
      let some ety ← observing? (inferType e) | continue
      unless ← isType ety do continue
      atoms := atoms.push (e, ← whnfR ety)
  -- Inductive enums whose constructors occur (a map applied to a constant: `mkC .Ask`).
  let mut ctorTypes : Array Expr := #[]
  for ty in tys do
    for c in ty.getUsedConstants do
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        if ci.numFields == 0 && ci.numParams == 0 && !ctorTypes.contains (mkConst ci.induct) then
          ctorTypes := ctorTypes.push (mkConst ci.induct)
  let sorts ← enumSorts (atoms.map (·.2)) ctorTypes
  if sorts.isEmpty then throwError "chain_enum_facts: no enum sort"
  let mut g ← getMainGoal
  let mut facts : Array (Name × Expr × Expr) := #[]
  for s in sorts do
    match s with
    | .cls cls sort inst =>
      let levels := (← inferType inst).getAppFn.constLevels!
      let distinctProof := mkApp2 (mkConst (cls ++ `distinct) levels) sort inst
      let complete := mkApp2 (mkConst (cls ++ `complete) levels) sort inst
      facts := facts ++ (← classEnumDistinctFacts distinctProof used)
      for (a, ty) in atoms do
        unless ← isDefEq ty sort do continue
        let pf := mkApp complete a
        facts := facts.push (`enum_cases, ← inferType pf, pf)
    | .ind sort cs =>
      for i in [:cs.size] do
        for j in [i+1:cs.size] do
          let ty ← mkAppM ``Ne #[cs[i]!, cs[j]!]
          if let some pf ← proveBy ty (← `(tactic| (intro h; cases h))) then
            facts := facts.push (`enum_ne, ty, pf)
      for (a, ty) in atoms do
        unless ← isDefEq ty sort do continue
        let disj ← cs.foldrM (init := none) fun c acc => do
          let eq ← mkEq a c
          return some (match acc with | none => eq | some r => mkOr eq r)
        let some disj := disj | continue
        let x ← mkFreshUserName `x
        let tac ← `(tactic| (generalize $(← Term.exprToSyntax a) = $(mkIdent x):ident; cases $(mkIdent x):ident <;> simp))
        if let some pf ← proveBy disj tac then facts := facts.push (`enum_cases, disj, pf)
  -- Accessible, distinct names: the solver takes its hints by name.
  for ((n, ty, pf), i) in facts.zipIdx do
    let (_, g') ← (← g.assert (n.appendIndexAfter i) ty pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- The constants the leaf (goal and hypotheses) uses. -/
def leafConstants : TacticM NameSet := withMainContext do
  let mut used : NameSet := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      for c in (← instantiateMVars d.type).getUsedConstants do used := used.insert c
  for c in (← instantiateMVars (← getMainTarget)).getUsedConstants do used := used.insert c
  return used

/-- Unfold `cs` in the goal and every hypothesis. -/
def unfoldEverywhere (cs : NameSet) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let ty ← deltaExpand (← instantiateMVars d.type) (cs.contains ·)
    if ty != d.type then g ← g.replaceLocalDeclDefEq d.fvarId ty
  g ← g.replaceTargetDefEq (← deltaExpand (← instantiateMVars (← g.getType)) (cs.contains ·))
  replaceMainGoal [g]

/-- `chain_unfold_maps`: unfold the step file's own definitions the leaf mentions (the maps'
helpers: an enum's map, an `if` chain). -/
elab "chain_unfold_maps" : tactic => do
  let mut cs : NameSet := {}
  for c in (← leafConstants).toList do
    if ← localDefinition c then cs := cs.insert c
  if cs.isEmpty then throwError "chain_unfold_maps: no map"
  unfoldEverywhere cs

/-- A step 0 enum map (`Step0Maps.step0_<E>`, `inveil.chain_step0`), which its lemmas (`chain_step0`) read. -/
def step0Map (c : Name) : Bool := match c with
  | .str _ s => s.startsWith "step0_"
  | _ => false

/-- `chain_unfold_maps_but_step0`: `chain_unfold_maps`, but a step 0 enum map stays folded, for its lemmas
(`chain_step0`) to read: unfolded, it is an `if` chain per value. -/
elab "chain_unfold_maps_but_step0" : tactic => do
  let mut cs : NameSet := {}
  for c in (← leafConstants).toList do
    if !step0Map c && (← localDefinition c) then cs := cs.insert c
  if cs.isEmpty then throwError "chain_unfold_maps_but_step0: no map"
  unfoldEverywhere cs

/-- A nullary-constructor inductive (an enum), by name. -/
def enumInductive? (ty : Expr) : MetaM (Option Name) := do
  let some n := ty.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numParams != 0 || info.numIndices != 0 || info.ctors.length < 2 then return none
  let ok ← info.ctors.allM fun k => do
    let some (.ctorInfo ci) := (← getEnv).find? k | return false
    return ci.numFields == 0
  return if ok then some n else none

/-- `chain_enum_roundtrip`: for two of the step file's maps between enums that are inverse
(`f : A → B`, `g : B → A`, with `f (g x) = x` for every `x`, proved by cases), rewrite
`f (g x)` to `x` in the leaf, under binders too: a law of the new version read through the maps
(`ekS (ekC k)`) is then the old version's. Also, for each map between enums alone, its preimages
(`f x = c ↔ x = a₁ ∨ …`), which need no inverse map in the leaf. -/
elab "chain_enum_roundtrip" : tactic => withMainContext do
  let mut maps : Array (Name × Expr × Expr) := #[]
  for c in (← leafConstants).toList do
    unless ← localDefinition c do continue
    let ty ← whnfR (← inferType (mkConst c))
    let .forallE _ a b _ := ty | continue
    if b.hasLooseBVars then continue
    if (← enumInductive? a).isNone || (← enumInductive? b).isNone then continue
    maps := maps.push (c, a, b)
  let mut facts : Array (Expr × Expr) := #[]
  for (f, fa, fb) in maps do
    for (g, ga, gb) in maps do
      unless f != g && fa == gb && fb == ga do continue
      let x ← mkFreshUserName `x
      let stmt ← withLocalDeclD x ga fun xv => do
        mkForallFVars #[xv] (← mkEq (mkApp (mkConst f) (mkApp (mkConst g) xv)) xv)
      let tac ← `(tactic| (intro $(mkIdent x):ident; cases $(mkIdent x):ident <;>
        simp [$(mkIdent f):ident, $(mkIdent g):ident]))
      if let some pf ← proveBy stmt tac then
        facts := facts.push (stmt, pf)
        -- And `f x = y ↔ x = g y`: a law about a mapped value (`ekS e = .ConfigEntry`) as one
        -- about the value (`e = ekC .ConfigEntry`, then the constructor).
        let y ← mkFreshUserName `y
        let iffStmt ← withLocalDeclD x fa fun xv => withLocalDeclD y fb fun yv => do
          mkForallFVars #[xv, yv] (mkIff (← mkEq (mkApp (mkConst f) xv) yv) (← mkEq xv (mkApp (mkConst g) yv)))
        let (xi, yi, fi, gi) := (mkIdent x, mkIdent y, mkIdent f, mkIdent g)
        let iffTac ← `(tactic| (intro $xi:ident $yi:ident; cases $xi:ident <;> cases $yi:ident <;> simp [$fi:ident, $gi:ident]))
        if let some ipf ← proveBy iffStmt iffTac then facts := facts.push (iffStmt, ipf)
  -- Each map's preimages, inverse or not: `f x = c ↔ x = a₁ ∨ …` for each constant `c` of the
  -- target (the `a`s the constants `f` sends to `c`; `False` for none), and `c = f x` alike. A law
  -- of the new version reads a mapped value under a binder (`∃ k, ekS (kind (nth s k)) = .Config`)
  -- where the map's inverse is not in the leaf and no ground enum fact applies: it is then the old
  -- version's statement, and the unfolded `if` chain never reaches the solver.
  for (f, fa, fb) in maps do
    let some na ← enumInductive? fa | continue
    let some nb ← enumInductive? fb | continue
    let some (.inductInfo ia) := (← getEnv).find? na | continue
    let some (.inductInfo ib) := (← getEnv).find? nb | continue
    let fi := mkIdent f
    for cb in ib.ctors do
      let c := mkConst cb
      let mut pre : Array Expr := #[]
      for ca in ia.ctors do
        let a := mkConst ca
        if (← proveBy (← mkEq (mkApp (mkConst f) a) c) (← `(tactic| simp [$fi:ident]))).isSome then
          pre := pre.push a
      let x ← mkFreshUserName `x
      for flip in [false, true] do
        let stmt ← withLocalDeclD x fa fun xv => do
          let fx := mkApp (mkConst f) xv
          let lhs ← if flip then mkEq c fx else mkEq fx c
          let rhs ← pre.foldrM (init := none) fun a acc => do
            let eq ← mkEq xv a
            return some (match acc with | none => eq | some r => mkOr eq r)
          mkForallFVars #[xv] (mkIff lhs (rhs.getD (mkConst ``False)))
        let tac ← `(tactic| (intro $(mkIdent x):ident; cases $(mkIdent x):ident <;> simp [$fi:ident]))
        if let some pf ← proveBy stmt tac then facts := facts.push (stmt, pf)
  if facts.isEmpty then throwError "chain_enum_roundtrip: no enum maps"
  -- Rewrite with the proofs themselves (as hypotheses, `at *` would rewrite them to `True` too),
  -- then keep them as hypotheses for what follows (a law's rewriting may expose `f (g x)` later).
  let lemmas ← facts.mapM fun (_, pf) => do
    `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax pf):term)
  evalTactic (← `(tactic| try simp only [$lemmas,*] at *))
  let mut g ← getMainGoal
  for ((stmt, pf), i) in facts.zipIdx do
    let (_, g') ← (← g.assert ((`enum_roundtrip).appendIndexAfter i) stmt pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- The conjuncts of a proof `h : A ∧ B ∧ …` (nested on both sides), as proofs. -/
partial def conjuncts (h : Expr) : MetaM (Array Expr) := do
  let ty ← whnfR (← inferType h)
  if ty.isAppOfArity ``And 2 then
    return (← conjuncts (mkProj ``And 0 h)) ++ (← conjuncts (mkProj ``And 1 h))
  return #[h]

/-- `chain_split_hyps`: each hypothesis that is a conjunction becomes its conjuncts, one hypothesis
each (the laws of an `assumptions` hypothesis, the clauses of a coupling), with distinct names. -/
syntax (name := chainSplitHyps) "chain_split_hyps" (&" keep " "[" ident,* "]")? : tactic

@[tactic chainSplitHyps] def evalChainSplitHyps : Tactic := fun stx => withMainContext do
  let pins := stx[1][2].getSepArgs.map Syntax.getId
  let mut g ← getMainGoal
  let mut i := 0
  let legacy := chain.legacyContext.get (← getOptions)
  for d in ← getLCtx do
    if d.isImplementationDetail || pins.contains d.userName then continue
    unless ← isProp d.type do continue
    let cs ← conjuncts d.toExpr
    if cs.size ≤ 1 then continue
    for (c, part) in cs.zipIdx do
      let base := if legacy then (`hyp).appendIndexAfter i else
        Name.mkSimple s!"{d.userName.eraseMacroScopes}_{part}"
      let name ← if legacy then pure base else g.withContext do getUnusedUserName base
      let (_, g') ← (← g.assert name (← inferType c) c).intro1P
      g := g'
      i := i + 1
    g ← g.clear d.fvarId
  replaceMainGoal [g]

/-- The closed subterms of `e` that are applications of a constant or a local (the ground terms a
law may be instantiated at). -/
def groundApps (e : Expr) : Array Expr :=
  (subterms e).filter fun s => !s.hasLooseBVars && s.isApp &&
    (s.getAppFn.isFVar || (s.getAppFn.isConst && !logical s.getAppFn.constName!))
where
  logical (n : Name) : Bool :=
    [``And, ``Or, ``Not, ``Iff, ``Eq, ``Ne, ``ite, ``dite, ``LE.le, ``LT.lt, ``HAdd.hAdd, ``HSub.hSub,
     ``HMul.hMul, ``Decidable.decide, ``OfNat.ofNat].contains n

/-- `chain_instantiate`: each quantified hypothesis (a law, a coupling clause) instantiated at the
leaf's ground terms, by a pattern: a subterm of its body that is an application of a constant or a
local and mentions every bound variable, matched against the leaf's ground terms with the same
head (up to reducible unfolding). At most 64 instances a hypothesis. With `ground`, the quantified
hypotheses are then removed, so that the solver gets ground facts only (it is incomplete on the
quantified ones, and does not reconstruct some of its answers on them). -/
syntax (name := chainInstantiate) "chain_instantiate" (&" ground")? : tactic

@[tactic chainInstantiate] def evalChainInstantiate : Tactic := fun stx => withMainContext do
  let ground := !stx[1].isNone
  let mut terms : Array Expr := #[]
  let mut quantified : Array LocalDecl := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    -- (Nested: a `←` inside `&&` would run even when `ty` is not a `∀`.)
    let isLaw ← if ty.isForall then do pure !(← isProp ty.bindingDomain!) else pure false
    if isLaw then quantified := quantified.push d
    else terms := terms ++ groundApps ty
  terms := terms ++ groundApps (← instantiateMVars (← getMainTarget))
  if quantified.isEmpty then
    if ground then return else throwError "chain_instantiate: no quantified hypothesis"
  let mut facts : Array (Expr × Expr) := #[]
  -- Each law's variables and patterns.
  let mut laws : Array (LocalDecl × Nat) := #[]
  for d in quantified do
    -- The leading variables (not the premises, which stay an implication in the instance).
    let k ← forallTelescopeReducing (← instantiateMVars d.type) fun ys _ => do
      let mut k := 0
      for y in ys do
        if ← isProp (← inferType y) then break
        k := k + 1
      return k
    if k != 0 then laws := laws.push (d, k)
  let mut count : Std.HashMap FVarId Nat := {}
  -- Two rounds: an instance's own terms (an insertion law's instance mentions the bag before the
  -- insertion) may match another law.
  -- The leaf's terms by head symbol and arity (a pattern is matched only against those), each once.
  let key (e : Expr) : String :=
    let f := e.getAppFn
    s!"{if f.isFVar then f.fvarId!.name else f.constName?.getD .anonymous}/{e.getAppNumArgs}"
  let mut seenTerms : ExprSet := {}
  let mut byHead : Std.HashMap String (Array Expr) := {}
  for s in terms do
    unless seenTerms.contains s do
      seenTerms := seenTerms.insert s
      byHead := byHead.insert (key s) ((byHead.getD (key s) #[]).push s)
  let mut seenFacts : ExprSet := {}
  let mut nTerms := seenTerms.size
  for _ in [0:2] do
    let mut newFacts : Array (Expr × Expr) := #[]
    for (d, k) in laws do
      let (xs, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type) (some k)
      -- Patterns: applications in the body that mention every variable.
      let body ← instantiateMVars body
      -- (Not under the body's own binders: a term with a loose bound variable matches nothing.)
      let apps := (subterms body).filter fun s =>
        s.isApp && !s.hasLooseBVars &&
          (s.getAppFn.isFVar || (s.getAppFn.isConst && !groundApps.logical s.getAppFn.constName!))
      let pats := apps.filter fun s => xs.all fun v => (s.find? (· == v)).isSome
      if pats.isEmpty then
        -- No pattern covers every variable (`holds N1 ∧ holds N2 → N1 = N2`): each variable's
        -- values from the patterns that mention it, and their combinations (at most 64).
        let mut values : Array (Array Expr) := #[]
        for v in xs do
          let mut vs : Array Expr := #[]
          for p in apps.filter (fun s => (s.find? (· == v)).isSome) do
            for t in byHead.getD (key p) #[] do
              let saved ← saveState
              if (← withReducible <| isDefEq p t) then
                let a ← instantiateMVars v
                saved.restore
                unless a.hasExprMVar || vs.contains a do vs := vs.push a
              else saved.restore
          values := values.push vs
        let mut combos : Array (Array Expr) := #[#[]]
        for vs in values do
          combos := (combos.flatMap fun c => vs.map (c.push ·)).extract 0 64
        for args in combos do
          if args.size != xs.size || count.getD d.fvarId 0 ≥ 64 then continue
          let inst := mkAppN d.toExpr args
          unless (← observing? (check inst)).isSome do continue
          let instTy ← instantiateMVars (← inferType inst)
          unless seenFacts.contains instTy do
            seenFacts := seenFacts.insert instTy
            newFacts := newFacts.push (instTy, inst)
            count := count.insert d.fvarId (count.getD d.fvarId 0 + 1)
      for p in pats do
        for t in byHead.getD (key p) #[] do
          if count.getD d.fvarId 0 ≥ 64 then break
          let saved ← saveState
          if (← withReducible <| isDefEq p t) then
            let args ← xs.mapM instantiateMVars
            saved.restore
            if args.any (·.hasExprMVar) then continue
            let inst := mkAppN d.toExpr args
            -- Matching assigns a variable without checking its type: check the instance.
            unless (← observing? (check inst)).isSome do continue
            let instTy ← instantiateMVars (← inferType inst)
            unless seenFacts.contains instTy do
              seenFacts := seenFacts.insert instTy
              newFacts := newFacts.push (instTy, inst)
              count := count.insert d.fvarId (count.getD d.fvarId 0 + 1)
          else
            saved.restore
    if newFacts.isEmpty then break
    facts := facts ++ newFacts
    for (ty, _) in newFacts do
      for s in groundApps ty do
        unless seenTerms.contains s || nTerms ≥ 4000 do
          seenTerms := seenTerms.insert s
          byHead := byHead.insert (key s) ((byHead.getD (key s) #[]).push s)
          nTerms := nTerms + 1
  if facts.isEmpty && !ground then throwError "chain_instantiate: no instance"
  let mut g ← getMainGoal
  for ((ty, pf), i) in facts.zipIdx do
    let (_, g') ← (← g.assert ((`inst).appendIndexAfter i) ty pf).intro1P
    g := g'
  if ground then
    for d in quantified do
      g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- The λ-terms `e` passes as an argument to a function (a state update's new value, `setSingle k
(fun x => v) f`): closed (no loose bound variable, no metavariable), and not a quantifier's body
(`Exists`), in order, without repeats. -/
partial def argLambdas (e : Expr) : Array Expr :=
  (go e false).foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
where
  go (e : Expr) (quantified : Bool) : Array Expr :=
    match e with
    | .app .. =>
      let f := e.getAppFn
      let binder := f.isConstOf ``Exists || f.isConstOf ``Classical.choose
      e.getAppArgs.foldl (init := go f false) fun acc a => acc ++ go a binder
    | .lam _ t b _ =>
      let here := if !quantified && !e.hasLooseBVars && !e.hasMVar then #[e] else #[]
      -- Inside a generalized λ nothing more is taken: its body goes into the pointwise equation.
      if here.isEmpty then go t false ++ go b false else here
    | .forallE _ t b _ => go t false ++ go b false
    | .letE _ t v b _ => go t false ++ go v false ++ go b false
    | .mdata _ b => go b quantified
    | _ => #[]

/-- `chain_generalize_lambdas`: each λ the goal or a hypothesis passes as an argument (`argLambdas`)
made a fresh function `f` with its pointwise equation `∀ xs, f xs = body` (equivalent: `f` is that
λ). SMT-LIB has no λ; the equation is first order. -/
elab "chain_generalize_lambdas" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut found : Array Expr := argLambdas (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    for l in argLambdas (← instantiateMVars d.type) do
      unless found.contains l do found := found.push l
  let mut k := 0
  for l in found.toList.take 16 do
    g ← g.withContext do
      let hyps := (← getLCtx).foldl (init := #[]) fun acc d =>
        if !d.isImplementationDetail && (d.type.find? (· == l)).isSome then acc.push d.fvarId else acc
      let fName := Name.mkSimple s!"lam{k}"
      let (_, fvars, g1) ← g.generalizeHyp #[{ expr := l, xName? := fName, hName? := Name.mkSimple s!"lam{k}_def" }] hyps
      g1.withContext do
        if fvars.isEmpty then return g1
        let lctx ← getLCtx
        -- The generalization's own equation `l = f` (the last of its new locals).
        let some hd := lctx.findFromUserName? (Name.mkSimple s!"lam{k}_def") | return g1
        let f := mkFVar fvars[0]!
        let ty ← inferType f
        let pointwise ← forallTelescopeReducing ty fun xs _ => do
          let mut h ← mkEqSymm hd.toExpr
          for x in xs do h ← mkCongrFun h x
          let lhs := mkAppN f xs
          let rhs := (mkAppN l xs).headBeta
          let stmt ← mkEq lhs rhs
          return (← mkForallFVars xs stmt, ← mkLambdaFVars xs (← mkExpectedTypeHint h stmt))
        let g2 ← g1.assert (Name.mkSimple s!"lam{k}_pt") pointwise.1 pointwise.2
        let (_, g3) ← g2.intro1P
        g3.tryClear hd.fvarId
    k := k + 1
  replaceMainGoal [g]

/-- `chain_record_goal`: with `chain.solverGoals`, record the goal for the leaf whose closers run. -/
elab "chain_record_goal" : tactic => withMainContext do
  let opts ← getOptions
  let key := chain.currentLeaf.get opts
  -- The `smt` closer's preparation is `chain_prepare`'s: kept, plainly printed, for the residual's report.
  if key.endsWith " smt" && !chain.unprunedRetry.get opts then
    let s ← tryCatchRuntimeEx (withCurrHeartbeats do return toString (← ppGoal (← getMainGoal)))
      fun _ => return "(not printed: out of heartbeats)"
    let trimmed := "\n".intercalate ((s.splitOn "\n").map fun l =>
      if l.length ≤ preparedLine then l else (l.take preparedLine).toString ++ " …")
    preparedGoals.modify (·.insert (String.ofList (key.toList.take (key.length - 4))) trimmed)
  unless chain.solverGoals.get opts do return
  -- With the annotations a re-elaboration needs (`pp.analyze`): a diagnostic, to replay the goal.
  let s ← withTheReader Core.Context (fun c => { c with options := c.options.setBool `pp.analyze true }) do
    return toString (← ppGoal (← getMainGoal))
  let key := if chain.unprunedRetry.get opts then key ++ " unpruned" else key
  solverGoals.modify (·.insert key s)

/-- The locals of `e` that are neither types nor instances (the model's functions and constants,
variables). An instance local (a class over the sorts) occurs in every law about its class, so
relating through it would relate every law to every leaf that uses the class once. -/
def symbolsOf (e : Expr) : MetaM FVarIdSet := do
  let mut out : FVarIdSet := {}
  for f in (collectFVars {} e).fvarIds do
    let ty ← inferType (mkFVar f)
    if (← whnfR ty).isSort then continue
    if (← isClass? ty).isSome then continue
    out := out.insert f
  return out

/-- `e` with each field projection of a structure literal reduced to the field (`Theory.f (Theory.mk
… f …)` to `f`, also as a `.proj` or an unfolded projection function's β-redex): definitionally
equal. -/
def reduceProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    -- A projection function unfolded by an earlier simp leaves `(fun … self => self.f) … r`.
    if e.isApp && e.getAppFn.isLambda then return .visit e.headBeta
    if e.isProj then
      if let some r ← Meta.reduceProj? e then return .visit r
      return .continue
    let some f := e.getAppFn.constName? | return .continue
    unless (← getProjectionFnInfo? f).isSome do return .continue
    let r ← whnfR e
    return if r == e then .continue else .visit r)

/-- `chain_reduce_projs`: the goal and every hypothesis with the field projections of structure
literals reduced (`reduceProjs`). A leaf can keep a theory or state record built whole under a field
access, which reads to the solver as a constructor of every field (it then unfolds it, out of
budget) and relates the leaf to every hypothesis about any field. -/
elab "chain_reduce_projs" : tactic => withMainContext do
  let mut g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let target' ← reduceProjs target
  if target' != target then g ← g.replaceTargetDefEq target'
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    let ty' ← reduceProjs ty
    if ty' != ty then g ← g.replaceLocalDeclDefEq d.fvarId ty'
  replaceMainGoal [g]

/-- What a hypothesis is about, for relating it: a folded clause `M.c … th` (an assumption law kept
folded for tactics, applied to the whole theory record) read as its body, the definition unfolded and
the record's fields projected, so that it mentions the theory functions it uses, not all of them. -/
def aboutOf (ty : Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? ty | return ← reduceProjs ty
  reduceProjs body.headBeta

/-- The constants of `e` from outside Lean's own library (`Init`, `Std`, `Lean`): the model's
definitions and the library operations its laws are about (a law over bound variables relates to a
leaf only through them). -/
def constantsOf (e : Expr) : MetaM NameSet := do
  let env ← getEnv
  let core (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => let m := env.header.moduleNames[i.toNat]!
                m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean
    | none => false
  return e.getUsedConstants.foldl (init := {}) fun s c => if core c then s else s.insert c

/-- Whether a local of a function type occurs in `e` as a value (an argument, as in a theory record
`{ f := f, … }` passed to a function), not only applied: the solver's front end then needs an
inhabitant of that function type, which it cannot represent. -/
partial def hasFunctionValue (e : Expr) : MetaM Bool := do
  match e with
  | .app .. =>
    for a in e.getAppArgs do
      -- (Nested: a `←` inside `&&` would run, here `inferType`, on a bound variable too.)
      if a.isFVar then
        if (← whnfR (← inferType a)).isForall then return true
      if ← hasFunctionValue a then return true
    hasFunctionValue e.getAppFn
  | .lam _ t b _ | .forallE _ t b _ => return (← hasFunctionValue t) || (← hasFunctionValue b)
  | .letE _ t v b _ => return (← hasFunctionValue t) || (← hasFunctionValue v) || (← hasFunctionValue b)
  | .mdata _ b | .proj _ _ b => hasFunctionValue b
  | _ => return false

/-- `chain_prune`: keep hypotheses reachable through shared locals other than types and instances,
and those using one of the goal's constants outside Lean's library. With no explicit depth, follow
the links to a fixed point and keep facts without local symbols. The first automatic query uses
two rounds to keep its premise set small. With `paths`, also start from branch conditions.
Clear unused hypotheses and locals. -/
syntax (name := chainPrune) "chain_prune" (num)? (&" keep " "[" ident,* "]")? (&" paths")? : tactic

@[tactic chainPrune] def evalChainPrune : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let depth := stx[1][0].isNatLit?
  let mut pinned : FVarIdSet := {}
  for ident in stx[2][2].getSepArgs do
    let name := ident.getId
    let some d := (← getLCtx).findFromUserName? name
      | throwErrorAt ident "chain_prepare: unknown local '{name}'"
    pinned := pinned.insert d.fvarId
  let goal ← instantiateMVars (← g.getType)
  let mut syms ← symbolsOf goal
  -- Constants relate a hypothesis to the goal's own only: through a guard's operations (a set's
  -- membership) every law about them would come along.
  let consts ← constantsOf goal
  let mut props : Array (LocalDecl × FVarIdSet × NameSet × Bool) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      let about ← aboutOf ty
      let symbols ← symbolsOf about
      if !stx[3].isNone && d.userName.eraseMacroScopes.toString.startsWith "hcond" then
        pinned := pinned.insert d.fvarId
        syms := symbols.toList.foldl (·.insert ·) syms
      props := props.push (d, symbols, ← constantsOf about, ← hasFunctionValue about)
  let isFn (f : FVarId) : MetaM Bool := do return (← whnfR (← inferType (mkFVar f))).isForall
  let mut kept := pinned
  for _ in [0:depth.getD (props.size + 1)] do
    let previous := kept.size
    let mut next := syms
    for (d, s, cs, fnValue) in props do
      if kept.contains d.fvarId then continue
      -- A hypothesis that passes functions as values is kept only for a shared function, not for a
      -- shared variable alone (a guard about `x` that also hands the whole theory to a function).
      let shared := s.toList.filter syms.contains
      let related ← if fnValue then shared.anyM (fun f => (isFn f : MetaM Bool))
        else pure ((depth.isNone && s.isEmpty) || !shared.isEmpty || cs.toList.any consts.contains)
      if related then
        kept := kept.insert d.fvarId
        next := s.toList.foldl (·.insert ·) next
    syms := next
    if kept.size == previous then break
  let mut g := g
  for (d, _, _) in props.reverse do
    unless kept.contains d.fvarId do g ← g.tryClear d.fvarId
  let lctx := (← g.getDecl).lctx
  let dropped := props.foldl (fun n (d, _, _, _) => if lctx.contains d.fvarId then n else n + 1) 0
  let key := chain.currentLeaf.get (← getOptions)
  if key.endsWith " smt" then prunedPremises.modify (·.insert key dropped)
  -- Then the locals nothing mentions any more (latest first).
  for d in (← g.getDecl).lctx.decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail || pinned.contains d.fvarId then continue
    if ← isProp d.type then continue
    if (← whnfR d.type).isSort then continue
    -- An instance stays (a sort's `Inhabited` gives the solver the `Nonempty` it needs).
    if (← isClass? d.type).isSome then continue
    g ← g.tryClear d.fvarId
  replaceMainGoal [g]

/-- Whether `e` (a law, under its `∀`s) is an equation whose right side is one of its variables, or a
conjunction of such: a read law `f (g x₀ … xₙ) = xᵢ`. Rewriting by it only shrinks a term. -/
partial def isReadLaw (e : Expr) : MetaM Bool := forallTelescopeReducing e fun xs body => do
  let body ← whnfR body
  if body.isAppOfArity ``And 2 then
    return (← isReadLaw (← mkForallFVars xs (body.getArg! 0))) && (← isReadLaw (← mkForallFVars xs (body.getArg! 1)))
  if body.isAppOfArity ``Eq 3 then
    let rhs := body.getArg! 2
    return rhs.isFVar && xs.contains rhs && !(body.getArg! 1).isFVar
  return false

/-- `chain_read_laws`: rewrite the leaf (goal and hypotheses) by the hypotheses that are read laws
(`∀ x̄, f (g x̄) = xᵢ`, a theory's constructor read through a projection): the solver then never
sees a constructor applied under a projection (a 14-argument record builder), only its argument. -/
elab "chain_read_laws" : tactic => withMainContext do
  let mut thms : SimpTheorems := {}
  let mut laws : FVarIdSet := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    unless ty.isForall do continue
    if ← isReadLaw ty then
      thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
      laws := laws.insert d.fvarId
  if laws.isEmpty then throwError "chain_read_laws: none"
  -- The goal and every other hypothesis (the laws themselves would rewrite to `True`).
  let mut others : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || laws.contains d.fvarId then continue
    if ← isProp d.type then others := others.push d.fvarId
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← simpGoal (← getMainGoal) ctx (fvarIdsToSimp := others)
  match res with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

/-- `chain_generalize_records`: each record built in the leaf with functions among its fields (a
theory `{ f := f, … }` handed to a function) becomes a variable, in the goal and every hypothesis
that mentions it. The solver cannot represent those functions as values; proving the generalised
leaf proves the leaf. -/
elab "chain_generalize_records" : tactic => withMainContext do
  let env ← getEnv
  let mut found : Array Expr := #[]
  let mut tys := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if ← isProp d.type then tys := tys.push (← instantiateMVars d.type)
  for ty in tys do
    for s in subterms ty do
      if s.hasLooseBVars || found.contains s then continue
      let some c := s.getAppFn.constName? | continue
      let some (.ctorInfo ci) := env.find? c | continue
      unless isStructure env ci.induct && s.getAppNumArgs == ci.numParams + ci.numFields do continue
      let fnArg ← s.getAppArgs.anyM fun a => do
        if a.isFVar then return (← whnfR (← inferType a)).isForall else return false
      if fnArg then found := found.push s
  if found.isEmpty then throwError "chain_generalize_records: none"
  -- Named in the leaf's report: a leaf the solver closes only after this proves a stronger goal.
  let shown ← found.zipIdx.mapM fun (s, i) => do
    let text := toString (← ppExpr s)
    return s!"record{i} := {if text.length ≤ 300 then text else (text.take 300).toString ++ "…"}"
  generalizedTerms.modify (·.insert (chain.currentLeaf.get (← getOptions)) shown)
  let mut g ← getMainGoal
  for (s, i) in found.zipIdx do
    g ← g.withContext do
      let mut mention : Array FVarId := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).containsFVar d.fvarId then continue
        if ((← instantiateMVars d.type).find? (· == s)).isSome then mention := mention.push d.fvarId
      let (reverted, g1) ← g.revert mention
      let (_, g2) ← g1.generalize #[{ expr := s, xName? := some ((`record).appendIndexAfter i) }]
      let (_, g3) ← g2.introNP reverted.size
      return g3
  replaceMainGoal [g]

/-- `chain_flatten`'s unfoldable definitions, by the (sorted) modules a leaf mentions: one Lean process
elaborates one file, whose models do not change while it runs. -/
initialize flattenUnfoldable : IO.Ref (Array (Array Name × NameSet)) ← IO.mkRef #[]

/-- `chain_flatten`: make a leaf first order for the solver. The model's own definitions (its
assumption laws, clauses, ghost definitions) are unfolded in the goal and every hypothesis; each
local whose type is a module's state or theory structure is split into its fields (`cases`); each
local's type is put in weak head normal form (a field's dispatcher type becomes the plain function
type it stands for); and projections of the constructors are reduced. -/
elab "chain_flatten" : tactic => do
  -- The model's own definitions (its assumption laws, clauses, ghost definitions) unfolded in the
  -- goal and every hypothesis.
  withMainContext do
    let mut mods := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        for m in ← mentionedModules (← instantiateMVars d.type) do
          unless mods.contains m do mods := mods.push m
    for m in ← mentionedModules (← instantiateMVars (← getMainTarget)) do
      unless mods.contains m do mods := mods.push m
    let mut g ← getMainGoal
    -- The unfoldable definitions depend only on the modules a leaf mentions: computed once per set of
    -- modules in this file (a fold over the whole environment, Mathlib's included, costs seconds).
    let key := mods.qsort (·.toString < ·.toString)
    let pred ← match (← flattenUnfoldable.get).find? (·.1 == key) with
      | some (_, ok) => pure ok
      | none => do
        let env ← getEnv
        let keep (n : Name) := mods.any (·.isPrefixOf ((privateToUserName? n).getD n)) || isPrivateName n
        let cs := ((importedConstants env keep) ++ (← localConstants env).filter keep).foldl
          (init := ({} : NameSet)) fun acc n => acc.insert n
        let mut ok : NameSet := {}
        for c in cs.toList do
          if ← unfoldableIn mods c then ok := ok.insert c
        flattenUnfoldable.modify (·.push (key, ok))
        pure ok
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let ty ← deltaExpand (← instantiateMVars d.type) (pred.contains ·)
      if ty != d.type then g ← g.replaceLocalDeclDefEq d.fvarId ty
    let tgt ← deltaExpand (← instantiateMVars (← g.getType)) (pred.contains ·)
    g ← g.replaceTargetDefEq tgt
    replaceMainGoal [g]
  replaceMainGoal [← splitLeafRecords (← getMainGoal)]
  withMainContext do
    let mut g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      let ty' ← whnfD d.type
      if ty' != d.type && !(← isProp d.type) then
        g ← g.replaceLocalDeclDefEq d.fvarId ty'
    replaceMainGoal [g]
  if chain.legacyContext.get (← getOptions) then
    evalTactic (← `(tactic| dsimp only [getFrom, readFrom, id_eq] at *))
  else
    evalTactic (← `(tactic| dsimp (config := { failIfUnchanged := false }) only [getFrom, readFrom, id_eq] at *))

/-! ### `chain_reuse_own`, `chain_reuse_walk`: the clause's own witnesses, the closer `reuse`

A coupling or step leaf states a clause at the post-state from the same clause at the pre-state.
When the clause has an `∃`, its witness is usually the one it had before the step. `chain_reuse_own`
finds that pre-state hypothesis (as `chain_frame` does); after the usual preparation,
`chain_reuse_walk` walks the goal and it together through the same structure (`∀` with the same
variable, `→` with the pre-state premise discharged, `∧`, `∃` with the hypothesis's witness, one
layer of a defined symbol on both sides) and closes what is left with `grind`, `simp_all` or `smgmt`
(trust off: the proof is reconstructed). It never chooses another witness: a leaf that needs one
fails, and the leaf is left as it was. A clause with no `∃` (in its statement, or one layer down in a
definition or law it applies) is not attempted (`reuseClauseHasExists`). -/

/-- `chain_reuse_own`: the leaf's own clause at the pre-state, as the hypothesis `reuse_own`: a
conjunct of a hypothesis with the goal's head (`chain_frame`'s lookup). -/
elab "chain_reuse_own" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some head := tgt.getAppFn.consumeMData.constName?
    | throwError "chain_reuse_witness: no pre-state clause (the leaf is not a clause)"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    for c in ← conjuncts d.toExpr do
      let cty ← instantiateMVars (← inferType c)
      if cty.getAppFn.consumeMData.constName? == some head then
        let (_, g') ← (← g.assert `reuse_own cty c).intro1P
        replaceMainGoal [g']
        return
  throwError "chain_reuse_witness: no pre-state clause"

/-- The finisher on a goal with no quantifier left to choose: `grind`, `simp_all`, then `smgmt` with
trust off (its proof reconstructed), its time what is left of the closer's. -/
private def reuseFinish (g : MVarId) (withSolver := true) : TacticM Bool := do
  let saved ← saveState
  let messages ← Core.getMessageLog
  -- A tactic run with error recovery can log an error and leave no goal: not closed.
  -- Each attempt with its own heartbeats; a limit reached (a runtime exception) fails the attempt only.
  let attempt (tac : TSyntax `tactic) : TacticM Bool := do
    let closed ← tryCatchRuntimeEx (do
        let rest ← withCurrHeartbeats <| withoutRecover <| Tactic.run g (evalTactic tac)
        return rest.isEmpty && !(← Core.getMessageLog).hasErrors)
      fun e => do if e.isInterrupt then throw e else return false
    if closed then return true
    saved.restore
    Core.setMessageLog messages
    return false
  for tac in #[← `(tactic| grind), ← `(tactic| (simp_all; done))] do
    if ← attempt tac then return true
  unless withSolver do return false
  let deadline := chain.closerDeadline.get (← getOptions)
  let now ← IO.monoMsNow
  let opts ← getOptions
  let seconds := if deadline == 0 then InVeil.replayTime opts 10 else (deadline - min deadline now) / 1000
  if seconds == 0 then return false
  withOptions (fun o =>
      let o := Smgmt.smt.trust.set (Smgmt.smt.portfolio.set o false) false
      Smgmt.smt.budget.set (Smgmt.smt.timeout.set o seconds) seconds) <|
    attempt (← `(tactic| smgmt))

/-- Unfold one layer of the head of `e`, a definition or a symbol a local law defines (`∀ x̄, f x̄ ↔ R`
or `f x̄ = R`): the new expression and a proof that `e` equals it (none: definitional). -/
private def unfoldHead? (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let env ← getEnv
  let own (x : Expr) : Bool := match x.getAppFn.consumeMData.constName? with
    | some c => !libraryConstant env c
    | none => false
  if own e then
    if let some e' ← unfoldDefinition? e then return some (e'.headBeta, none)
  if let some (ty, l, r) := e.eq? then
    if r.isConstOf ``Bool.true && own l then
      if let some l' ← unfoldDefinition? l then return some (mkApp3 (mkConst ``Eq [1]) ty l'.headBeta r, none)
  let some n ← atomHead? e | return none
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName == `reuse_own then continue
    unless ← isProp d.type do continue
    let s ← saveState
    let (ms, _, law) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
    let law ← instantiateMVars law
    let parts : Option (Expr × Expr × Bool) := match law.iff? with
      | some (l, r) => some (l, r, true)
      | none => law.eq?.map fun (_, l, r) => (l, r, false)
    let some (lhs, rhs, isIff) := parts | s.restore; continue
    unless (← atomHead? lhs) == some n do s.restore; continue
    if ← isDefEq lhs e then
      let proof ← instantiateMVars (mkAppN d.toExpr ms)
      let rhs ← instantiateMVars rhs
      if proof.hasExprMVar || rhs.hasExprMVar then s.restore; continue
      let eq ← if isIff then mkPropExt proof else pure proof
      return some (rhs, some eq)
    s.restore
  return none

/-- Walk `g` and the pre-state proof `h` of the same clause together; throws (the caller restores)
when they part or the rest does not close. -/
private partial def reuseWalk (g : MVarId) (h : Expr) : TacticM Unit := g.withContext do
  let gt ← whnfR (← instantiateMVars (← g.getType))
  let ht ← whnfR (← instantiateMVars (← inferType h))
  match gt, ht with
  | .forallE _ gd gb _, .forallE _ hd hb _ =>
    if !gb.hasLooseBVars && !hb.hasLooseBVars && (← isProp gd) then
      -- `A' → B'` and `A → B`: the post-state premise introduced, the pre-state one discharged.
      let (_, g') ← g.intro1P
      g'.withContext do
        let mut premise : Option Expr := none
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if ← isDefEq d.type hd then premise := some d.toExpr; break
        if premise.isNone then
          let m ← mkFreshExprSyntheticOpaqueMVar hd
          if ← reuseFinish m.mvarId! (withSolver := false) then premise := some (← instantiateMVars m)
        let some p := premise | throwError "chain_reuse_witness: premise not discharged"
        reuseWalk g' (mkApp h p)
    else
      unless ← isDefEq gd hd do throwError "chain_reuse_witness: the clauses part at a ∀"
      let (x, g') ← g.intro1P
      reuseWalk g' (mkApp h (mkFVar x))
  | _, _ =>
  if gt.isAppOfArity ``And 2 && ht.isAppOfArity ``And 2 then
    let l ← mkFreshExprSyntheticOpaqueMVar (gt.getArg! 0)
    let r ← mkFreshExprSyntheticOpaqueMVar (gt.getArg! 1)
    g.assign (mkApp4 (mkConst ``And.intro) (gt.getArg! 0) (gt.getArg! 1) l r)
    let h' ← mkExpectedTypeHint h ht
    reuseWalk l.mvarId! (mkProj ``And 0 h')
    reuseWalk r.mvarId! (mkProj ``And 1 h')
    return
  if gt.isAppOfArity ``Exists 2 && ht.isAppOfArity ``Exists 2 then
    -- The hypothesis's witness, given to the goal.
    let (fh, g1) ← g.note `reuse_pre (← mkExpectedTypeHint h ht)
    let #[sg] ← g1.cases fh | throwError "chain_reuse_witness: cannot open the ∃"
    let #[w, hw] := sg.fields | throwError "chain_reuse_witness: cannot open the ∃"
    sg.mvarId.withContext do
      let gt' ← whnfR (← instantiateMVars (← sg.mvarId.getType))
      let p := gt'.getArg! 1
      unless ← isDefEq (← inferType w) (gt'.getArg! 0) do throwError "chain_reuse_witness: the witnesses' types differ"
      let body ← mkFreshExprSyntheticOpaqueMVar (p.beta #[w])
      sg.mvarId.assign (mkApp4 (mkConst ``Exists.intro [← getLevel (gt'.getArg! 0)]) (gt'.getArg! 0) p w body)
      reuseWalk body.mvarId! hw
    return
  -- One layer of a defined head, on both sides the same way.
  let gHead ← atomHead? gt
  if gHead.isSome && gHead == (← atomHead? ht) then
    if let (some (gt', gp), some (ht', hp)) := (← unfoldHead? gt, ← unfoldHead? ht) then
      let g' ← match gp with
        | none => g.replaceTargetDefEq gt'
        | some eq => g.replaceTargetEq gt' eq
      let h' ← match hp with
        | none => mkExpectedTypeHint h ht'
        | some eq => mkEqMP eq h
      return ← reuseWalk g' h'
  -- What is left: the finisher, with the pre-state part in the context.
  let (_, g') ← g.note `reuse_pre (← mkExpectedTypeHint h ht)
  unless ← reuseFinish g' do
    if mentionsExists gt then
      throwError "chain_reuse_witness: new witness needed (the clauses part before an ∃)"
    throwError "chain_reuse_witness: finisher failed"

/-- `chain_reuse_walk`: close the goal by walking it and `reuse_own` (its own clause at the pre-state)
in lockstep (`reuseWalk`). Fails, changing nothing, when they part or the rest does not close. -/
elab "chain_reuse_walk" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `reuse_own
    | throwError "chain_reuse_witness: no pre-state clause"
  let g ← getMainGoal
  let saved ← saveState
  -- A finisher that fails may log its own errors: the walk's reason is what the leaf reports.
  let messages ← Core.getMessageLog
  try
    reuseWalk g d.toExpr
    replaceMainGoal []
  catch e =>
    saved.restore
    Core.setMessageLog messages
    throw e

/-- `chain_frame`: the frame rule, with no solver. A clause at the post-state is the same
clause at the pre-state, up to definitional unfolding, when the step writes none of the fields
the clause reads (the post-state's other fields are the pre-state's projections): the leaf is
then closed by a conjunct of a hypothesis (the coupling or the invariant at the pre-state). -/
elab "chain_frame" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgtHead := tgt.getAppFn.constName?
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    for c in ← conjuncts d.toExpr do
      let cty ← instantiateMVars (← inferType c)
      -- Only a conjunct with the clause's own head: the frame, not a search.
      unless tgtHead.isSome && cty.getAppFn.constName? == tgtHead do continue
      if ← withCurrHeartbeats <| withNewMCtxDepth <| isDefEq cty tgt then
        g.assign c
        return
  throwError "chain_frame: no hypothesis is the clause at the pre-state"

/-- The assumption clauses as hypotheses of their own: a hypothesis `(M.relationalTransitionSystem …).assumptions th`
(how the generated statements state them) is reduced to `M.Assumptions … th` and its conjunction, and each
clause `M.c … th` (left folded) becomes a hypothesis named `c`. Tactics given for a leaf and the solvers
then see each law (`‹M.c _›`, `assumption`). The folded hypothesis is cleared: each law once. -/
def splitAssumptions (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.getAppFn.isConstOf ``Veil.RelationalTransitionSystem.assumptions do continue
    let mut parts : Array Expr := #[d.toExpr]
    let mut out : Array (Name × Expr × Expr) := #[]
    while !parts.isEmpty do
      let p := parts.back!
      parts := parts.pop
      let pty ← instantiateMVars (← inferType p)
      let head ← whnf pty
      if head.isAppOfArity ``And 2 then
        parts := parts.push (mkProj ``And 1 p) |>.push (mkProj ``And 0 p)
      else if head.isConstOf ``True then
        continue
      else
        -- Name it after the clause (`M.c … th`), the hypothesis printed folded.
        let shown := if pty.getAppFn.isConst then pty else head
        let n := (shown.getAppFn.constName?.map (·.componentsRev.head!)).getD `assumption
        out := out.push (n, shown, p)
    for (n, ty, pf) in out do
      let (_, g') ← (← g.assert n ty pf).intro1P
      g := g'
    -- Only the parts stay: a tactic rewriting with every hypothesis (`simp_all`) would otherwise use
    -- each law twice, folded and on its own.
    g ← g.tryClear d.fvarId
  return g

elab "chain_smt " rlimit:num : tactic => focus do
  let g ← getMainGoal
  let opts ← getOptions
  let deadline := chain.closerDeadline.get opts
  let start ← IO.monoMsNow
  let key := chain.currentLeaf.get opts
  let stage := if chain.unprunedRetry.get opts then "solver with unpruned premises" else "solver"
  let record (backend text : String) : TacticM Unit :=
    unless key.isEmpty do
      solverAnswers.modify fun state => state.insert key ((state.getD key #[]).push (failedAnswer backend stage text))
  -- Shorten the first attempt if preparation or an earlier closer used part of the budget.
  let backendMs := InVeil.replayTime opts 15000
  let primaryEnd := start +
    (if deadline == 0 then backendMs else min backendMs ((deadline - start) / 2))
  let calls := if Veil.veil.smt.monoFallback.get opts then 2 else 1
  let seconds := ((primaryEnd - start) + (1000 * calls - 1)) / (1000 * calls)
  let configured := rlimit.getNat
  -- Keep the resource cap in the original units when the wall clock expands.
  let scale := InVeil.replayTime opts 1
  let resources := ((seconds + scale - 1) / scale) * 80000
  let rlimit := if configured == 0 then resources else min configured resources
  let primary ← if seconds == 0 then
      pure (.error "not enough time for another SMT query")
    else
      withOptions (fun o =>
        Veil.veil.smt.timeout.set (Veil.veil.smt.rlimit.set (Veil.veil.smt.trust.set o false) rlimit) seconds) do
        tryOn g (← `(tactic| veil_smt)) (deadline := primaryEnd)
  if let .ok [] := primary then return
  let primaryError := match primary with
    | .error msg => msg
    | .ok _ => "goals left"
  record "smt" primaryError
  let now ← IO.monoMsNow
  let fallbackEnd := earlierDeadline deadline (now + backendMs)
  let seconds := max 1 ((fallbackEnd - now) / 1000)
  let fallback ← withOptions (fun o =>
    let o := Smgmt.smt.trust.set (Smgmt.smt.portfolio.set o false) false
    Smgmt.smt.budget.set (Smgmt.smt.timeout.set o seconds) seconds) do
    -- tryOn restored the prepared goal after veil_smt's failure.
    tryOn g (← `(tactic| smgmt)) (deadline := fallbackEnd)
  match fallback with
  | .ok [] => trace[chain_sim] "smgmt closed {chain.currentLeaf.get opts}"
  | _ =>
    let fallbackError := match fallback with
      | .error msg => msg
      | .ok _ => "goals left"
    record "smgmt" fallbackError
    throwError "veil_smt: {(primaryError.take 260).toString}\nsmgmt: {(fallbackError.take 260).toString}"

/-- Run the two-round query with its usual deadline. If it fails and pruning removed hypotheses,
use any time left for one retry with all prepared premises. A solver timeout without a
countermodel ends the query. -/
elab "chain_smt_retry" "(" tac:tacticSeq ")" : tactic => do
  let original ← getMainGoal
  let saved ← saveState
  evalTactic (← `(tactic| try chain_prune 2))
  let pruned ← getMainGoal
  let opts ← getOptions
  let key := chain.currentLeaf.get opts
  let dropped := (← prunedPremises.get).getD key 0
  if dropped == 0 then
    evalTactic (← `(tactic| ($tac)))
    return
  let deadline := chain.closerDeadline.get opts
  let finish ← `(tactic| ($tac))
  if let .ok [] ← tryOn pruned finish (deadline := deadline) then return
  saved.restore
  setGoals [original]
  let now ← IO.monoMsNow
  let answers := (← solverAnswers.get).getD key #[]
  let skipReason :=
    if deadline != 0 && deadline ≤ now then "closer time budget"
    else if answers.any (·.outcome == "timeout") && !answers.any (·.outcome == "sat") then
      "pruned query reached a solver limit without a countermodel"
    else ""
  unless skipReason.isEmpty do
    solverAnswers.modify fun state => state.insert key ((state.getD key #[]).push {
      closer := "smt", stage := "solver with unpruned premises", outcome := "not attempted",
      message := skipReason })
    throwError "unpruned SMT retry skipped"
  withOptions (chain.unprunedRetry.set · true) (evalTactic finish)

/-- Reduce field reads through the chain on demand. A projection of a mapped record needs
only its selected field; visiting all constructor arguments first expands the composed maps
under every field and under every copy of the record in a clause. -/
private partial def propertyHead (mods : Array Name) (e : Expr) (record := false) : MetaM Expr :=
  withIncRecDepth do
  Core.checkSystem "chain_property"
  let beta := e.headBeta
  if beta != e then return ← propertyHead mods beta record
  let f := e.getAppFn
  match f with
  | .mdata _ b => propertyHead mods (mkAppN b e.getAppArgs) record
  | .letE _ _ v b _ => propertyHead mods (mkAppN (b.instantiate1 v) e.getAppArgs) record
  | .proj _ i r =>
    let r ← propertyHead mods r true
    if let some v ← projectCore? r i then
      propertyHead mods (mkAppN v e.getAppArgs) record
    else
      pure (mkAppN (f.updateProj! r) e.getAppArgs)
  | .const c _ =>
    let args := e.getAppArgs
    if c == ``getFrom || c == ``readFrom || c == ``Veil.FieldRepresentation.get then
      let r ← whnfI e
      if r != e then return ← propertyHead mods r record
      return e
    if let some (.recInfo rec) := (← getEnv).find? c then
      if isNonRecStructure (← getEnv) rec.getMajorInduct then
        if let some major := args[rec.getMajorIdx]? then
          let e' := mkAppN f (args.set! rec.getMajorIdx (← propertyHead mods major true))
          if let some r ← reduceRecMatcher? e' then
            return ← propertyHead mods r record
      return e
    if let some proj ← getProjectionFnInfo? c then
      if let some r := args[proj.numParams]? then
        let r ← propertyHead mods r true
        let extra := args.extract (proj.numParams + 1) args.size
        if let some v ← projectCore? r proj.i then
          return ← propertyHead mods (mkAppN v extra) record
        if !proj.fromClass then
          -- Veil's field accessors can produce kernel projections of the same field.
          let ctor ← getConstInfoCtor proj.ctorName
          return mkAppN (mkProj ctor.induct proj.i r) extra
      return e
    if c == ``id || (!step0Map c && (← localDefinition c)) || (← unfoldableIn mods c) ||
        record && (mods.any (·.isPrefixOf c) || c == ``Veil.canonicalFieldRepresentation) then
      if let some e' ← delta? e then
        return ← propertyHead mods e' record
    return e
  | _ => pure e

private def normalizeProperty (mods : Array Name) (e : Expr) : MetaM Expr :=
  Meta.transform e (skipConstInApp := true)
    (pre := fun e => return .continue (some (← propertyHead mods e)))
    (post := fun e => do
      let r ← propertyHead mods e
      return if r == e then .done e else .visit r)

/-- A scalar field of the pre-state. Projection reduction leaves the record local intact. -/
private def stateRead (e : Expr) : Bool :=
  match e with
  | .proj n _ r => n.componentsRev.head? == some `State && r.isFVar
  | _ => false

/-- Read only the assumed pre-state coupling. Keep the compound-to-field direction
even when the clause was stated the other way around. -/
private def couplingRules (h : Expr) (mods : Array Name) (decision : Bool) : MetaM SimpTheorems := do
  let mut todo := #[h]
  let mut atoms : ExprSet := {}
  let mut facts := #[]
  let mut rules : SimpTheorems := {}
  while let some p := todo.back? do
    todo := todo.pop
    let ty ← instantiateMVars (← inferType p)
    if ty.isAppOfArity ``And 2 then
      todo := todo.push (mkProj ``And 0 p) |>.push (mkProj ``And 1 p)
      continue
    let head ← whnfR ty
    if head.isForall && !head.bindingBody!.isFalse then continue
    let t ← normalizeProperty mods ty
    if let some (_, l, r) := t.eq? then
      let (term, atom, reverse) := if stateRead l then (r, l, true) else (l, r, false)
      if stateRead atom && term.isApp && !(term.find? (· == atom)).isSome then
        let proof ← mkExpectedTypeHint p t
        let proof ← if reverse then mkEqSymm proof else pure proof
        rules ← rules.add (.other (← mkFreshId)) #[] proof
        atoms := atoms.insert atom
        continue
      unless r.isConstOf ``Bool.true || r.isConstOf ``Bool.false do continue
    if t.isApp && !t.isAppOf ``And && !t.isAppOf ``Or && !t.isAppOf ``Exists then
      facts := facts.push (t, p)
  if atoms.isEmpty && !decision then throwError "no coupling term equal to a state field"
  for (t, p) in facts do
    if (t.find? atoms.contains).isSome then
      rules ← rules.add (.other (← mkFreshId)) #[] (← mkExpectedTypeHint p t)
  for n in #[``ite_true, ``ite_false, ``and_false, ``false_and, ``true_and, ``and_true,
      ``or_false, ``false_or, ``or_true, ``true_or, ``not_true_eq_false, ``not_false_eq_true] do
    rules ← rules.addConst n
  return rules

@[tactic coupledPath] private def evalCoupledPath : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let some h ← prestateCoupling?
    | throwError "no pre-state coupling"
  -- The path contradiction was already tried with target False. Avoid expanding
  -- a large post-state equality in the goal-directed fallback.
  let target ← g.getType
  if target.isAppOf ``Eq && stx[1].isNone && (← target.numObjs) > 512 then
    throwError "field equality exceeds the coupling simplifier’s term budget"
  let mut mods ← leafModules g
  for m in ← mentionedModules h.type do
    unless mods.contains m do mods := mods.push m
  let opts ← getOptions
  let paths := (← getLCtx).decls.toArray.filterMap fun d =>
    d.filter fun decl => opts.getBool (`chain.pathCondition ++ decl.fvarId.name)
  if paths.isEmpty then throwError "no branch conditions"
  let rules ← couplingRules h.toExpr mods (!stx[1].isNone)
  let ctx ← Simp.mkContext (config := { maxSteps := 2048, failIfUnchanged := false }) (simpTheorems := #[rules])
    (congrTheorems := ← getSimpCongrTheorems)
  let mut g := g
  for p in paths do
    g ← g.replaceLocalDeclDefEq p.fvarId (← normalizeProperty mods p.type)
  g ← g.replaceTargetDefEq (← normalizeProperty mods (← g.getType))
  let (res, _) ← simpGoal g ctx (fvarIdsToSimp := paths.map (·.fvarId))
  let some (changed, simplified) := res | replaceMainGoal []; return
  let keep := changed ++ paths.map (·.fvarId)
  let others ← simplified.withContext do
    (← getLCtx).getFVarIds.filterM fun id => do
      return !keep.contains id && (← isProp (← id.getType))
  let trimmed ← simplified.tryClearMany others
  if others.any (← trimmed.getDecl).lctx.contains then throwError "dependent path context"
  replaceMainGoal [trimmed]
  evalTactic (← `(tactic| first | assumption | contradiction | (solve | grind (splits := 6) only) | omega))

/-- Rewrite the normalized target with local laws about its functions and constants.
Avoid flattening unrelated state records and simplifying the entire local context. -/
elab "chain_rewrite_goal" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← reduceProjs (← instantiateMVars (← g.getType))
  let symbols ← symbolsOf target
  let constants ← constantsOf target
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let body := d.type.getForallBody
    unless body.isAppOf ``Eq || body.isAppOf ``Iff do continue
    let lhs := body.getArg! (body.getAppNumArgs - 2)
    unless (collectFVars {} lhs).fvarIds.any symbols.contains ||
        lhs.getUsedConstants.any constants.contains do continue
    facts := facts.push (← `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax d.toExpr):term))
  replaceMainGoal [← g.replaceTargetDefEq target]
  evalTactic (← `(tactic| solve | simp only [$facts,*, and_self, and_true, true_and,
    reduceCtorEq, reduceIte, ite_true, ite_false]))

/-- The closers of a step's kind (the pluggable stage): equality on the nose, a hypothesis, then,
for kinds whose leaves may need it, the solver with the hypotheses in context (the coupling
clauses, the path's guards and conditions). -/
def defaultClosers (unfolds : Array Ident := #[]) (kind : String := "") : TacticM (Array Closer × Preparation) := do
  -- Before the solver: the maps, the coupling clauses and Veil's canonical field accessors unfolded
  -- in the leaf and its hypotheses, so that it sees plain functions.
  let fixed : Array Ident := #[mkIdent ``getFrom, mkIdent ``setIn, mkIdent ``readFrom, mkIdent ``id_eq,
    mkIdent ``Veil.FieldRepresentation.get, mkIdent ``Veil.FieldRepresentation.setSingle,
    mkIdent ``decide_eq_true_eq,
    -- A set updated at one element, and a clause over it: the new element's case on its own.
    mkIdent `chain_set_update,
    -- An enum's map applied to a constant: its `if`s decided by the constructors.
    mkIdent `reduceCtorEq, mkIdent `reduceIte, mkIdent ``ite_true, mkIdent ``ite_false,
    -- A Bool-valued `if` compared with `true`/`false` as an `if` of propositions: the solver's
    -- proof reconstruction mixes up a `Bool` branch and its condition otherwise.
    mkIdent ``Bool.ite_eq_true_distrib, mkIdent ``Bool.ite_eq_false_distrib, mkIdent ``Bool.false_eq_true,
    -- Veil's own field-representation rules (`get`/`setSingle`, `CanonicalField.set`, …).
    mkIdent `nextSimp]
  let lemmas ← (unfolds ++ fixed).mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  -- The solver's limit in its own resource units: the same leaf decides the same way under any load
  -- (an obligation's leaves run alongside the others', so wall time says little).
  let rl := Syntax.mkNumLit (toString (chain.smtRlimit.get (← getOptions)))
  let norm ← `(tactic| simp only [$lemmas,*] at *)
  let rfl ← `(tactic| rfl)
  let hyp ← `(tactic| assumption)
  -- The solver's proof is reconstructed (`veil.smt.trust false`): a closed leaf adds no axiom, so
  -- `sorryAx` in a step's audit means exactly a residual.
  -- The field accessors again after `chain_flatten`: unfolding a ghost function or a clause exposes
  -- the fields it reads (`FieldRepresentation.get pool`), which the solver cannot see through.
  -- After the unfolding, a leaf may be a propositional triviality (`∀ M, False → False` for an
  -- initial state): closed by a few logic rules before the solver, which fails on an empty query.
  let prepareThen (finish : TSyntax `tactic) (keep : Array Ident := #[]) : TacticM (TSyntax `tactic) :=
    `(tactic| (chain_name_context <;> chain_stage "norm" <;> ($norm:tactic) <;>
    (try simp only [implies_true, imp_self, true_implies, forall_const, and_self, not_false_eq_true,
      false_implies, and_true, true_and] at *) <;>
    chain_stage "flatten" <;> chain_flatten <;> (try ($norm:tactic)) <;> chain_stage "laws" <;>
    (try chain_read_laws) <;> chain_stage "maps" <;> (try chain_enum_roundtrip) <;>
    (try chain_unfold_maps) <;> (try ($norm:tactic)) <;> (try chain_read_laws) <;> chain_stage "records" <;>
    (try chain_generalize_records) <;> chain_stage "prune" <;> (try chain_reduce_projs) <;>
    -- A conjunction hypothesis (a coupling set's clauses, a guard's parts) as its conjuncts: pruning
    -- then keeps the related ones only, and `grind` is not handed one large conjunction.
    (chain_split_hyps keep [$keep,*]) <;>
    -- An equality of functions (a field's new value) pointwise: the solver gets a ground equality.
    (repeat (apply funext; intro)) <;>
    chain_name_locals <;> ($finish:tactic)))
  let finishPrep (finish : TSyntax `tactic) : TacticM (TSyntax `tactic) :=
    `(tactic| (chain_stage "enums" <;> (try chain_enum_facts) <;> (try chain_generalize_lambdas) <;>
      chain_name_locals <;> chain_record_goal <;> chain_stage "solver" <;> $finish:tactic))
  let smtQuery ← finishPrep (← `(tactic| chain_smt $rl))
  let smt ← prepareThen (← `(tactic| chain_smt_retry ($smtQuery:tactic)))
  -- Native automation and attached proofs share the model normalization.
  let nativeQuery ← finishPrep (← `(tactic| first | grind | (simp_all; done) | omega))
  -- A field goal can hold because its path is impossible. Keep the path
  -- conditions and the premises related to their symbols during native search.
  let nativePrune ← if kind == "modify_action" then `(tactic| chain_prune 2 paths)
    else `(tactic| chain_prune 2)
  let native ← prepareThen (← `(tactic| ((try $nativePrune:tactic) <;> $nativeQuery:tactic)))
  let prepared ← finishPrep (← `(tactic| skip))
  -- The clause's own witnesses (`chain_reuse_own`, then `chain_reuse_walk` on the same preparation,
  -- the pre-state clause kept whole); run in a pass of its own.
  let own := mkIdent `reuse_own
  let reuse ← `(tactic| (chain_reuse_own <;> $(← prepareThen (← `(tactic| chain_reuse_walk)) #[own]):tactic))
  let prepare : Preparation := fun transitive keep => do
    let prune ← if transitive then `(tactic| chain_prune keep [$keep,*])
      else `(tactic| chain_prune 2 keep [$keep,*])
    let prune ← if keep.isEmpty then `(tactic| try $prune:tactic) else pure prune
    evalTactic (← prepareThen (← `(tactic| ($prune:tactic <;> $prepared:tactic))) keep)
  let unfoldThenRfl ← `(tactic| (($norm:tactic) <;> rfl))
  let frame ← `(tactic| chain_frame)
  -- A law carried through maps (a constructor's read law under enum maps): rewriting with the
  -- hypotheses (the laws, and inverse maps' round trips) closes it, with no solver, which some of
  -- these terms (functions over enum sorts in their arguments) would not translate for.
  let rewrite ← `(tactic| ((try simp only [$lemmas,*] at ⊢) <;> (try intros) <;> chain_rewrite_goal))
  -- An instantiated guard (`decide (…) = true` once the instance is unfolded) against the previous
  -- version's: the same proposition after the unfolding, a hypothesis of the path.
  let unfoldThenHyp ← `(tactic| (($norm:tactic) <;> assumption))
  -- A path whose hypotheses contradict each other (the concrete side's `if` already decided by a
  -- choice's condition: `ci < x` and `¬ x > ci`): every leaf on it holds.
  let absurd ← `(tactic| first | contradiction | (exfalso; omega))
  -- Step 0 (`rename_enums`): a leaf is its original with each enum value through its map. Rewriting
  -- with the maps' lemmas (`chain_step0`: a constant's image, a map against a constant or another map
  -- as the arguments' equality, a map of an `if`) makes it the original, closed by `rfl` or the path's
  -- hypothesis: no solver and no preparation, which on large models takes seconds per leaf.
  -- The record's projections reduced first (`dsimp`, cheap), Veil's field plumbing (`nextSimp`) then on
  -- what is left: on a model with many fields, simp over the whole state record spends the leaf's budget.
  -- Ghost definitions first (`chain_step0_unfold`: step 0's attachments tag both versions'), on the
  -- hypotheses too: a guard through one (`∀ z, gathered z`) is the definition's body on both sides only
  -- once unfolded; the path's hypothesis is then that body under its `∀`, which `solve_by_elim` applies.
  -- On a remaining guard, reduce the path's record projections too, and put negated conjunctions
  -- on both sides in implication form. Keep the quantifier intact so the whole guard matches.
  let enumSimp ← `(tactic| (try simp only [chain_step0, ite_true, ite_false, ite_self, implies_true,
    and_self, and_true, true_and, reduceCtorEq] at ⊢))
  let enumRename ← `(tactic| ((try dsimp only [chain_step0_unfold] at *) <;>
    (try dsimp only [$lemmas,*, setIn, getFrom, readFrom, id] at ⊢) <;>
    (try simp only [nextSimp] at ⊢) <;>
    first
    | ((try intros) <;> (repeat (apply funext; intro)) <;> $enumSimp:tactic <;>
        first | rfl | assumption | trivial | solve_by_elim (maxDepth := 2))
    | ((try dsimp only [getFrom, readFrom, id] at *) <;>
        (try simp only [nextSimp, not_and] at *) <;> $enumSimp:tactic <;> assumption)
    -- A branch on an enum parameter (`if k = .Ask then …` on both sides): the path that takes it on
    -- one side and not on the other (`k = .Ask` and `¬ step0_E k = .Ask`) holds no state, which the
    -- maps' lemmas show (`step0_E k = .Ask ↔ k = .Ask`).
    | ((try intros) <;> simp only [chain_step0, reduceCtorEq] at * <;> contradiction)))
  let closers := match kind with
    | "rename_enums" => #[("rfl", rfl), ("assumption", hyp), ("absurd", absurd), ("enum", enumRename),
        ("frame", frame), ("rewrite", rewrite), ("native", native), ("smt", smt)]
    | "add_ghost" => #[("rfl", rfl), ("assumption", hyp), ("absurd", absurd)]
    | "abstract_type" => #[("rfl", rfl), ("unfold_rfl", unfoldThenRfl), ("assumption", hyp),
        ("unfold_assumption", unfoldThenHyp), ("absurd", absurd)]
    -- Deletion uses the same ladder as action modification: a projected guard or update
    -- can follow from the path hypotheses even when the terms differ.
    -- `reuse` is not on the ladder: `runLeafJobs` runs it in a pass of its own.
    | _ => #[("reuse", reuse), ("rfl", rfl), ("assumption", hyp), ("absurd", absurd), ("frame", frame),
        ("rewrite", rewrite), ("native", native), ("smt", smt)]
  return (closers, prepare)

/-- An isolated proof check needs only the selected source paths. The source split still assigns
the same indices and local names as full replay. Record an unvisited path as skipped, just as the
leaf filter records an unvisited leaf. Ordinary diagnostic and full runs retain every leaf. -/
private def skipProofPath (jobs : IO.Ref (Array LeafJob)) (name : String) (index : Nat) (g : MVarId) :
    TacticM Bool := do
  let opts ← getOptions
  unless chain.proofOnly.get opts do return false
  let selected := chain.onlyLeaves.get opts
  if selected.isEmpty then return false
  let path := s!"{name}/{index}"
  -- A leaf is either <path>/field or <path>.<target branches>/field.
  if (selected.splitOn ",").any (fun leaf =>
      let leaf := leaf.replace " " ""
      leaf.startsWith (path ++ "/") || leaf.startsWith (path ++ ".")) then return false
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) g.admit
  jobs.modify (·.push (.skipped { name := path, closer := some "skipped", goal := "" }))
  return true

/-- Moving between conditionals with identical continuations only needs the decisions to agree. -/
private theorem alignedIf {c d t e : Prop} [Decidable c] [Decidable d]
    (agree : c ↔ d) (step : if c then t else e) : if d then t else e := by
  by_cases hc : c
  · simpa only [ite_eq_left hc, ite_eq_left (agree.mp hc)] using step
  · simpa only [ite_eq_right hc, ite_eq_right (fun hd => hc (agree.mpr hd))] using step

private theorem alignedIfBranches {c d t e u v : Prop} [Decidable c] [Decidable d]
    (agree : c ↔ d) (yes : c → t → u) (no : ¬c → e → v)
    (step : if c then t else e) : if d then u else v := by
  split <;> rename_i hd
  · have hc := agree.mpr hd
    exact yes hc (by simpa only [ite_eq_left hc] using step)
  · have hc : ¬c := fun h => hd (agree.mp h)
    exact no hc (by simpa only [ite_eq_right hc] using step)

private theorem widenedIf {c d t e : Prop} [Decidable c] [Decidable d]
    (forward : c → d) (cross : ¬c → d → e → t) (step : if c then t else e) :
    if d then t else e := by
  by_cases hc : c <;> by_cases hd : d <;> simp_all

private theorem narrowedIf {c d t e : Prop} [Decidable c] [Decidable d]
    (backward : d → c) (cross : c → ¬d → t → e) (step : if c then t else e) :
    if d then t else e := by
  by_cases hc : c <;> by_cases hd : d <;> simp_all

private structure ConditionGoal where
  label : String
  goal : MVarId
  hint : String := ""

/-- A decision proof can use the source prefix, theory and coupling, independently of the
post-state equation. Failure to prove equivalence can still leave one possible crossing. -/
private def decisionProof? (claim : Expr) (h : FVarId) (defs : Array Ident) : TacticM (Option Expr) := do
  let pf ← mkFreshExprSyntheticOpaqueMVar claim
  let g ← pf.mvarId!.tryClear h
  let ls ← defs.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $n:ident)
  let tac ← `(tactic| (simp (config := { failIfUnchanged := false }) only [$ls,*, getFrom, readFrom,
    Veil.FieldRepresentation.get, id_eq, decide_eq_true_eq] at * <;>
    first | assumption | (solve | grind (splits := 4) only)))
  let saved ← saveState
  try
    let [] ← Tactic.run g (withoutRecover (evalTactic tac)) | throwError "undecided condition"
    return some (← instantiateMVars pf)
  catch _ =>
    saved.restore
    return none

/-- Match a complete continuation before opening its binders or branches. The post-state fields
are fresh locals: an unmatched conjunct mentioning any of them is an update, never a guard.
Target pick metavariables are fixed by unifying the continuation, before proving its guard. -/
private partial def alignTransition (g : MVarId) (h : FVarId) (post : Array FVarId)
    (couplingDefs : Array Ident) (index := 0) : TacticM (Array ConditionGoal) := g.withContext do
  let src ← instantiateMVars (← h.getType)
  let dst ← instantiateMVars (← g.getType)
  if ← isDefEq src dst then
    g.assign (mkFVar h)
    return #[]
  let mentionsPost (e : Expr) := (e.find? fun t => t.isFVar && post.contains t.fvarId!).isSome
  if src.isAppOfArity ``Exists 2 then
    let #[sub] ← g.cases h | throwError "unexpected source pick"
    return ← alignTransition sub.mvarId sub.fields[1]!.fvarId! post couplingDefs index
  if src.isAppOfArity ``And 2 && !mentionsPost (src.getArg! 0) then
    if dst.isAppOfArity ``And 2 && (← isDefEq (src.getArg! 0) (dst.getArg! 0)) then
      let (condition, rest) ← splitAnd g (dst.getArg! 0) (dst.getArg! 1)
      condition.assign (mkProj ``And 0 (mkFVar h))
      let #[sub] ← rest.cases h | throwError "unexpected common guard"
      return ← alignTransition sub.mvarId sub.fields[1]!.fvarId! post couplingDefs index
    let #[sub] ← g.cases h | throwError "unexpected source guard"
    return ← alignTransition sub.mvarId sub.fields[1]!.fvarId! post couplingDefs index
  if dst.isAppOfArity ``Exists 2 then
    let pred := dst.getArg! 1
    let ty := dst.getArg! 0
    let w ← mkFreshExprMVar ty
    let body := pred.beta #[w]
    unless body.isAppOfArity ``And 2 && !mentionsPost (body.getArg! 0) do
      throwError "expected a constrained pick"
    let next ← mkFreshExprSyntheticOpaqueMVar body
    g.assign (← mkAppOptM ``Exists.intro #[ty, pred, w, next])
    let (condition, continuation) ← splitAnd next.mvarId! (body.getArg! 0) (body.getArg! 1)
    let tail ← alignTransition continuation h post couplingDefs (index + 1)
    let value ← instantiateMVars w
    if value.hasExprMVar || mentionsPost value then throwError "the continuation did not fix the pick"
    return #[{ label := s!"pick.{index}", goal := ← condition.tryClear h,
               hint := s!"The previous transition uses {← ppExpr value} in the matching continuation." }] ++ tail
  if dst.isAppOfArity ``And 2 && !mentionsPost (dst.getArg! 0) then
    let (condition, continuation) ← splitAnd g (dst.getArg! 0) (dst.getArg! 1)
    let tail ← alignTransition continuation h post couplingDefs (index + 1)
    let condition ← condition.tryClear h
    if ← condition.withContext do
      let want ← instantiateMVars (← condition.getType)
      if want.hasExprMVar then return false
      for decl in ← getLCtx do
        if !decl.isImplementationDetail && (← withNewMCtxDepth <| isDefEq decl.type want) then
          condition.assign decl.toExpr
          return true
      return false
    then return tail
    return #[{ label := s!"guard.{index}", goal := condition }] ++ tail
  if src.isAppOfArity ``ite 5 && dst.isAppOfArity ``ite 5 then
    let c := src.getArg! 1
    let d := dst.getArg! 1
    let (t, e) := (src.getArg! 3, src.getArg! 4)
    let (u, v) := (dst.getArg! 3, dst.getArg! 4)
    let sameArms := (← isDefEq t u) && (← isDefEq e v)
    let agree ← if ← isDefEq c d then some <$> mkAppOptM ``Iff.rfl #[c]
      else decisionProof? (mkApp2 (mkConst ``Iff) c d) h couplingDefs
    if let some agree := agree then
      if sameArms then
        g.assign (← mkAppM ``alignedIf #[agree, mkFVar h])
        return #[]
      let branch (cond src dst : Expr) (label : String) := do
        let pf ← mkFreshExprSyntheticOpaqueMVar (← mkArrow cond (← mkArrow src dst))
        let (_, goal) ← (← pf.mvarId!.tryClear h).intro1P
        let (step, goal) ← goal.intro1P
        let goals ← alignTransition goal step post couplingDefs index
        return (pf, goals.map fun leaf => { leaf with label := label ++ "/" ++ leaf.label })
      let (yes, yesGoals) ← branch c t u "then"
      let (no, noGoals) ← branch (mkNot c) e v "else"
      g.assign (← mkAppM ``alignedIfBranches #[agree, yes, no, mkFVar h])
      return yesGoals ++ noGoals
    if sameArms then
      for forward in #[true, false] do
        let (old, new, fromArm, toArm, rule, label) := if forward then
          (c, d, e, t, ``widenedIf, "else_then")
        else (d, c, t, e, ``narrowedIf, "then_else")
        if let some implication ← decisionProof? (← mkArrow old new) h couplingDefs then
          let (hc, hd) := if forward then (mkNot c, d) else (c, mkNot d)
          let transfer ← mkArrow fromArm toArm
          let cross ← mkFreshExprSyntheticOpaqueMVar (← mkArrow hc (← mkArrow hd transfer))
          let (_, goal) ← (← cross.mvarId!.tryClear h).intros
          g.assign (← mkAppM rule #[implication, cross, mkFVar h])
          return #[{ label, goal }]
  throwError "the continuations differ"

syntax (name := chainAlign) "chain_align " str ident ident &" unfold " "[" ident,* "]"
  &" kind " ident "(" tacticSeq ")" : tactic

@[tactic chainAlign] private def evalChainAlign : Tactic := fun stx => do
  let name := stx[1].isStrLit?.get!
  let defs : Array Ident := stx[6].getSepArgs.map (⟨·⟩)
  let kind := stx[9].getId.toString
  let start ← IO.monoMsNow
  let bounded (c : Core.Context) := { c with
    maxHeartbeats := 60000 * 1000
    options := maxHeartbeats.set c.options 60000 }
  -- Convert a local matching timeout into an ordinary mismatch so the caller can run
  -- chain_sim with its own budget. An enclosing cancellation must still propagate.
  let matchConditions := withCurrHeartbeats <| withTheReader Core.Context bounded do
    let g ← splitAssumptions (← getMainGoal)
    setGoals [g]
    let post ← getFVarId stx[3]
    let #[sub] ← g.cases post | throwError "expected a state record"
    let [g] ← Tactic.run sub.mvarId (withoutRecover <| evalTactic stx[11])
      | throwError "unexpected normalized transition"
    setGoals [g]
    let h ← getFVarId stx[2]
    alignTransition g h (sub.fields.map (·.fvarId!)) defs
  let conditions ← tryCatchRuntimeEx matchConditions fun ex => do
    if ex.isInterrupt then throw ex
    trace[chain_sim] "alignment of {name} fell back: {ex.toMessageData}"
    throwError "transition alignment failed"
  let (closers, prepare) ← defaultClosers defs kind
  let jobs ← IO.mkRef #[]
  for cond in conditions do
    queueLeaf jobs closers s!"{name}/aligned/{cond.label}" #[] cond.goal (kind := kind)
      (explain := fun _ => pure cond.hint)
  if conditions.isEmpty then
    jobs.modify (·.push (.skipped { name := s!"{name}/aligned", closer := some "alignment", goal := "" }))
  let leaves ← withPreparation prepare (runLeafJobs jobs name)
  let leaves := leaves.mapIdx fun i leaf =>
    if let some cond := conditions[i]? then
      if !cond.hint.isEmpty && leaf.closer.isSome then { leaf with expectation := cond.hint } else leaf
    else leaf
  setGoals []
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson name),
    ("paths", toJson 1), ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

syntax (name := chainSim) "chain_sim " str &" ext " ident (&" stutter")? (&" unfold " "[" ident,* "]")?
  (&" kind " ident)? (&" picks " "[" ident,* "]" &" enter " "(" tacticSeq ")")? : tactic

@[tactic chainSim] def evalChainSim : Tactic := fun stx => do
  let actName := stx[1].isStrLit?.getD "?"
  let extName ← realizeGlobalConstNoOverloadWithInfo stx[3]
  let stutter := !stx[4].isNone
  let unfolds : Array Ident := if stx[5].isNone then #[] else stx[5][2].getSepArgs.map (⟨·⟩)
  let kind := if stx[6].isNone then "" else stx[6][1].getId.toString
  -- The action map's names for the concrete step's picks, and the tactic choosing the abstract step
  -- with them (`#chain_step`'s `with`).
  let picks : Array Name := if stx[7].isNone then #[] else stx[7][2].getSepArgs.map (·.getId)
  let enter : Option Syntax := if stx[7].isNone then none else some stx[7][6]
  let start ← IO.monoMsNow
  let (closers, prepare) ← defaultClosers unfolds kind
  let g ← getMainGoal
  -- intro: theory, states, parameters are already binders of the statement; the hypotheses are
  -- the assumptions, the coupling (if any) and the concrete step, the last one.
  let (hs, g) ← g.intros
  let some h := hs.back? | throwError "chain_sim: no concrete step hypothesis"
  let g ← splitAssumptions g
  let before ← g.withContext do return (← getLCtx).getFVarIds
  let paths ← splitStep g h #[]
  trace[chain_sim] "paths: {paths.size}"
  let jobs ← IO.mkRef #[]
  for (p, i) in paths.zipIdx do
    if ← skipProofPath jobs actName i p.goal then continue
    let (pg, path) := (p.goal, p.conditions)
    trace[chain_sim] "path {i}: {path}\n{← ppGoal pg}"
    let mut pg := pg
    if let some tac := enter then
      -- The step's picked values: the values the split took apart (`∃`), in order, each a value,
      -- not a proof or a `let`.
      let picked ← pg.withContext do
        let mut out := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail || d.isLet || before.contains d.fvarId || (← isProp d.type) then continue
          out := out.push d.fvarId
        return out
      unless picked.size == picks.size do
        throwError "chain_sim: {actName} picks {picked.size} values on its path {i}, the action map names {picks.size}"
      let names ← pg.withContext do picked.mapM fun fv => return (← fv.getDecl).userName
      for (fv, n) in picked.zip picks do
        pg ← pg.rename fv n
      let gs ← Tactic.run pg (evalTactic tac)
      let [pg'] := gs | throwError "chain_sim: choosing {actName}'s abstract step left {gs.length} goals"
      pg := pg'
      -- Their names back (Veil's `x`): the abstract step's own picks are witnessed by name, as without.
      for (fv, n) in picked.zip names do
        pg ← pg.rename fv n
    let sourceGuards := if kind == "rename_enums" then p.guards else #[]
    -- The step command lists its state and theory maps first.
    withCurrHeartbeats <| splitGoal kind jobs closers extName stutter actName i path pg sourceGuards
      (unfolds.take 2) p.picks p.legacyNames
  let leaves ← withPreparation prepare (runLeafJobs jobs actName)
  setGoals []
  -- This obligation's leaves, as one JSON line (theorem bodies elaborate asynchronously, so each
  -- obligation reports its own).
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson actName),
    ("paths", toJson paths.size), ("conditions", toJson (paths.map (·.conditions))),
    ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

/-- The leaves of an assumptions goal: one per conjunct (an assumption clause of `A`). -/
private partial def assuLeaves (stepName : String) (jobs : IO.Ref (Array LeafJob)) (closers : Array Closer) (g : MVarId)
    (label : String := "?") (kind : String := "assumptions")
    (legacyNames : Array (FVarId × Name) := #[]) : TacticM Unit :=
  g.withContext do
    let raw ← instantiateMVars (← g.getType)
    let ty ← whnfR raw
    -- A clause's name, from its definition; a part of a clause that is itself a conjunction is named
    -- after it (`clause.0`, `clause.1`, …).
    let named := match raw.getAppFn.constName? with
      | some c => if c == ``And then label else c.componentsRev.head!.toString
      | none => label
    if ty.isAppOfArity ``And 2 then
      let [gl, gr] ← g.apply (mkConst ``And.intro [] |>.app (ty.getArg! 0) |>.app (ty.getArg! 1))
        | throwError "chain_assu: unexpected ∧ split"
      if raw.getAppFn.isConstOf ``And then
        assuLeaves stepName jobs closers gl label kind legacyNames
        assuLeaves stepName jobs closers gr label kind legacyNames
      else
        assuLeaves stepName jobs closers gl s!"{named}.0" kind legacyNames
        assuLeaves stepName jobs closers gr s!"{named}.1" kind legacyNames
      return
    if ty.isConstOf ``True then
      g.assign (mkConst ``True.intro); return
    queueLeaf (kind := kind) (legacyNames := legacyNames) jobs closers s!"{stepName}/{named}" #[] g

/-- `chain_assu name`: the assumptions obligation, `C.assumptions th → A.assumptions (tm th)`.
`C`'s assumptions (a conjunction of its assumption clauses) become hypotheses; each clause of `A`'s
is a leaf, named `<step>/assumptions/<clause>`, closed like any other leaf. -/
syntax (name := chainAssu) "chain_assu " str (&" unfold " "[" ident,* "]")? (&" rename_enums")? (&" instantiation")? : tactic

@[tactic chainAssu] def evalChainAssu : Tactic := fun stx => do
  let stepName := stx[1].isStrLit?.getD "?"
  let unfolds : Array Ident := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let start ← IO.monoMsNow
  let (defaults, prepare) ← defaultClosers unfolds
  let mut closers := defaults
  if !stx[3].isNone then
    -- Match the sequence laws after transporting the operations and their quantified variables.
    let lemmas ← unfolds.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    let transport ← `(tactic| (simp only [$lemmas,*, getFrom, readFrom, id, nextSimp,
        chain_step0_unfold, chain_step0] at * <;>
      first | assumption | trivial))
    closers := closers.insertIdx! 2 ("enum", transport)
  if !stx[4].isNone then
    closers := closers.insertIdx! 2 ("instantiation", ← `(tactic| (chain_prepare; assumption)))
  let jobs ← IO.mkRef #[]
  let (hs, g) ← (← getMainGoal).intros
  let some h := hs.back? | throwError "chain_assu: no hypothesis"
  let paths ← if stx[3].isNone then splitStep g h #[] (lawsOnly := !stx[4].isNone) else do
    -- Preserve whole assumption clauses, including existential witnesses, for matching after transport.
    let gs ← Tactic.run g (evalTactic (← `(tactic| try chain_split_hyps)))
    pure (gs.toArray.map fun pg => { goal := pg })
  for p in paths do
    withCurrHeartbeats <| assuLeaves stepName jobs closers p.goal (legacyNames := p.legacyNames)
  let leaves ← withPreparation prepare (runLeafJobs jobs stepName)
  setGoals []
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson stepName),
    ("paths", toJson paths.size), ("conditions", toJson (paths.map (·.conditions))),
    ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

/-- For each concrete path, select the matching ghost action (or initializer), then move the
post-state existential through the ghost picks, guards and branches. The terminal post-state
equation substitutes the ghost action's own update into the erasure constraint. -/
syntax (name := chainGhost) "chain_ghost " str &" ext " ident (&" unfold " "[" ident,* "]")?
  &" enter " "(" tacticSeq ")" &" prep " "(" tacticSeq ")" : tactic

@[tactic chainGhost] def evalChainGhost : Tactic := fun stx => do
  let actName := stx[1].isStrLit?.getD "?"
  let extName ← realizeGlobalConstNoOverloadWithInfo stx[3]
  let unfolds : Array Ident := if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let enter : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[7]⟩
  let prep : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[11]⟩
  let start ← IO.monoMsNow
  let (closers, prepare) ← defaultClosers unfolds "add_ghost"
  let jobs ← IO.mkRef #[]
  let (hs, g) ← (← getMainGoal).intros
  let some h := hs.back? | throwError "chain_ghost: no step hypothesis"
  let g ← splitAssumptions g
  let paths ← splitStep g h #[]
  for (p, i) in paths.zipIdx do
    if ← skipProofPath jobs actName i p.goal then continue
    setGoals [p.goal]
    evalTactic (← `(tactic| ($enter)))
    evalTactic (← `(tactic| ($prep)))
    trace[chain_sim] "ghost transition before splitting: {← ppGoal (← getMainGoal)}"
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false, decide := false }) only
      [ghostPost_exists, ghostPost_and, ghostPost_eq, ghostPost_eq_rev, ghostPost_ite, ghostPost_dite]))
    for gt in ← getUnsolvedGoals do
      withCurrHeartbeats <| splitGoal "add_ghost" jobs closers extName false actName i p.conditions gt
        (sourcePicks := p.picks) (legacyNames := p.legacyNames) (sourceArbitraryPicks := p.arbitraryPicks)
  let leaves ← withPreparation prepare (runLeafJobs jobs actName)
  setGoals []
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson actName),
    ("paths", toJson paths.size), ("conditions", toJson (paths.map (·.conditions))),
    ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

/-- `chain_inv name unfold [...]`: one inductiveness obligation of a set of clauses,
`assumptions → J s → step → J s'` (or `assumptions → init → J s'`). The step is split into paths;
on each path, each clause of `J` at the post-state is a leaf, named `<name>/<path>/<clause>`, for
the solver with `J` at the pre-state and the path's guards in context. -/
syntax (name := chainInv) "chain_inv " str (&" unfold " "[" ident,* "]")? : tactic

@[tactic chainInv] def evalChainInv : Tactic := fun stx => do
  let start ← IO.monoMsNow
  let name := stx[1].isStrLit?.getD "?"
  let unfolds : Array Ident := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let (closers, prepare) ← defaultClosers unfolds "coupling"
  let jobs ← IO.mkRef #[]
  let (hs, g) ← (← getMainGoal).intros
  let some h := hs.back? | throwError "chain_inv: no step hypothesis"
  let g ← splitAssumptions g
  let paths ← splitStep g h #[]
  for (p, i) in paths.zipIdx do
    if ← skipProofPath jobs name i p.goal then continue
    let pg := p.goal
    -- `J` at the post-state: one leaf per clause (unfold `J` to its conjunction first).
    setGoals [pg]
    evalTactic (← `(tactic| dsimp only [$(unfolds[0]!):ident]))
    let pg' ← getMainGoal
    -- The path's key: the leaves' content keys, by which later batches carry their results.
    withOptions (chain.pathKey.set · (pathKey p.conditions)) <| withCurrHeartbeats <|
      assuLeaves s!"{name}/{i}" jobs closers pg' (kind := "coupling") (legacyNames := p.legacyNames)
  let leaves ← withPreparation prepare (runLeafJobs jobs name)
  setGoals []
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson name),
    ("paths", toJson paths.size), ("conditions", toJson (paths.map (·.conditions))),
    ("pathKeys", toJson (paths.map (pathKey ·.conditions))),
    ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

/-- Unpack the pullbacks' conjunctions and ghost witnesses. Substitute for locals with an
equation (such as `erase sA = s`). Keep named existential clauses intact for property transport. -/
partial def destructHyps (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let raw := (← instantiateMVars d.type).headBeta
    let ty ← whnfR raw
    let env ← getEnv
    let named := raw.getAppFn.constName?.any fun c => env.contains (c.getPrefix ++ `relationalTransitionSystem)
    if ty.isAppOfArity ``And 2 || (ty.isAppOfArity ``Exists 2 && !named) then
      let gs ← g.cases d.fvarId
      let some sg := gs[0]? | return g
      return ← destructHyps sg.mvarId
    if ty.isAppOfArity ``Eq 3 && ((ty.getArg! 2).isFVar || (ty.getArg! 1).isFVar) then
      if let some g' ← observing? (subst g d.fvarId) then
        return ← destructHyps g'
  return g

/-- Use the ghost erasures' record equalities to rewrite the fields the clause reads.
Work back through the erasures so a field exposed by one equality can use the previous one. -/
private def propertyFieldLaws (mods : Array Name) (locals : Array LocalDecl)
    (target source : Expr) : MetaM SimpTheorems := do
  let mut used : ExprSet := {}
  for e in subterms target ++ subterms source do
    used := used.insert e
  let mut thms : SimpTheorems := {}
  for d in locals.reverse do
    let some (ty, lhs, rhs) := d.type.eq? | continue
    let lhs ← propertyHead mods lhs true
    let rhs ← propertyHead mods rhs true
    if let some c := lhs.getAppFn.constName? then
      if let some (.ctorInfo ctor) := (← getEnv).find? c then
        if rhs.getAppFn.isConstOf c && isNonRecStructure (← getEnv) ctor.induct then
          for i in [:ctor.numFields] do
            let some l ← projectCore? lhs i | continue
            let l ← normalizeProperty mods l
            unless used.contains l do continue
            let some r ← projectCore? rhs i | continue
            let r ← normalizeProperty mods r
            if l == r then continue
            let project := .lam `record ty (mkProj ctor.induct i (.bvar 0)) .default
            let proof ← mkExpectedTypeHint (← mkCongrArg project d.toExpr) (← mkEq l r)
            thms ← thms.add (.other (← mkFreshId)) #[] proof
            for e in subterms r do used := used.insert e
          continue
    -- A short chain's record equality may already have been split by `injections`.
    let lhs ← normalizeProperty mods lhs
    unless used.contains lhs do continue
    let rhs ← normalizeProperty mods rhs
    if lhs == rhs then continue
    let proof ← mkExpectedTypeHint d.toExpr (← mkEq lhs rhs)
    thms ← thms.add (.other (← mkFreshId)) #[] proof
    for e in subterms rhs do used := used.insert e
  return thms

/-- Close a property with the corresponding certificate clause. Simplification works under
quantifiers, so an existential keeps the certificate's witness, transported by any step-0
quantifier lemmas. Only the two clause bodies and the relevant field equations are simplified. -/
elab "chain_property_transport" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let some c := target.getAppFn.constName? | throwError "unnamed property"
  let locals := (← getLCtx).decls.toArray.filterMap fun d => d.filter (!·.isImplementationDetail)
  let some h := locals.find? (fun d => d.type.getAppFn.constName?.any (·.componentsRev.head! == c.componentsRev.head!))
    | throwError "no certificate clause matching {c}"
  let mods := #[c.getPrefix, h.type.getAppFn.constName!.getPrefix]
  let goal' ← normalizeProperty mods target
  unless (goal'.find? (·.isAppOfArity ``Exists 2)).isSome do
    throwError "property has no existential"
  let hyp' ← normalizeProperty mods h.type
  if ← isDefEq goal' hyp' then
    g.assign h.toExpr
    return
  let thms ← propertyFieldLaws mods locals goal' hyp'
  let g ← g.replaceTargetDefEq goal'
  let g ← g.replaceLocalDeclDefEq h.fvarId hyp'
  let some ext ← getSimpExtension? `chain_step0 | throwError "missing chain_step0 simp set"
  let ctx ← Simp.mkContext (simpTheorems := #[thms, ← ext.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← simpGoal g ctx (fvarIdsToSimp := #[h.fvarId])
  if let some (hs, g) := res then
    let h := hs[0]?.getD h.fvarId
    g.withContext do
      unless ← isDefEq (← g.getType) (← h.getType) do
        throwError "the certificate clause differs after transport"
      g.assign (mkFVar h)
  replaceMainGoal []

/-- A named module clause is a single conjunct, even when its definition is a conjunction. -/
private def propertyClauseName? (e : Expr) : MetaM (Option Name) := do
  let some c := e.getAppFn.constName? | return none
  return if c != c.getPrefix ++ `Invariants && (← getEnv).contains (c.getPrefix ++ `relationalTransitionSystem)
    then some c else none

private partial def propertyProjections (proof : Expr) (out : NameMap Expr) : MetaM (NameMap Expr) := do
  let ty := (← instantiateMVars (← inferType proof)).headBeta
  if let some c ← propertyClauseName? ty then return out.insert c proof
  -- Open the invariant wrapper one layer at a time to preserve a sole clause's name.
  let ty ← if ty.getAppFn.constName?.any (fun c => c == c.getPrefix ++ `Invariants) then
    pure <| ((← delta? ty).getD ty).headBeta
  else do
    let ty ← whnfR ty
    if (← propertyClauseName? ty).isSome then pure ty else whnfD ty
  if ty.isAppOfArity ``And 2 then
    propertyProjections (mkProj ``And 1 proof) (← propertyProjections (mkProj ``And 0 proof) out)
  else if let some c ← propertyClauseName? ty then
    return out.insert c proof
  else return out

private partial def projectProperty (parts : NameMap Expr) (target : Expr) : MetaM Expr := do
  if let some c ← propertyClauseName? target.headBeta then
    if let some proof := parts.find? c then
      if ← isDefEq (← inferType proof) target then return proof
    throwError "the certificate does not give {target}"
  let ty ← whnfR target
  if ty.isConstOf ``True then return mkConst ``True.intro
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    return mkApp4 (mkConst ``And.intro) a b (← projectProperty parts a) (← projectProperty parts b)
  if ty != target then return ← projectProperty parts ty
  throwError "cannot project property {target}"

/-- Build a checked projection directly from an invariant's hypothesis. -/
def projectPropertyFrom (hyp target : Expr) : MetaM Expr := do
  let parts ← propertyProjections hyp {}
  projectProperty parts target

/-- Project the frozen property clauses from the head's certificate or the first step's result.
The proof is assembled from conjunction introductions and projections by clause name. -/
elab "chain_project_property" : tactic => do
  let (xs, g) ← (← getMainGoal).introNP 4
  g.withContext do
    g.assign (← projectPropertyFrom (mkFVar xs[3]!) (← g.getType))
  replaceMainGoal []

/-- `chain_property name`: the property obligation of a chain's final theorem, `∀ th s, assumptions →
(the certificate carried back) → P th s`. The carried invariant is split into its parts, `P` into
its clauses, and each clause is a leaf, named `<name>/<clause>`, closed like any other. -/
syntax (name := chainProperty) "chain_property " str (&" unfold " "[" ident,* "]")? : tactic

@[tactic chainProperty] def evalChainProperty : Tactic := fun stx => do
  let start ← IO.monoMsNow
  let name := stx[1].isStrLit?.getD "?"
  -- The certificate's and the coupling sets' predicates (`#chain_invariant`'s `J`), which the
  -- carried invariant is stated with: folded, a clause of theirs over a record literal says nothing.
  let unfolds : Array Ident := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  -- A clause of `V0` from its image through a step 0 (the enum maps): the records made variables and their
  -- field equations substituted, the clauses unfolded, the maps read through their lemmas (`chain_step0`:
  -- `step0_E a = C` is `a = C'`); then the carried clause is the goal's. Tried after `rfl` and `assumption`.
  let step0 ← `(tactic| ((try chain_generalize_records) <;> (try chain_flatten) <;> (try subst_vars) <;>
    (try simp only [chain_step0, Veil.FieldRepresentation.get, getFrom, readFrom, id] at *) <;>
    first | assumption | grind))
  let transport ← `(tactic| chain_property_transport)
  let (defaults, prepare) ← defaultClosers unfolds "generic"
  let closers := (defaults.insertIdx! 0 ("transport", transport)).insertIdx! 3 ("step0", step0)
  let jobs ← IO.mkRef #[]
  let (_, g) ← (← getMainGoal).intros
  let g ← splitAssumptions g
  let g ← destructHyps g
  -- The maps unfolded, and an equation of two states (`erase sA = α s`) split into its fields.
  -- A step 0's enum maps stay folded here, for the `step0` closer below.
  setGoals [g]
  evalTactic (← `(tactic| ((try chain_unfold_maps_but_step0) <;> (try injections))))
  -- `injections` may close the goal already (two constructors that cannot be equal): no leaf left.
  if let g :: _ ← getGoals then
    let g ← destructHyps g
    withCurrHeartbeats <| assuLeaves name jobs closers g
  let leaves ← withPreparation prepare (runLeafJobs jobs name)
  setGoals []
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson name),
    ("paths", toJson 1), ("ms", toJson ((← IO.monoMsNow) - start)), ("leaves", toJson leaves)]).compress

/-- `chain_report_closed leaf closer`: report an obligation of one leaf, closed by `closer` (a whole
proof run as one, e.g. a doesNotThrow VC), as one `chain_obligation` line. -/
syntax (name := chainReportClosed) "chain_report_closed " str str (" by " tacticSeq)? : tactic

@[tactic chainReportClosed] def evalChainReportClosed : Tactic := fun stx => do
  let (leaf, closer) := (stx[1], stx[2])
  let obligation := (leaf.isStrLit?.get!.splitOn "/").dropLast |> "/".intercalate
  let start ← IO.monoMsNow
  unless stx[3].isNone do evalTactic stx[3][1]
  let ms := (← IO.monoMsNow) - start
  reportSize obligation 1 0 (← obligationMsLeft)
  reportPool obligation 0
  let l : Leaf := { name := leaf.isStrLit?.get!, closer := closer.isStrLit?, goal := "", ms }
  emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson obligation),
    ("paths", toJson 1), ("leaves", toJson #[l]), ("ms", toJson ms)]).compress

/-- `chain_guard name (tacs)`: run a generated obligation's proof so that it never fails. An error
or a runtime limit (heartbeats, recursion depth) anywhere in it (the unfolding of the step, the
split, a closer) makes the whole obligation one residual, `<name>/obligation`, reported with the
error and admitted (`sorryAx`). So the theorem is always added and the covering that cites it is
checked by the kernel: a failure is never a missing constant, whose citing theorem Lean would keep
as an axiom of its own name. -/
syntax (name := chainGuard) "chain_guard " str num " (" tacticSeq ")" : tactic

@[tactic chainGuard] def evalChainGuard : Tactic := fun stx => do
  let name := stx[1].isStrLit?.getD "?"
  let hb := stx[2].isNatLit?.getD 0
  let body : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[4]⟩
  let g ← getMainGoal
  let saved ← saveState
  let start ← IO.monoMsNow
  -- No budget for the obligation as a whole (heartbeats are one global count, so it would also be
  -- spent by the leaves): each leaf attempt gets the user's budget (`attemptLeaf`).
  let budget (c : Core.Context) : Core.Context :=
    -- (The option too: some elaborators read the budget from it again.)
    { c with maxHeartbeats := 0, options := maxHeartbeats.set (chain.leafHeartbeats.set c.options hb) 0 }
  let inject := chain.injectFailure.get (← getOptions)
  -- A wall-clock limit (heartbeats bound each leaf, not the split): a cancel token set by a timer,
  -- which also passes on the outer one (the user's cancel).
  let opts ← getOptions
  let secs := InVeil.replayTime opts (chain.obligationSeconds.get opts)
  let id ← watchdogIds.modifyGet fun id => (id + 1, id + 1)
  let splitting ← IO.mkRef true
  splitWatchdogs.modify (·.insert id splitting)
  let outer := (← readThe Core.Context).cancelTk?
  let tk ← IO.CancelToken.new
  let timedOut ← IO.mkRef false
  let mut deadline := if secs == 0 then 0 else start + secs * 1000
  if let some epoch := (← IO.getEnv "INVEIL_CHAIN_DEADLINE_MS").bind String.toNat? then
    let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
    deadline := earlierDeadline deadline ((← IO.monoMsNow) + (epoch - now))
  let done ← IO.mkRef false
  if deadline != 0 || outer.isSome then
    let _ ← IO.asTask (prio := .dedicated) do
      repeat
        if ← done.get then break
        if let some o := outer then
          if ← o.isSet then tk.set; break
        if deadline != 0 && (← splitting.get) && (← IO.monoMsNow) ≥ deadline then timedOut.set true; tk.set; break
        IO.sleep 200
  let budget' (c : Core.Context) : Core.Context :=
    { budget c with cancelTk? := some tk, options := chain.watchdogId.set (chain.obligationDeadline.set (budget c).options deadline) id }
  -- Caught below CoreM: its `try`/`catch` (and `tryCatchRuntimeEx`) rethrow an interrupt, which is
  -- how the time limit stops the proof. Only our own token's is kept; the user's goes on.
  let res ← tryCatchAll (withTheReader Core.Context budget' <| withoutRecover do
      if inject == name then throwError "chain.injectFailure: {name}"
      if inject == name ++ ":hang" then
        while true do
          IO.sleep 50
          Core.checkInterrupted
      evalTactic body
      return (none : Option Exception)) fun e => do
    if e.isInterrupt && !(← timedOut.get) then
      done.set true
      splitWatchdogs.modify (·.erase id)
      throw e
    return some e
  done.set true
  splitWatchdogs.modify (·.erase id)
  let some e := res | return
  do
    let msg ← if ← timedOut.get then pure "obligation time limit reached while splitting or checking the obligation"
      else (← addMessageContext e.toMessageData).toString
    saved.restore
    let goal ← if ← timedOut.get then pure "" else pure (toString (← ppGoal g))
    g.admit
    setGoals []
    let ms := (← IO.monoMsNow) - start
    let expectation := "the obligation is split into leaves and each is closed; it failed before"
    let leaf : Leaf := { name := s!"{name}/obligation", closer := none, goal, expectation, ms, solver := (msg.take 2000).toString }
    emitObligation (Json.mkObj [("kind", "chain_obligation"), ("action", toJson name), ("paths", toJson 0),
      ("failed", toJson true), ("ms", toJson ms), ("leaves", toJson #[leaf])]).compress

end VeilChain.Sim
