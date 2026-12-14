import VeilRefinement.Registry

/-! Restore the lexical context of a check after importing its compiled
declarations. Only the trusted bundler emits these commands; agent source
policy does not allow them. -/

namespace Veil.ModelChecker.Refinement.Cache
open Lean Elab Command

structure Context where
  scope : Scope
  veilModule : Option Veil.Module
  instances : Meta.Instances

def restoreScope (saved : Scope) (runtime : Scope) : Scope := Id.run do
  let mut opts := saved.opts
  for (name, value) in runtime.opts do
    if (`refinement).isPrefixOf name || name == `veil.smt.timeout || name == `veil.violationIsError then
      opts := opts.insert name value
  return { saved with opts }

initialize contexts : SimplePersistentEnvExtension (String × Context) (Std.HashMap String Context) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (key, context) => state.insert key context
    addImportedFn := fun entries => entries.foldl (fun state items =>
      items.foldl (fun state (key, context) => state.insert key context) state) {} }

elab "#save_refinement_context " key:str : command => do
  let scope ← getScope
  let context : Context := {
    scope
    veilModule := (Veil.localEnv.getState (← getEnv)).currentModule
    instances := Meta.instanceExtension.getState (← getEnv) }
  modifyEnv (contexts.addEntry · (key.getString, context))

syntax "#with_refinement_context " str " in " command : command

/-- Activate the scoped declarations (syntax, attributes, instances) of the
saved scope's namespace and its prefixes, and of every namespace it opened, as
`namespace` and `open` did where the context was saved: restoring the scope
alone restores the names, not the parsers (Veil's commands are `scoped`). -/
def activateSavedScoped (scope : Scope) : CommandElabM Unit := do
  let mut ns := scope.currNamespace
  while !ns.isAnonymous do
    activateScoped ns
    ns := ns.getPrefix
  for d in scope.openDecls do
    if let .simple opened _ := d then activateScoped opened

elab "#restore_refinement_context " key:str : command => do
  let some context := (contexts.getState (← getEnv))[key.getString]?
    | throwError "no compiled refinement context {key.getString}"
  modifyScope (fun scope => { restoreScope context.scope scope with header := scope.header })
  activateSavedScoped context.scope
  modifyEnv fun env => Meta.instanceExtension.modifyState env fun _ => context.instances
  Veil.localEnv.modify (fun state => { state with currentModule := context.veilModule })

/-- After `#restore_refinement_context` of a module whose `#gen_spec` ran in
an imported (compiled) module: register its verification conditions again.
They live in the verifier of the elaboration that ran `#gen_spec`, which an
import does not carry; the declarations they are stated with are imported.
Nothing is started: verifier commands (`#check_invariants`) start them, and
`@[veil]` theorems can discharge them first. -/
elab "#restore_refinement_vcs" : command => do
  let mod ← Veil.getCurrentModule (errMsg := "#restore_refinement_vcs needs a restored Veil module")
  mod.throwIfSpecNotFinalized
  Veil.Verifier.runManager
  mod.generateVCs

elab "#restore_refinement_instances " key:str : command => do
  let some context := (contexts.getState (← getEnv))[key.getString]?
    | throwError "no compiled refinement context {key.getString}"
  modifyEnv fun env => Meta.instanceExtension.modifyState env fun _ => context.instances

elab_rules : command
  | `(#with_refinement_context $key:str in $command:command) => do
    let some context := (contexts.getState (← getEnv))[key.getString]?
      | throwError "no compiled refinement context {key.getString}"
    let previous := (Veil.localEnv.getState (← getEnv)).currentModule
    let previousInstances := Meta.instanceExtension.getState (← getEnv)
    try
      Veil.localEnv.modify (fun state => { state with currentModule := context.veilModule })
      modifyEnv fun env => Meta.instanceExtension.modifyState env fun _ => context.instances
      withScope (restoreScope context.scope) (elabCommand command)
    finally
      modifyEnv fun env => Meta.instanceExtension.modifyState env fun _ => previousInstances
      Veil.localEnv.modify (fun state => { state with currentModule := previous })

end Veil.ModelChecker.Refinement.Cache
