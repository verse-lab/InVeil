import Veil

/-! Persist finalized Veil module metadata so that a module can be reopened
after its `end`, in the same file or in an importing one. Veil's own
current-module registry is scoped and does not survive either. -/

namespace Veil.ModelChecker.Refinement
open Lean Elab Command

initialize exportedModels : SimplePersistentEnvExtension Module (Std.HashMap Name Module) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state mod => state.insert mod.name mod
    addImportedFn := fun entries => entries.foldl (fun state mods =>
      mods.foldl (fun state mod => state.insert mod.name mod) state) {} }

/-- The exported metadata of module `name`, if any. -/
def findExportedModule? (env : Environment) (name : Name) : Option Module :=
  (exportedModels.getState env)[name]?

/-- The `check` of each refinement the `refinement` command declared, by full
name. `#check_refinement` runs only these: a `NAME.check` written by hand could
be any `IO` code (a `do` block takes its monad from its last line), and the
check runs outside any sandbox, compiled or interpreted. The safety searches
`#safety_search` declared are here too, for the same reason. -/
initialize refinementChecks : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state name => state.insert name
    addImportedFn := fun entries => entries.foldl (fun state names =>
      names.foldl (fun state name => state.insert name) state) {} }

/-- Relations carry histories that BFS deliberately deduplicates; an exhaustive
BFS therefore never subsumes random walks of a relational check. -/
initialize relationalChecks : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state name => state.insert name
    addImportedFn := fun entries => entries.foldl (fun state names =>
      names.foldl (fun state name => state.insert name) state) {} }

/-- Record the current, finalized module. Place it after `#gen_spec`. -/
elab "#register_module" : command => do
  let mod ← getCurrentModule
  mod.throwIfSpecNotFinalized
  modifyEnv fun env => exportedModels.addEntry env mod

end Veil.ModelChecker.Refinement

namespace InVeil
open Lean

abbrev VCDeclarations := Std.HashMap (Name × Name) Name

/-- The declarations produced by `#inveil_gen_theorems`, keyed by module, action and clause.
A module's entry is authoritative even when some VCs are missing. -/
initialize vcDeclarations :
    SimplePersistentEnvExtension (Name × VCDeclarations) (Std.HashMap Name VCDeclarations) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state (mod, vcs) => state.insert mod vcs
    addImportedFn := fun entries => entries.foldl (fun state vcs =>
      vcs.foldl (fun state (mod, vcs) => state.insert mod vcs) state) {} }

/-- Keep the action and clause in separate name components, and use a fresh suffix if a
declaration already occupies that name. -/
def freshVCDeclarationName [Monad m] [MonadEnv m] (ns act clause : Name) : m Name := do
  let base := Name.str (Name.str ns act.toString) clause.toString
  let env ← getEnv
  let mut name := base
  let mut i := 0
  while env.contains name do
    name := .num base i
    i := i + 1
  return name

end InVeil
