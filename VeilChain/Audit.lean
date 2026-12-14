import VeilHarness
import VeilChain.Step

/-!
# The chain's acceptance audit

`#chain_audit THM certificate M`: the axioms `THM` depends on, accepted only if each is one of
- `propext`, `Classical.choice`, `Quot.sound`;
- an SMT VC axiom `#inveil_gen_theorems` declared for one of `M`'s VCs (registered with its
  module and the hash of its statement): the certificate's trust, as in every direct result.

`#chain_audit THM` allows only the standard axioms, as required for a coupling proof.

Anything else rejects: `sorryAx` (a residual), a theorem the kernel rejected (kept as an axiom of
its own name), an axiom declared by hand, and an SMT VC axiom of another module (a step's version,
say): the chain's own obligations are kernel-checked. So does a theorem the kernel has not checked:
the audit reads the kernel's environment (`Environment.checked`, waited for), not the elaborator's,
where a theorem whose proof failed can stand without its value (elaborated asynchronously, its
header is added first). The verdict is one JSON line
(`"kind": "chain_audit"`, with `chain.auditNonce`), and an error when rejected.
-/

namespace VeilChain.Audit
open Lean Elab Command

register_option chain.auditNonce : String := {
  defValue := ""
  descr := "printed with each `#chain_audit` verdict: the gate sets a fresh one in its file and reads only \
    verdicts that carry it"
}

syntax (name := chainAudit) "#chain_audit " ident (&" certificate " ident)? : command

@[command_elab chainAudit] def elabChainAudit : CommandElab := fun stx => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let cert := if stx[2].isNone then none else some stx[2][1].getId
  let env ← getEnv
  -- The kernel's copy, once every pending declaration is checked: a theorem whose proof failed is not
  -- there, or its value uses `sorry`.
  let unchecked : Option String := match env.checked.get |>.find? thm with
    | none => some s!"{thm} was not checked by the kernel (its proof failed to elaborate)"
    | some (.thmInfo t) => if t.value.hasSorry then some s!"{thm}'s proof uses sorry" else none
    | some _ => some s!"{thm} is not a theorem in the kernel's environment"
  let axioms ← if unchecked.isSome then pure #[] else liftCoreM <| collectAxioms thm
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let certificate := axioms.filter fun a => cert.any (fun m => registeredSmtVCAxiomModule? env a == some m)
  let rejected := axioms.filter fun a => !standard.contains a && !certificate.contains a
  let names (xs : Array Name) : Json := toJson (xs.map (·.toString))
  let fields : List (String × Json) := [("kind", "chain_audit"),
    ("nonce", toJson (chain.auditNonce.get (← getOptions))), ("theorem", toJson thm.toString),
    ("certificate", toJson (cert.map Name.toString)), ("accepted", toJson (rejected.isEmpty && unchecked.isNone)),
    ("rejected", names rejected), ("certificate_smt", names certificate)]
  let extra : List (String × Json) := match unchecked with
    | some r => [("unchecked", toJson r)]
    | none => []
  IO.println (Json.mkObj (fields ++ extra)).compress
  if let some r := unchecked then
    throwError "#chain_audit: {r}"
  unless rejected.isEmpty do
    throwError "#chain_audit: {thm} depends on axioms the chain does not accept: \
      {", ".intercalate (rejected.map toString).toList}"

/-- Share the `sorryAx` dependency results across all declarations of the audited module.
For dependencies in other modules, use Lean's imported axiom summaries. -/
private partial def declarationsUsingSorry (env : Environment) (moduleIdx : ModuleIdx)
    (names : Array Name) : CoreM (Array Name) := do
  let kernel := env.checked.get
  let cache ← IO.mkRef ({} : NameMap Bool)
  let rec visit (name : Name) (visiting : NameSet) : CoreM (Bool × NameSet) := do
    if name == ``sorryAx then return (true, {})
    if let some result := (← cache.get).find? name then return (result, {})
    if visiting.contains name then return (false, ({} : NameSet).insert name)
    if env.getModuleIdxFor? name != some moduleIdx then
      let result := (← collectAxioms name).contains ``sorryAx
      cache.modify (·.insert name result)
      return (result, {})
    let some info := kernel.find? name
      | throwError "#chain_no_sorry: declaration {name} is missing from the kernel environment"
    let typeDeps := info.type.getUsedConstants
    let deps := match info with
      | .inductInfo decl => typeDeps ++ decl.ctors.toArray
      | .quotInfo _ => #[]
      | _ => typeDeps ++ ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let visiting := visiting.insert name
    let mut pending : NameSet := {}
    for dep in deps do
      let (usesSorry, blocked) ← visit dep visiting
      if usesSorry then
        cache.modify (·.insert name true)
        return (true, {})
      for ancestor in blocked do pending := pending.insert ancestor
    -- An inductive and its constructors can refer to each other. Cache a negative result
    -- only when no dependency on a still-active ancestor could change it.
    pending := pending.erase name
    if pending.isEmpty then cache.modify (·.insert name false)
    return (false, pending)
  names.filterM fun name => return (← visit name {}).1

/-- Audit the declarations of the named import. The driver's audit file uses legacy imports
so the imported module's private declarations and bodies are also available. -/
elab "#chain_no_sorry " mod:ident : command => do
  let env := (← getEnv).setExporting false
  let moduleName := mod.getId
  let some idx := env.getModuleIdx? moduleName
    | throwError "#chain_no_sorry: {moduleName} is not imported"
  let some data := env.header.moduleData[idx.toNat]?
    | throwError "#chain_no_sorry: no module data for {moduleName}"
  let bad ← liftCoreM <| declarationsUsingSorry env idx data.constNames
  unless bad.isEmpty do
    let lines := (bad.qsort Name.lt).map fun name => m!"{name} depends on sorryAx"
    throwError m!"#chain_no_sorry: {bad.size} declarations in {moduleName} depend on sorryAx\n{MessageData.joinSep lines.toList "\n"}"
  IO.println s!"chain version audit passed: {moduleName}"

end VeilChain.Audit
