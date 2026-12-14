import Veil

namespace InVeil.ModelNames
open Lean Elab Term

/-- Is this declaration in a model being elaborated, or in a model imported by a proof? -/
private def inModel (name : Name) : TermElabM Bool := do
  if let some model := (← Veil.localEnv.get).currentModule then
    if model.name.isPrefixOf name then return true
  let mut ns := name.getPrefix
  while !ns.isAnonymous do
    if (← Veil.getExecutableModule? ns).isSome then return true
    ns := ns.getPrefix
  return false

/-- Proof imports can add a root constant alongside a model declaration made visible by
`open` (e.g. an enum class projection). Keep Lean's local and pre-resolved identifiers,
and intervene only when removing root declarations and exports leaves a unique model declaration. -/
private def modelIdent (id : Syntax) : TermElabM Syntax := do
  let .ident info raw name [] := id | throwUnsupportedSyntax
  unless name.isAtomic do throwUnsupportedSyntax
  let env ← getEnv
  let aliases := getAliases env name (skipProtected := true)
  unless env.contains name || !aliases.isEmpty do throwUnsupportedSyntax
  let candidates ← resolveGlobalName name
  let (roots, model) := candidates.partition fun (decl, _) => decl == name || aliases.contains decl
  unless !roots.isEmpty do throwUnsupportedSyntax
  let [(decl, [])] := model | throwUnsupportedSyntax
  unless ← inModel decl do throwUnsupportedSyntax
  -- Lean checks local binders before consulting the pre-resolved declaration.
  return .ident info raw name [.decl decl []]

/-- Keep normal type-directed overload resolution when it already succeeds. -/
private def elaborate (original refined : Syntax) (standard : TermElab) (expected : Option Expr) :
    TermElabM Expr := do
  if let some term ← observing? (withoutErrToSorry (standard original expected)) then
    return term
  standard refined expected

@[term_elab ident] def elabModelIdent : TermElab := fun stx expected => do
  elaborate stx (← modelIdent stx) elabIdent expected

@[term_elab Lean.Parser.Term.app] def elabModelApp : TermElab := fun stx expected => do
  elaborate stx (stx.setArg 0 (← modelIdent stx[0])) elabApp expected

end InVeil.ModelNames
