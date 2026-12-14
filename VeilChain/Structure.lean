import VeilChain.Step
import Veil.Frontend.DSL.Module.VCGen.Frame

/-! A diagnostic view of a compiled Veil module. This command never generates verification
conditions or runs any closers. -/

namespace VeilChain.Structure
open Lean Elab Command Meta
open Veil hiding Module

private def names (xs : Array Name) : Json :=
  toJson (xs.map (·.toString))

private def value? (env : Environment) (name : Name) : Option Expr :=
  (env.find? name).bind fun info => info.value?

private def fieldOf? (state theoryName : Name) (fields immutables : Array Name) (e : Expr) : Option Name :=
  match e with
  | .proj owner i _ =>
    if owner == state then fields[i]? else if owner == theoryName then immutables[i]? else none
  | .const name _ =>
    if name.getPrefix == state || name.getPrefix == theoryName then
      let field := name.componentsRev.head!
      if fields.contains field || immutables.contains field then some field else none
    else none
  | _ => none

private def exprReads (state theoryName : Name) (fields immutables : Array Name) (exprs : Array Expr) :
    Array Name :=
  let constants := exprs.flatMap fun e => e.getUsedConstants.map (mkConst ·)
  ((constants ++ exprs.flatMap VeilChain.Sim.subterms)
    |>.filterMap (fieldOf? state theoryName fields immutables)).toList.eraseDups.toArray

private def localDefinition (env : Environment) (model : Name) (c : Name) : Bool :=
  let moduleIdx := env.getModuleIdxFor? model
  env.getModuleIdxFor? c == moduleIdx

private def details (model : Name) (exprs : Array Expr) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let subterms := exprs.flatMap VeilChain.Sim.subterms
  let existentials := subterms.filterMap fun e => do
    guard (e.isAppOfArity ``Exists 2)
    let .lam _ _ body _ := e.appArg!.consumeMData | none
    let nested := body.find? fun x =>
      x.isAppOfArity ``Exists 2 || (x.isForall && x.bindingBody!.hasLooseBVar 0)
    return Json.mkObj [("ground", toJson nested.isNone)]
  let defs ← (exprs.flatMap (·.getUsedConstants)).toList.eraseDups.filterM fun c => do
    let user := (privateToUserName? c).getD c
    if !localDefinition env (model ++ `State) c || user.isInternalDetail ||
       (env.getProjectionFnInfo? c).isSome || env.contains (c ++ `instLocalRProp) || (← isInstance c) then
      return false
    match env.find? c with
    | some (.opaqueInfo _) => return true
    | some (.defnInfo _) => return (← getReducibilityStatus c) != .reducible
    | _ => return false
  return [("exists", toJson existentials), ("opaque_definitions", names defs.toArray)]

private def actionGuards (body : Expr) : Array Expr := Id.run do
  let mut body := body.getLambdaBody.consumeMData
  let mut guards := #[]
  let mut lets := #[]
  repeat
    if body.isForall then
      guards := guards.push body.bindingDomain!
      body := body.bindingBody!.consumeMData
    else if body.isAppOfArity ``letEq 4 then
      lets := lets.push (body.getArg! 2)
      body := body.appArg!.bindingBody!.consumeMData
    else break
  return if guards.isEmpty then guards else guards ++ lets

private partial def sensitivePicks (stx : Syntax) : Bool :=
  let kind := stx.getKind
  kind == `Veil.letPick || kind == `Veil.ifSomeDo ||
    (kind == `Veil.pickExpression && stx.getArgs.any fun s => (s.find? fun t =>
      t.getKind == `setBuilder || (t.isIdent && t.getId == `Subtype) ||
        (match t with | .atom _ "//" => true | _ => false)).isSome) ||
    stx.getArgs.any sensitivePicks

private def actionRow (mod : Veil.Module) (state theoryName : Name) (fields immutables : Array Name)
    (p : ProcedureSpecification) : MetaM (Option Json) := do
  let .action name _ := p.info | return none
  let env ← getEnv
  let act := toExtName (mod.name ++ name)
  let shape := frameAction? env act state fields.size
  let wp := value? env (toWpLocalPredName act)
  let guards := wp.map actionGuards |>.getD #[]
  let writes := shape.map fun shape => shape.changed.filterMap (fields[·]?)
  let lambdaUpdate := shape.any fun shape => wp.any fun wp =>
    let post := (actionPost wp).getAppArgs
    let args := (post.back?.map Expr.getAppArgs).getD #[]
    let values := args.extract (args.size - fields.size) args.size
    shape.changed.any fun i => values[i]?.any fun x => x.consumeMData.isLambda
  let extra ← details mod.name guards
  return some <| Json.mkObj <| [
    ("name", toJson name.toString), ("writes", (writes.map names).getD Json.null),
    ("guard_reads", if wp.isSome then names (exprReads state theoryName fields immutables guards) else Json.null),
    ("lambda_update", toJson lambdaUpdate), ("subtype_or_set_pick", toJson (sensitivePicks p.userSyntax))
  ] ++ extra
where
  actionPost (wp : Expr) : Expr := Id.run do
    let mut body := wp.getLambdaBody.consumeMData
    repeat
      if body.isForall then body := body.bindingBody!.consumeMData
      else if body.isAppOfArity ``letEq 4 then body := body.appArg!.bindingBody!.consumeMData
      else break
    return body

private def clauseRow (mod : Veil.Module) (state theoryName : Name) (allFields : Array Name)
    (a : StateAssertion) : MetaM (Option Json) := do
  let kind ← match a.kind with
    | .safety => pure "safety"
    | .invariant => pure "invariant"
    | .trustedInvariant => pure "trusted invariant"
    | _ => return none
  let env ← getEnv
  let name := mod.name ++ a.name
  let fields := mod.mutableComponents.map (·.name)
  let immutables := mod.immutableComponents.map (·.name)
  let body := (value? env name).map Expr.getLambdaBody
  let reads := match frameReads? env name allFields.size with
    | some indices => some <| (allFields.mapIdx fun i field =>
        if indices.contains (allFields.size - 1 - i) then some field else none).reduceOption
    | none => body.map fun e => exprReads state theoryName fields immutables #[e]
  return some <| Json.mkObj <| [("name", toJson a.name.toString), ("kind", toJson kind),
    ("reads", (reads.map names).getD Json.null)] ++ (← details mod.name (body.toArray))

private def fieldRow (mod : Veil.Module) (sc : StateComponent) : MetaM Json := do
  let owner := mod.name ++ if sc.isMutable then `State else `Theory
  let fieldType := ((← getEnv).find? (owner ++ sc.name)).map ConstantInfo.type
  let toSet := fieldType.any fun t => (t.find? fun e =>
    match e with
    | .forallE _ domain body _ =>
      [`Set, `Finset, `Std.HashSet, `Std.TreeSet].any body.getForallBody.getAppFn.isConstOf &&
        !domain.getAppFn.isConstOf owner
    | _ => false).isSome
  return Json.mkObj [("name", toJson sc.name.toString), ("mutable", toJson sc.isMutable),
    ("function_to_set", toJson (toSet && !sc.domainTerms.isEmpty))]

elab "#chain_structure " id:ident : command => do
  let env ← getEnv
  let name := id.getId
  let some mod := Veil.ModelChecker.Refinement.findExportedModule? env name
    | throwErrorAt id "no exported Veil module {name}"
  let state := name ++ `State
  let theoryName := name ++ `Theory
  let fields := mod.mutableComponents.map (·.name)
  let immutables := mod.immutableComponents.map (·.name)
  let data ← liftTermElabM <| (show MetaM Json from do
    let actionRows ← mod.procedures.filterMapM (actionRow mod state theoryName fields immutables)
    let clauseRows ← mod.assertions.filterMapM (clauseRow mod state theoryName (immutables ++ fields))
    let fieldRows ← mod.signature.mapM (fieldRow mod)
    let definitions ← mod._declarations.toArray.filterMapM fun (name, kind) => do
      let .derivedDefinition defKind _ := kind | return none
      unless (defKind matches .ghost _ | .theoryGhost _) do return none
      let fullName := mod.name ++ name
      let body := (value? env fullName).map Expr.getLambdaBody
      let allFields := immutables ++ fields
      let reads := (frameReads? env fullName allFields.size).map fun indices =>
        (allFields.mapIdx fun i field =>
          if indices.contains (allFields.size - 1 - i) then some field else none).reduceOption
      return some <| Json.mkObj <| [("name", toJson name.toString), ("reads", (reads.map names).getD Json.null),
        ("lambda_definition", toJson (body.any fun e => (e.find? Expr.isLambda).isSome))] ++
        (← details mod.name body.toArray)
    return Json.mkObj [("fields", toJson fieldRows), ("actions", toJson actionRows),
      ("clauses", toJson clauseRows), ("definitions", toJson definitions)])
  IO.println data.compress

end VeilChain.Structure
