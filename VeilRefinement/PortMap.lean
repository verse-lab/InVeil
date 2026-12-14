import VeilRefinement.Registry

/-! # A finite counterpart, read in the concrete model's vocabulary

A package may run its finite refinement checks on a finite counterpart of its
concrete model (`concrete.finite` in `inference.json`). The counterpart changes
the type of the very fields that made the concrete model unexecutable (a
relation over a sort becomes a list, an `Int`-indexed function one over a
bounded index), and may turn theory symbols into definitions of its own. The
refinement map is written once, in the concrete model's vocabulary; on the
counterpart it is read through the package's port map.

The port map is a problem file. The checker elaborates it right after the
counterpart's source, inside `namespace <module>`, and then this command, with
the concrete model's sorts, mutable fields and theory symbols, each with its
type as the concrete model declares it:

```lean
namespace M
def port_msgs (msgs : OrdList message) : message → Bool := fun m => m ∈ msgs
def port_mFrom : message → participant := fun m => m.mFrom
#inveil_port_map [participant, message] [(msgs : message → Bool)] [(mFrom : message → participant)]
end M
```

For each listed symbol `X`:

* `M.port_X`, when declared, stands for it. Its leading explicit arguments are
  named after fields of the counterpart (mutable or immutable fields for a
  mutable symbol, immutable ones for a theory symbol) and receive them; the
  rest of its type must be the concrete model's type of `X`, elaborated here
  (a concrete sort `s` read as `M.port_s` when that is declared). Otherwise
  this command fails.
* The counterpart's own sorts (`type`s and `enum`s) are parameters of its
  module, so every type here is elaborated under the module's parameter and
  class binders (`portModuleBinders`). A `port_` declaration that mentions
  them takes them as implicit arguments (and the classes it needs as instance
  arguments); one named after a sort of the module is that sort here. An
  instance argument the binders do not provide is rejected, unless its class
  is one every instance supplies for a sort it fixes (`deferrableClasses`:
  `Veil.Enumeration`, `Veil.FinEncodable`) and its argument is a sort of the
  module: it is then deferred, left to where the map is elaborated against
  an instance. An entry may so search a sort, e.g. for the element whose id
  (a theory symbol) is the `Int` the concrete model indexes by.
* Without `M.port_X`, a field of the counterpart of the same name, kind and
  type stands for itself. A symbol that has neither is missing: a map that
  reads it fails with "port_map does not define port_X".

`portRewrite` then rewrites a map's syntax before it is elaborated against the
counterpart: `c.X` (in a `state_map`, a relation clause) and `th.X` (in a
`theory_map`, and in a `state_map` or relation clause, where `th`, the
`theory_map`'s binder, is bound to the instance's theory) become `M.port_X`
applied to the fields it takes (for `c.X`, an immutable one read from the
instance's theory; for `th.X`, from `th`), its implicit
arguments left to unification (an entry with a deferred instance through
`inveil_port_app%`, which synthesizes it with the instance's sorts, or fails
naming the entry and the instance it needs); a sort of the concrete model
named in `sorts` becomes `M.port_s` (`portSortApp`). On a model this command
did not run in (the concrete model itself) nothing is rewritten.
-/

namespace Veil.ModelChecker.Refinement
open Lean Elab Command Meta

/-- How the counterpart provides one symbol of the concrete model. -/
inductive PortSource where
  /-- A field of the counterpart of the same name, kind and type. -/
  | same
  /-- `decl`, applied to the counterpart's fields `args`, each marked when it is immutable
  (read from the instance's theory). `deferred`: it takes an instance argument that only an
  instance's sorts supply (`deferrableClasses`), synthesized where the map is elaborated. -/
  | defined (decl : Name) (args : Array (Name × Bool)) (deferred : Bool)
  /-- Neither: why, for the error of a map that reads it. -/
  | missing (why : String)
  deriving Inhabited

structure PortMapInfo where
  modName : Name
  fieldEntries : Array (Name × PortSource) := #[]
  thyEntries : Array (Name × PortSource) := #[]
  /-- Each concrete sort and its `port_` abbreviation, when declared. -/
  sortEntries : Array (Name × Option Name) := #[]
  deriving Inhabited

initialize portMaps : SimplePersistentEnvExtension PortMapInfo (NameMap PortMapInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m i => m.insert i.modName i
    addImportedFn := fun es => es.foldl (fun m is => is.foldl (fun m i => m.insert i.modName i) m) {} }

/-- The module of each executable instance, by the instance's full namespace. -/
initialize instanceModules : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (i, mod) => m.insert i mod
    addImportedFn := fun es => es.foldl (fun m is => is.foldl (fun m (i, mod) => m.insert i mod) m) {} }

def portMapOf? (env : Environment) (modName : Name) : Option PortMapInfo :=
  (portMaps.getState env).find? modName

/-- The port map of the module whose instance `inst` (as a `refinement` command names it) is. -/
def portMapOfInstance? (inst : Ident) : CommandElabM (Option PortMapInfo) := do
  let some full ← (try some <$> liftCoreM (realizeGlobalConstNoOverload (mkIdent (inst.getId ++ `model)))
      catch _ => pure none) | return none
  let env ← getEnv
  let some mod := (instanceModules.getState env).find? full.getPrefix | return none
  return portMapOf? env mod

syntax portSymbol := "(" ident " : " term ")"

/-- Run by the checker after a finite counterpart and its port map; never written by hand. -/
syntax (name := portMapCmd) "#inveil_port_map " "[" ident,* "]" " [" portSymbol,* "]" " [" portSymbol,* "]" : command

private def portName (x : Name) : Name := .mkSimple ("port_" ++ x.toString)

private def normalized (s : String) : String :=
  let s := ((s.replace "->" "→").replace "\n" " ").replace "\t" " "
  " ".intercalate (s.splitOn " " |>.filter (· ≠ ""))

/-- `d`, a `port_` declaration, as a term: `@d a₁ … aₖ` when it takes leading implicit or
instance arguments, each implicit one named after one of `sorts` (the counterpart's sorts and
parameters) given that sort, the others left to elaboration (`_`); else `d`. -/
def portSortApp (d : Name) (sorts : Array Name) : CommandElabM Syntax := do
  let some info := (← getEnv).find? d | return mkCIdent d
  let mut ty := info.type
  let mut args : Array Term := #[]
  repeat
    match ty with
    | .forallE n _ b bi =>
      if bi.isExplicit then break
      let n := n.eraseMacroScopes
      args := args.push (← if !bi.isInstImplicit && sorts.contains n then `($(mkIdent n):ident) else `(_))
      ty := b
    | _ => break
  if args.isEmpty then return mkCIdent d
  `(@$(mkCIdent d) $args*)

/-- `t` with each concrete sort that has a `port_` abbreviation read as it (`portSortApp`). -/
private def overSorts (sortEntries : Array (Name × Option Name)) (sorts : Array Name) (t : Syntax) :
    CommandElabM Syntax :=
  t.replaceM fun s => do
    if s.isIdent then
      match sortEntries.find? (·.1 == s.getId.eraseMacroScopes) with
      | some (_, some d) => return some (← portSortApp d sorts)
      | _ => return none
    else return none

/-- `t` elaborated as a type with no error recovery: none when it fails or leaves a hole. -/
private def elabType? (t : Syntax) : TermElabM (Option Expr) := do
  try
    Term.withoutErrToSorry do
      let e ← Term.elabType t
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then return none
      return some e
  catch _ => return none

private def componentType (sc : StateComponent) : TermElabM Syntax := do
  let mut t : Syntax := sc.codomainTerm
  for d in sc.domainTerms.reverse do
    t ← `($(⟨d⟩) → $(⟨t⟩))
  return t

private def ppType (e : Expr) : TermElabM String := do
  return toString (← ppExpr (← instantiateMVars e))

/-- The classes of a `port_` entry's instance arguments that the module's binders need not
provide: those the explicit-state checker needs of a sort, which every instance that fixes the
sort to a finite type (`Fin n`, an enum) supplies. Such an argument, over one of the module's
sorts, is synthesized where the map is elaborated against an instance (`inveil_port_app%`). -/
def deferrableClasses : List Name := [``Veil.Enumeration, ``Veil.FinEncodable]

private def deferrableClassesText : String :=
  " or ".intercalate (deferrableClasses.map fun c => s!"`{c}`")

/-- The binders the counterpart's types are elaborated under: its sorts (`type`s and `enum`s)
and other parameters, and the class assumptions Veil adds on them (`DecidableEq`, `Inhabited`,
an enum's constructors, an `instantiate`d class). A Veil sort is a parameter of the module, fixed
only by an instance, so no constant names it after the module. -/
def portModuleBinders (mod : Module) : CommandElabM (Array Syntax) := do
  let classes := mod.parameters.filter fun p => match p.kind with
    | .moduleTypeclass .sortAssumption | .moduleTypeclass .userDefined => true
    | _ => false
  return ((← mod.uninterpretedParamBinders) ++ (← classes.mapM (·.binder))).map (·.raw)

/-- `ty`, a `port_` declaration's type, with its implicit and instance arguments as
metavariables (an implicit one named after a variable of the local context, a sort of the
counterpart, is that variable), its explicit arguments named after `fields` (with their types),
and the rest of the type. The instance metavariables are returned to be synthesized once the
types are unified. -/
private def peel (ty : Expr) (fields : Array Name) : TermElabM (Array (Name × Expr) × Array Expr × Expr) := do
  let mut ty := ty
  let mut args := #[]
  let mut insts := #[]
  repeat
    match ty with
    | .forallE n d b bi =>
      if bi.isExplicit then
        unless fields.contains n.eraseMacroScopes do break
        if b.hasLooseBVars then throwError "its argument {n} is dependent"
        args := args.push (n.eraseMacroScopes, d)
        ty := b
      else
        let lctx ← getLCtx
        let local? : Option LocalDecl :=
          if bi.isInstImplicit then none else lctx.findFromUserName? n.eraseMacroScopes
        let arg ← match local? with
          | some decl => pure decl.toExpr
          | none => mkFreshExprMVar d (if bi.isInstImplicit then .synthetic else .natural)
        if bi.isInstImplicit then insts := insts.push arg
        ty := b.instantiate1 arg
    | _ => break
  return (args, insts, ty)

/-- How the counterpart `mod` provides the concrete `kindName` `x` of type `t`; run under
`portModuleBinders`. A field entry may take the counterpart's mutable and immutable fields, a
theory symbol's its immutable fields only. -/
private def resolveSymbol (modName : Name) (mod : Module) (theorySymbol : Bool) (x : Name) (t tyStx : Syntax) :
    TermElabM PortSource := do
  let kindName := if theorySymbol then "theory symbol" else "field"
  let own := if theorySymbol then mod.immutableComponents else mod.mutableComponents
  let takes := if theorySymbol then mod.immutableComponents else mod.mutableComponents ++ mod.immutableComponents
  let env ← getEnv
  let decl := modName ++ portName x
  let expected? ← elabType? tyStx
  if env.contains decl then
    let some expected := expected?
      | throwError "port_map: cannot elaborate the concrete model's type of {x}, `{t}`, in the finite \
          counterpart; declare `port_<sort>` abbreviations for its sorts"
    let info ← getConstInfo decl
    let ty ← instantiateTypeLevelParams info.toConstantVal (← info.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (args, insts, rest) ← try peel ty (takes.map (·.name))
      catch e => throwError "port_map: {portName x} cannot be used: {e.toMessageData}"
    for (a, argTy) in args do
      if let some sc := takes.find? (·.name == a) then
        if let some fieldTy ← elabType? (← componentType sc) then
          unless ← isDefEq argTy fieldTy do
            throwError "port_map: {portName x} takes {a} as `{← ppType argTy}`, but the finite \
              counterpart's {a} has type `{← ppType fieldTy}`"
    unless ← isDefEq rest expected do
      throwError "port_map: {portName x} gives `{← ppType rest}`, but the concrete model's {kindName} {x} \
        has type `{t.prettyPrint}` (`{← ppType expected}` here)"
    let sorts := (← mod.uninterpretedParamIdents).map (·.getId)
    let mut deferred := false
    for inst in insts do
      if (← instantiateMVars inst).isMVar then
        let cls ← instantiateMVars (← inferType inst)
        match ← (try some <$> synthInstance cls catch _ => pure none) with
        | some found => discard <| isDefEq inst found
        | none =>
          -- Left to the instance: a finiteness class of one of the module's sorts.
          let lctx ← getLCtx
          let overSort := match cls.getAppFn.constName?, cls.getAppArgs with
            | some c, #[a] => deferrableClasses.contains c && a.isFVar &&
                (lctx.find? a.fvarId!).any fun (d : LocalDecl) => sorts.contains d.userName.eraseMacroScopes
            | _, _ => false
          unless overSort do
            throwError "port_map: {portName x} needs an instance of `{← ppType cls}`, which the finite \
              counterpart does not provide (of the classes it does not provide, only \
              {deferrableClassesText} of one of its sorts is left to the instance)"
          deferred := true
    return .defined decl (args.map fun (a, _) => (a, mod.immutableComponents.any (·.name == a))) deferred
  match own.find? (·.name == x) with
  | none => return .missing s!"the finite counterpart has no {kindName} {x}"
  | some sc =>
    let ownStx ← componentType sc
    let same ← match expected?, ← elabType? ownStx with
      | some a, some b => withoutModifyingState (isDefEq a b)
      | _, _ => pure (normalized (toString t.prettyPrint) == normalized (toString ownStx.prettyPrint))
    if same then return .same
    return .missing s!"the concrete model's {kindName} {x} has type `{t.prettyPrint}`, the finite \
      counterpart's has type `{ownStx.prettyPrint}`"

@[command_elab portMapCmd]
def elabPortMap : CommandElab := fun stx => do
  let modName ← getCurrNamespace
  let some mod := findExportedModule? (← getEnv) modName
    | throwError "#inveil_port_map: {modName} is not an exported Veil module (it runs inside `namespace <module>` \
        after the finite counterpart)"
  let env ← getEnv
  let sortEntries := stx[2].getSepArgs.map fun s =>
    let n := s.getId.eraseMacroScopes
    (n, if env.contains (modName ++ portName n) then some (modName ++ portName n) else none)
  let sorts := (← mod.uninterpretedParamIdents).map (·.getId)
  let binders ← portModuleBinders mod
  let entries (i : Nat) := stx[i].getSepArgs.map fun e => (e[1].getId.eraseMacroScopes, e[3])
  -- A rejected entry is reported here and stays missing, so that a map reading it fails as well.
  let resolve (theorySymbol : Bool) (x : Name) (t : Syntax) : CommandElabM PortSource := do
    try
      let tyStx ← overSorts sortEntries sorts t
      liftTermElabM <| Term.elabBinders binders fun _ => resolveSymbol modName mod theorySymbol x t tyStx
    catch e =>
      logException e
      return .missing s!"its entry is rejected (see the port map's error)"
  let mut fieldEntries := #[]
  for (x, t) in entries 5 do
    fieldEntries := fieldEntries.push (x, ← resolve false x t)
  let mut thyEntries := #[]
  for (x, t) in entries 8 do
    thyEntries := thyEntries.push (x, ← resolve true x t)
  modifyEnv (portMaps.addEntry · { modName, fieldEntries, thyEntries, sortEntries })

/-- `inveil_port_app% d a₁ … aₖ`: the `port_` entry `d` applied to `a₁ … aₖ`, as `d a₁ … aₖ`
elaborates, except that an instance argument whose class the arguments determine is synthesized
here, so that a missing one (a deferred instance, `deferrableClasses`, that the instance's sorts
do not supply) is reported as the port entry's. Written by `portRewrite`, never by hand. -/
syntax (name := portAppStx) "inveil_port_app% " ident (ppSpace colGt term:max)* : term

@[term_elab portAppStx]
def elabPortApp : Term.TermElab := fun stx _ => do
  let decl := stx[1].getId.eraseMacroScopes
  let mut e ← mkConstWithFreshMVarLevels decl
  let mut ty ← inferType e
  let mut insts := #[]
  let mut rest := stx[2].getArgs.toList
  -- Its arguments, and the implicit and instance ones up to the next explicit one after them.
  repeat
    match ty with
    | .forallE _ d b bi =>
      let arg ← if bi.isExplicit then
          let a :: r := rest | break
          rest := r
          Term.elabTermEnsuringType a d
        else
          let m ← mkFreshExprMVar d (if bi.isInstImplicit then .synthetic else .natural)
          if bi.isInstImplicit then insts := insts.push m
          pure m
      e := .app e arg
      ty := b.instantiate1 arg
    | _ => break
  unless rest.isEmpty do throwError "port_map: {decl} takes fewer arguments than its entry is given"
  Term.synthesizeSyntheticMVars (postpone := .yes)
  for m in insts do
    let cls ← instantiateMVars (← inferType m)
    if cls.hasExprMVar then
      Term.registerSyntheticMVar (← getRef) m.mvarId! (.typeClass none)
    else
      match ← (try some <$> synthInstance cls catch _ => pure none) with
      | some v => m.mvarId!.assign v
      | none => throwError "port_map: {decl.getString!} needs an instance of \
          `{← ppExpr cls}`, which this instance does not provide; give the sort a finite type \
          that has one (`Fin n`, an enum)"
  return e

/-- The entry of `table` an identifier `binder.X…` reads, with `X` and the rest. -/
private def portEntry? (table : Array (Name × PortSource)) (b : Name) (s : Syntax) :
    Option (Name × List Name × PortSource) := do
  guard s.isIdent
  let n := s.getId.eraseMacroScopes
  guard (n.components.head? == some b)
  let x :: rest := n.components.drop 1 | none
  let (_, src) ← table.find? (·.1 == x)
  return (x, rest, src)

private partial def identifiers (s : Syntax) : Array Syntax :=
  if s.isIdent then #[s] else s.getArgs.foldl (· ++ identifiers ·) #[]

/-- `body` with `binder.X…` read through `info` (`fromTheory`: its theory symbols, else its fields).
A field entry's argument named after an immutable field of the counterpart is read from
`theoryTerm`, the instance's theory (a theory symbol's arguments are all read from `binder`).
Every identifier that reads a missing symbol is an error. -/
def portRewrite (info : PortMapInfo) (fromTheory : Bool) (binder : Syntax) (body : Syntax)
    (theoryTerm : Term := ⟨mkIdent `_portTheory⟩) : CommandElabM Syntax := do
  let b := binder.getId.eraseMacroScopes
  let table := if fromTheory then info.thyEntries else info.fieldEntries
  let missing := (identifiers body).filterMap fun s => match portEntry? table b s with
    | some (x, _, .missing why) => some (s, x, why)
    | _ => none
  if let some (last, x, why) := missing.back? then
    for (s, x, why) in missing.pop do
      logErrorAt s m!"port_map does not define {portName x}: {why}"
    throwErrorAt last "port_map does not define {portName x}: {why}"
  body.replaceM fun s => do
    match portEntry? table b s with
    | none | some (_, _, .same) | some (_, _, .missing _) => return none
    | some (_, rest, .defined decl args deferred) =>
      let argStx ← args.mapM fun (a, inTheory) =>
        if inTheory && !fromTheory then `(($theoryTerm).$(mkIdent a):ident) else `($(mkIdent (b ++ a)):ident)
      let mut e : Term ← if deferred then `((inveil_port_app% $(mkCIdent decl) $argStx*))
        else `(($(mkCIdent decl) $argStx*))
      for r in rest do
        e ← `(($e).$(mkIdent r):ident)
      return some e

/-- A concrete sort `s` named in `t` read as `port_s` (`portSortApp`, over the counterpart's sorts
`own`); an error when the counterpart has neither. -/
def portSortRewrite (info : PortMapInfo) (own : Array Name) (t : Syntax) : CommandElabM Syntax := do
  t.replaceM fun s => do
    unless s.isIdent do return none
    let n := s.getId.eraseMacroScopes
    if own.contains n then return none
    match info.sortEntries.find? (·.1 == n) with
    | some (_, some d) => return some (← portSortApp d own)
    | some (_, none) =>
      if (← resolveGlobalName n).isEmpty then
        throwErrorAt s "port_map does not define {portName n}: the concrete sort {n} is not a sort of the \
          finite counterpart"
      return none
    | none => return none

end Veil.ModelChecker.Refinement
