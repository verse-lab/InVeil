import Veil
import Lean.Util.CollectAxioms

/-!
# Goals proven together, and clauses derived from other clauses

Veil states one verification condition (VC) per action and invariant clause, and
`prove_veil_invariant_goal` proves one of them. Two things that cannot be said
that way:

* `prove_veil_invariant_goals A [c₁, …, cₙ] using wp by tac`: one proof that
  action `A` preserves several clauses, whose conclusion is the conjunction of
  their post-states (`c₁ ∧ … ∧ cₙ`, in this order) and whose hypotheses are the
  whole invariant in the pre-state, as in every VC. It is an ordinary theorem
  (not `@[veil]`); after it, one `@[veil]` theorem per clause is derived from it,
  each stated exactly as that clause's VC (`Module.mkInvariantGoalVC`), so each
  registers as its goal's proof.
* `derive [D] from [S₁, …, Sₖ]`, in the clause text: `D` follows from the
  `Sᵢ` in a single state (under the model's assumptions), a goal of its own.
  Every VC of `D` is then derived from that goal and the `Sᵢ` VCs of the same
  action, and depends on them (`deriveAfterGenSpec`).

Both derive an exact `@[veil]`-style VC from triples whose postconditions imply
its own: conjoin the triples (`meets_and`: demonic choice is conjunctive,
`VeilM.wp_iInf`), add the model's assumptions if needed (`meets_assumptions`),
then weaken (`meets_weaken`, Veil's `triple_weaken_postcondition`). Loom's
`wp_and` needs `MAlgDet`, which Veil's VC monad (`NonDetT`, demonic) has not: its
angelic half fails for nondeterminism; `VeilM.wp_iInf` is its demonic half.
-/

open Lean Elab Command Term Meta Tactic
open Loom.Order
open scoped Loom.Order
open Veil

namespace InVeil

section Lemmas

variable {m : Mode} {ρ σ α : Type}

open PartialCorrectness DemonicChoice ExceptionAsSuccess in
/-- Two postconditions each met if `act` succeeds make their conjunction met:
demonic choice is conjunctive (`VeilM.wp_iInf`). -/
theorem meets_and (act : VeilM m ρ σ α) (assu : ρ → Prop) (pre p q : SProp ρ σ)
    (hp : act.meetsSpecificationIfSuccessfulAssuming assu pre p)
    (hq : act.meetsSpecificationIfSuccessfulAssuming assu pre q) :
    act.meetsSpecificationIfSuccessfulAssuming assu pre (fun th st => p th st ∧ q th st) := by
  unfold VeilM.meetsSpecificationIfSuccessfulAssuming VeilM.meetsSpecificationIfSuccessful triple at *
  have key : (fun (_ : α) (th : ρ) (st : σ) => p th st ∧ q th st) =
      iInf (fun b : Bool => if b then (fun (_ : α) => p) else (fun (_ : α) => q)) := by
    funext a th st
    simp only [pi_iInf_apply, prop_iInf]
    apply propext
    constructor
    · rintro ⟨h1, h2⟩ b; cases b <;> simpa
    · intro h; exact ⟨by simpa using h true, by simpa using h false⟩
  rw [key, VeilM.wp_iInf]
  intro th st hpre
  simp only [pi_iInf_apply, prop_iInf]
  intro b; cases b
  · exact hq th st hpre
  · exact hp th st hpre

/-- A weaker postcondition is met (`triple_weaken_postcondition`). -/
theorem meets_weaken (act : VeilM m ρ σ α) (assu : ρ → Prop) (pre p q : SProp ρ σ)
    (hp : act.meetsSpecificationIfSuccessfulAssuming assu pre p)
    (hpq : ∀ th st, p th st → q th st) :
    act.meetsSpecificationIfSuccessfulAssuming assu pre q :=
  triple_weaken_postcondition act _ p q hp (fun th st h => hpq th st h)

/-- The model's assumptions hold after `act` too: they constrain the theory alone
(`VeilM.meetsSpecificationIfSuccessful_preserves_assumptions`). -/
theorem meets_assumptions (act : VeilM m ρ σ α) (assu : ρ → Prop) (pre p : SProp ρ σ)
    (hp : act.meetsSpecificationIfSuccessfulAssuming assu pre p) :
    act.meetsSpecificationIfSuccessfulAssuming assu pre (fun th st => assu th ∧ p th st) :=
  (VeilM.meetsSpecificationIfSuccessful_preserves_assumptions act assu pre p).mp hp

open PartialCorrectness DemonicChoice ExceptionAsSuccess in
/-- The empty conjunction holds after any successful action. -/
theorem meets_true (act : VeilM m ρ σ α) (assu : ρ → Prop) (pre : SProp ρ σ) :
    act.meetsSpecificationIfSuccessfulAssuming assu pre (fun _ _ => True) := by
  unfold VeilM.meetsSpecificationIfSuccessfulAssuming VeilM.meetsSpecificationIfSuccessful triple
  intro th st _
  change wp act (fun _ => ⊤) th st
  rw [wp_top]
  exact True.intro

/-- The empty conjunction holds after any transition. -/
theorem tr_true (tr : Transition ρ σ) (assu : ρ → Prop) (pre : SProp ρ σ) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre (fun _ _ => True) :=
  fun _ _ _ _ _ => True.intro

/-- `meets_and` for a transition. -/
theorem tr_and (tr : Transition ρ σ) (assu : ρ → Prop) (pre p q : SProp ρ σ)
    (hp : tr.meetsSpecificationIfSuccessfulAssuming assu pre p)
    (hq : tr.meetsSpecificationIfSuccessfulAssuming assu pre q) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre (fun th st => p th st ∧ q th st) :=
  fun r₀ s₀ s₁ h ht => ⟨hp r₀ s₀ s₁ h ht, hq r₀ s₀ s₁ h ht⟩

/-- `meets_weaken` for a transition. -/
theorem tr_weaken (tr : Transition ρ σ) (assu : ρ → Prop) (pre p q : SProp ρ σ)
    (hp : tr.meetsSpecificationIfSuccessfulAssuming assu pre p)
    (hpq : ∀ th st, p th st → q th st) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre q :=
  fun r₀ s₀ s₁ h ht => hpq r₀ s₁ (hp r₀ s₀ s₁ h ht)

/-- `meets_assumptions` for a transition. -/
theorem tr_assumptions (tr : Transition ρ σ) (assu : ρ → Prop) (pre p : SProp ρ σ)
    (hp : tr.meetsSpecificationIfSuccessfulAssuming assu pre p) :
    tr.meetsSpecificationIfSuccessfulAssuming assu pre (fun th st => assu th ∧ p th st) :=
  fun r₀ s₀ s₁ h ht => ⟨h.1, hp r₀ s₀ s₁ h ht⟩

end Lemmas

/-! ## Triples, as their parts -/

/-- A VC's body, `Spec act assu pre post`, as its parts. -/
structure Triple where
  /-- Whether it is a transition's (`using tr`). -/
  tr : Bool
  /-- `VeilM.meetsSpecificationIfSuccessfulAssuming m ρ σ α` or `Transition.… ρ σ`, unapplied
  to the action. -/
  head : Expr
  act : Expr
  assu : Expr
  pre : Expr
  post : Expr

/-- `e` as a triple, if it is one. -/
def Triple.of? (e : Expr) : Option Triple :=
  let e := e.consumeMData
  if e.isAppOfArity ``VeilM.meetsSpecificationIfSuccessfulAssuming 8 then
    let a := e.getAppArgs
    some { tr := false, head := mkAppN e.getAppFn a[:4], act := a[4]!, assu := a[5]!, pre := a[6]!, post := a[7]! }
  else if e.isAppOfArity ``Transition.meetsSpecificationIfSuccessfulAssuming 6 then
    let a := e.getAppArgs
    some { tr := true, head := mkAppN e.getAppFn a[:2], act := a[2]!, assu := a[3]!, pre := a[4]!, post := a[5]! }
  else none

/-- The triple with postcondition `post`. -/
def Triple.with (t : Triple) (post : Expr) : Expr :=
  mkApp4 t.head t.act t.assu t.pre post

/-- The implicit arguments of the lemmas above for this triple (`m ρ σ α`, or `ρ σ`). -/
def Triple.lemmaArgs (t : Triple) : Array Expr :=
  t.head.getAppArgs

/-- The lemma `wp` for an action's triple, `tr` for a transition's. -/
def Triple.lemma (t : Triple) (wp tr : Name) : Expr :=
  mkConst (if t.tr then tr else wp)

/-- `meets_and` (or `tr_and`): from `hp : t.with p`, `hq : t.with q`. -/
def Triple.and (t : Triple) (p q hp hq : Expr) : Expr :=
  mkAppN (t.lemma ``meets_and ``tr_and) (t.lemmaArgs ++ #[t.act, t.assu, t.pre, p, q, hp, hq])

/-- `meets_weaken` (or `tr_weaken`): from `hp : t.with p` and `hpq : ∀ th st, p th st → q th st`. -/
def Triple.weaken (t : Triple) (p q hp hpq : Expr) : Expr :=
  mkAppN (t.lemma ``meets_weaken ``tr_weaken) (t.lemmaArgs ++ #[t.act, t.assu, t.pre, p, q, hp, hpq])

/-- `meets_assumptions` (or `tr_assumptions`): from `hp : t.with p`. -/
def Triple.assumptions (t : Triple) (p hp : Expr) : Expr :=
  mkAppN (t.lemma ``meets_assumptions ``tr_assumptions) (t.lemmaArgs ++ #[t.act, t.assu, t.pre, p, hp])

/-- The theory and state types of a state predicate `post : ρ → σ → Prop`. -/
def sPropTypes (post : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← inferType post)
  let .forallE _ ρ b _ := ty | throwError "not a state predicate: {post}"
  let .forallE _ σ _ _ := b | throwError "not a state predicate: {post}"
  return (ρ, σ)

/-- `fun th st => body th st` for `ρ σ`. -/
def mkSProp (ρ σ : Expr) (body : Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `th ρ fun th => withLocalDeclD `st σ fun st => do
    mkLambdaFVars #[th, st] (← body th st)

/-- `fun th st => p th st ∧ q th st`, as `meets_and` states its postcondition. -/
def andSProp (ρ σ p q : Expr) : MetaM Expr :=
  mkSProp ρ σ fun th st => return mkAnd (mkApp2 p th st) (mkApp2 q th st)

/-- The conjunction `p₁ ∧ (p₂ ∧ …)` of the state predicates `ps`, as `meets_and`
states it, folded from the right, and its proof from proofs `hs` of each
(`Triple.and`). The empty conjunction is `True`. -/
def andTriples (t : Triple) (ps hs : Array Expr) : MetaM (Expr × Expr) := do
  if ps.isEmpty then
    let (ρ, σ) ← sPropTypes t.post
    let post ← mkSProp ρ σ fun _ _ => pure (mkConst ``True)
    let proof := mkAppN (t.lemma ``meets_true ``tr_true) (t.lemmaArgs ++ #[t.act, t.assu, t.pre])
    return (post, proof)
  let (ρ, σ) ← sPropTypes ps.back!
  let mut post := ps.back!
  let mut proof := hs.back!
  for i in (List.range (ps.size - 1)).reverse do
    let p := ps[i]!
    proof := t.and p post hs[i]! proof
    post ← andSProp ρ σ p post
  return (post, proof)

/-! ## The implication instance

Veil's local form of an action goal (`veil_apply_local_wp`) works on any
postcondition with a `LocalRProp` instance, and Veil gives one to each clause and
to a conjunction of them. A joint proof's goal for its `i`-th clause is
`c₁ → … → cᵢ` in the post-state; the instance for an implication is declared
here, once per module, as Veil declares the one for a conjunction
(`Module.declareLocalRPropTC`). -/

/-- The implication instance's name, in the module's namespace. -/
def impInstanceName : Name := `inveil_LocalRProp_imp

/-- Declare the implication instance in `mod`'s namespace, unless it is. -/
def ensureImpInstance (mod : Veil.Module) : CommandElabM Unit := do
  if (← getEnv).contains (mod.name ++ impInstanceName) then return
  let params := mod.parameters
  let implBinders ← (← params.mapM (·.binder)).mapM mkImplicitBinder
  let args ← params.mapM (·.arg)
  let fieldNames : Array Ident := (mod.immutableComponents ++ mod.mutableComponents).map fun sc => mkIdent sc.name
  let fieldBinders : Array (TSyntax ``Lean.Parser.Term.funBinder) ← fieldNames.mapM fun f => `(Lean.Parser.Term.funBinder| $f)
  let fieldArgs : Array Term ← fieldNames.mapM fun f => `(term| $f)
  let p := mkIdent `p; let q := mkIdent `q; let inst1 := mkIdent `inst1; let inst2 := mkIdent `inst2
  let th := mkIdent `th; let st := mkIdent `st
  let coreFn ← mkFunSyntax fieldBinders
    (← `(term| $inst1.$(mkIdent `core) $fieldArgs* → $inst2.$(mkIdent `core) $fieldArgs*))
  let cmd ← `(command|
    scoped instance $(mkIdent impInstanceName):ident $[$implBinders]* ($p $q : $(mkIdent ``SProp) $environmentTheory $environmentState)
        [$inst1 : @$localRPropTC $args* Prop $p] [$inst2 : @$localRPropTC $args* Prop $q] :
        @$localRPropTC $args* Prop (fun $th $st => $p $th $st → $q $th $st) where
      $(mkIdent `core):ident := $coreFn
      $(mkIdent `core_eq):ident := fun $th $st =>
        $(mkIdent ``congrArg₂) (fun a b => a → b) ($inst1.$(mkIdent `core_eq) $th $st) ($inst2.$(mkIdent `core_eq) $th $st))
  elabCommand cmd

/-! ## `prove_veil_invariant_goals` -/

/-- `prove_veil_invariant_goals A [c₁, …, cₙ] using wp by tac` proves that action
(or initializer) `A` preserves the clauses `c₁, …, cₙ` together (see the module
doc). The proof starts from the joint goal; `unveil_named` (or `unveil`) splits
it into one goal per clause, named after it, in order, the `i`-th with the
post-states of `c₁, …, cᵢ₋₁` as hypotheses. -/
syntax (name := proveVeilInvariantGoals) "prove_veil_invariant_goals " ident " [" ident,+ "]"
  " using " (&"wp" <|> &"tr") " by " Lean.Parser.Tactic.tacticSeqIndentGt : command

/-- The name of the joint theorem of `action`'s `clauses` (with `_tr` for `using tr`). -/
def jointName (act : Name) (clauses : Array Name) (style : VCStyle) : Name :=
  Name.mkSimple <| s!"{act}_joint_" ++ "_".intercalate (clauses.toList.map (·.toString))
    ++ (if style == .tr then "_tr" else "")

/-- The body of a VC statement, `∀ xs, Spec act assu pre post` or `Spec …`, with
its postcondition replaced by `post`. -/
partial def replacePost (stmt : Term) (post : Term) : CommandElabM Term := do
  match stmt with
  | `(∀ $bs*, $body) => do `(∀ $bs*, $(← replacePost body post))
  | `($f $args*) =>
    if args.isEmpty then throwError "unexpected VC statement {stmt}"
    `($f $(args.pop)* $post)
  | _ => throwError "unexpected VC statement {stmt}"

/-- The postcondition term of a VC statement. -/
partial def postOf (stmt : Term) : CommandElabM Term := do
  match stmt with
  | `(∀ $_*, $body) => postOf body
  | `($_ $args*) =>
    let some post := args.back? | throwError "unexpected VC statement {stmt}"
    return post
  | _ => throwError "unexpected VC statement {stmt}"

/-- Declare `name : type := value` (a theorem, checked by the kernel), with
`@[veil]` when `attr`: that registers it as the proof of the VC of that name. -/
def addVeilTheorem (name : Name) (ty value : Expr) (attr := true) : TermElabM Unit := do
  addDecl (Declaration.thmDecl (mkTheoremValEx name [] ty value []))
  if attr then
    Term.applyAttributes name #[{ name := `veil }]

/-- The names of the VCs Veil's manager has here, read without waiting for any
proof; none where no manager has VCs (a proof attempt, which imports the model
and registers nothing). -/
def managerVCNames : CommandElabM (Std.HashSet Name) := do
  try
    Verifier.withVCManager fun ref => do
      return (← ref.get).nodes.fold (init := {}) fun acc _ vc => acc.insert vc.name
  catch _ => return {}

/-- The proof of `vc` (a VC's `∀ xs, t.with post`, `xs` its parameters and the
action's arguments) from `joint : ∀ xs, t.with postJ` and `hpq : ∀ th st, postJ th st → post th st`,
built as a term: `fun xs => weaken (joint xs) hpq`. -/
def weakenedProof (vcType joint : Expr) (hpq : Expr → Expr → MetaM Expr) : MetaM Expr :=
  forallTelescope vcType fun xs body => do
    let some t := Triple.of? body | throwError "not a VC: {body}"
    let hJ := mkAppN joint xs
    let some tJ := Triple.of? (← instantiateMVars (← inferType hJ)) | throwError "not a joint VC: {hJ}"
    mkLambdaFVars xs (t.weaken tJ.post t.post hJ (← hpq tJ.post t.post))

/-- The `i`-th of the `n` right-nested conjuncts of `h : p₁ ∧ (p₂ ∧ …)` (types `ps`). -/
def conjunct (ps : Array Expr) (h : Expr) (i : Nat) : Expr := Id.run do
  let mut e := h
  for j in [0:i] do
    e := mkApp3 (mkConst ``And.right) ps[j]! (mkAndN (ps.toList.drop (j + 1))) e
  if i + 1 < ps.size then
    mkApp3 (mkConst ``And.left) ps[i]! (mkAndN (ps.toList.drop (i + 1))) e
  else e

/-- The conjuncts of `fun th st => A₁ ∧ … ∧ Aₙ` (right-nested, `n` of them),
each at `th st`. -/
def conjunctsAt (post th st : Expr) (n : Nat) : MetaM (Array Expr) := do
  let body := (mkApp2 post th st).headBeta
  let mut parts := #[]
  let mut e := body
  for _ in [0:n - 1] do
    let some (a, b) := e.consumeMData.and? | throwError "not a conjunction of {n} clauses: {body}"
    parts := parts.push a; e := b
  return parts.push e

@[command_elab proveVeilInvariantGoals]
def elabProveVeilInvariantGoals : CommandElab := fun stx => do
  let actionId : Ident := ⟨stx[1]⟩
  let clauseIds : Array Ident := stx[3].getSepArgs.map (⟨·⟩)
  let style : VCStyle := if stx[6][0].getAtomVal == "tr" then .tr else .wp
  let proof : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[8]⟩
  let mod ← getCurrentModule (errMsg := "prove_veil_invariant_goals must be used inside a Veil module")
  mod.throwIfSpecNotFinalized
  let clauses := clauseIds.map (·.getId)
  for i in [0:clauses.size] do
    if clauses[:i].toArray.contains clauses[i]! then
      throwErrorAt clauseIds[i]! "clause {clauses[i]!} is listed twice"
  let mod ← withReader (fun ctx => { ctx with snap? := none }) <| mod.ensureVerificationSpec actionId
  -- Each clause's own VC, exactly as Veil states it (and as `prove_veil_invariant_goal` proves it).
  let vcs ← clauseIds.mapM fun c => mod.mkInvariantGoalVC actionId c style
  let first := vcs[0]!
  for (vc, c) in vcs.zip clauseIds do
    unless vc.params.size == first.params.size &&
        (vc.params.zip first.params).all fun (a, b) => a.raw.structEq b.raw do
      throwErrorAt c "the VC of {c.getId} has other parameters than the VC of {clauses[0]!}"
  ensureImpInstance mod
  -- The joint statement: the first clause's VC with the conjunction of all their postconditions.
  let posts ← vcs.mapM fun vc => postOf vc.statement
  let th := mkIdent `th; let st := mkIdent `st
  let conj ← posts.pop.foldrM (init := ← `(term| $(posts.back!) $th $st))
    fun p acc => `(term| $p $th $st ∧ $acc)
  let jointPost ← `(term| (fun $th $st => $conj))
  let jointStmt ← replacePost first.statement jointPost
  let joint := jointName actionId.getId clauses style
  let jointId := mkIdentFrom actionId joint
  let cmd ← `(command| theorem $jointId $(first.params)* : $jointStmt := by $proof)
  -- Elaborated synchronously: a derived theorem must not stand for a joint proof that failed.
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand cmd
  let some info := (← getEnv).find? ((← getCurrNamespace) ++ joint) | return
  let ok ← liftCoreM do
    return !(← Lean.collectAxioms info.name).contains ``sorryAx
  unless ok do
    logErrorAt actionId m!"the joint proof is incomplete: no goal of {clauses} is proven by it"
    return
  -- One `@[veil]` theorem per clause, stated exactly as its VC, from the joint theorem; registered
  -- where Veil's manager has the VCs (not in a proof attempt).
  let registered ← managerVCNames
  liftTermElabM do
    for (vc, i) in vcs.zipIdx do
      let ty ← vc.toVCStatement.type
      let value ← weakenedProof ty (mkConst info.name) fun postJ post => do
        let (ρ, σ) ← sPropTypes post
        mkSProp ρ σ fun th st => do
          let parts ← conjunctsAt postJ th st clauses.size
          withLocalDeclD `h (mkAndN parts.toList) fun h => do
            mkLambdaFVars #[h] (conjunct parts h i)
      addVeilTheorem ((← getCurrNamespace) ++ vc.name) ty value (attr := registered.contains vc.name)

/-! ## Splitting a joint goal -/

/-- The clause constants of a joint goal's postcondition `fun th st => c₁ … th st ∧ …`:
each `@cᵢ args`, the conjunct with its last two arguments dropped. None when
`post` is not such a conjunction (an ordinary goal's postcondition is the clause
itself, no `fun`). -/
def jointClauses? (post : Expr) : MetaM (Option (Array Expr)) := do
  let .lam _ _ (.lam _ _ body _) _ := post.consumeMData | return none
  let mut parts := #[]
  let mut e := body
  repeat
    match e.consumeMData.and? with
    | some (a, b) => parts := parts.push a; e := b
    | none => parts := parts.push e; break
  let mut out := #[]
  for a in parts do
    let a := a.consumeMData
    let args := a.getAppArgs
    unless args.size ≥ 2 && args[args.size - 1]! == .bvar 0 && args[args.size - 2]! == .bvar 1 do return none
    let c := mkAppN a.getAppFn args[:args.size - 2]
    if c.hasLooseBVars then return none
    out := out.push c
  return some out

/-- Whether `g` is a joint goal: past its leading binders, a triple whose postcondition is a
conjunction of clauses (`jointClauses?`). -/
def jointGoal? (g : MVarId) : MetaM Bool := g.withContext do
  forallTelescope (← instantiateMVars (← g.getType)) fun _ body => do
    let some t := Triple.of? body | return false
    return (← jointClauses? t.post).isSome

/-- `c₁ → … → cᵢ` as a state predicate (`c₁` itself for the first). -/
def chainSProp (ρ σ : Expr) (cs : Array Expr) : MetaM Expr := do
  if cs.size == 1 then return cs[0]!
  mkSProp ρ σ fun th st => do
    let ps := cs.map (mkApp2 · th st)
    return ps.pop.foldr (init := ps.back!) fun p acc => mkForall `_ .default p acc

/-- The proof of `∀ th st, P₁ th st ∧ (P₂ th st ∧ …) → A₁ ∧ … ∧ Aₙ`, where `Pᵢ` is
`c₁ → … → cᵢ` (`chainSProp`) and `Aᵢ` is `cᵢ th st`: each clause from the ones
before it. `conjPost` is the conjunction `andTriples` built. -/
def chainProof (ρ σ conjPost jointPost : Expr) (cs : Array Expr) : MetaM Expr :=
  withLocalDeclD `th ρ fun th => withLocalDeclD `st σ fun st => do
    let hType := (mkApp2 conjPost th st).headBeta
    withLocalDeclD `h hType fun h => do
      -- The types of the conjuncts of `h`, right-nested.
      let mut types := #[]
      let mut e := hType
      for _ in [0:cs.size - 1] do
        let some (a, b) := (← whnfR e).and? | throwError "chainProof: not a conjunction: {e}"
        types := types.push a.headBeta; e := b.headBeta
      types := types.push e.headBeta
      -- Each clause in turn: the `i`-th conjunct applied to the clauses before it.
      let mut got := #[]
      for i in [0:cs.size] do
        got := got.push (mkAppN (conjunct types h i) got)
      let parts := cs.map (mkApp2 · th st)
      let mut out := got.back!
      for i in (List.range (cs.size - 1)).reverse do
        out := mkApp4 (mkConst ``And.intro) parts[i]! (mkAndN (parts.toList.drop (i + 1))) got[i]! out
      let target := (mkApp2 jointPost th st).headBeta
      unless ← isDefEq (← inferType out) target do
        throwError "chainProof: {← inferType out} is not {target}"
      mkLambdaFVars #[th, st, h] out

/-- The tactics that finish Veil's `unveil` after the local form (`elabVeilHuman`'s
cleanup), on the goal alone: the hypotheses had them already. -/
def leafCleanup : TacticM Unit := do
  -- The earlier clauses are implication domains in a joint leaf. Recursive simp
  -- discharge can revisit those entire clauses while trying to prove that they
  -- are empty or nonempty. Typeclass synthesis can still supply these instances.
  evalTactic (← `(tactic| (
    veil_dsimp +instances only [nextSimp]
    veil_dsimp +instances only [↓ reduceStateLabelDomainCodomainDsimproc]
    open Classical in veil_simp +instances only [↓ Veil.letEq_decide_eq_ite, smtSimp]
    veil_simp +instances (maxDischargeDepth := 0)
    try veil_clear)))

def ghostFunctions (mod : Veil.Module) : Array Name :=
  mod._derivedDefinitions.valuesArray.filterMap fun d =>
    match d.kind with
    | .ghost false | .theoryGhost false => some (mod.name ++ d.name)
    | _ => none

/-- Expose the field reads of ghost functions in both the goal and its named premises. -/
def unfoldHandProofGhostReads (ghosts : Array Name) : TacticM Unit := withMainContext do
  unless ghosts.isEmpty do
    let usedIn (e : Expr) := ghosts.any (e.getUsedConstants.contains ·)
    if usedIn (← getMainTarget) || (← getLCtx).any (fun decl => usedIn decl.type) then
      let ids := ghosts.map mkIdent
      evalTactic (← `(tactic| (
        __veil_neutralize_decidable_inst at *
        veil_dsimp +$(mkIdent `instances) only
          [$[$ids:ident],*, $(mkIdent ``FieldRepresentation.get):ident,
            $(mkIdent ``canonicalFieldRepresentation):ident, $(mkIdent ``id):ident] at *)))

/-- The whole of `unveil`'s local form and cleanup (`elabVeilHuman`). -/
def localUnveil (tr : Bool) (splitAssumptions : MVarId → MetaM MVarId)
    (normalize : TacticM Unit) : TacticM Unit := do
  if tr then evalTactic (← `(tactic| veil_apply_local_tr))
  else evalTactic (← `(tactic| veil_apply_local_wp))
  liftMetaTactic fun g => return [← splitAssumptions g]
  normalize
  evalTactic (← `(tactic| (
    open Classical in veil_simp +instances only [↓ Veil.letEq_decide_eq_ite, smtSimp] at *
    veil_intro_ho
    try veil_infer_nonempty
    veil_clear
    veil_simp +instances at *)))

/-- Split the main goal, a joint goal (`prove_veil_invariant_goals`), into one goal
per clause, named after it, in order: the `i`-th is the action's (or the
transition's) goal for `c₁ → … → cᵢ` in the post-state, unveiled. The action's
local form is built and cleaned up once, for an abstract postcondition with a
`LocalRProp` instance (`localUnveil`), then instantiated per clause, where only
the post-state's leaves are left to simplify (`leafCleanup`). `splitHinv` names
the pre-state's clauses in that one goal (for `unveil_named`). Without a local
form, each clause's goal is unveiled on its own by `fallback`. The joint goal is
closed from the clauses' goals (`andTriples`, `chainProof`). -/
def jointUnveil (splitHinv : MVarId → TacticM MVarId) (fallback : TacticM Unit)
    (splitAssumptions : MVarId → MetaM MVarId := pure) (normalize : TacticM Unit := pure ()) : TacticM Unit := do
  -- The other goals stay after this one's.
  let rest := (← getUnsolvedGoals).drop 1
  setGoals ((← getUnsolvedGoals).take 1)
  evalTactic (← `(tactic| unhygienic intros))
  let g ← getMainGoal
  let mod ← getCurrentModule (errMsg := m!"a joint goal is proven inside a Veil module")
  let (goals, proof) ← g.withContext do
    let some t := Triple.of? (← instantiateMVars (← g.getType)) | throwError "not a joint goal"
    let some cs ← jointClauses? t.post | throwError "not a joint goal"
    let (ρ, σ) ← sPropTypes t.post
    let ps ← (List.range cs.size).toArray.mapM fun i => chainSProp ρ σ cs[:i + 1]
    let names := cs.map fun c => (c.getAppFn.constName?.getD `clause).componentsRev.head!
    let cls := mod.name ++ localRPropTCName
    let classOf := fun (p : Expr) => mkAppOptM cls ((cs[0]!.getAppArgs.map some) ++ #[some (mkSort 0), some p])
    let insts? ← ps.mapM fun p => do
      try return some (← synthInstance (← classOf p)) catch _ => return none
    -- The generic goal: an abstract postcondition with an instance.
    let generic? : Option (Expr × Array Name) ← if insts?.any (·.isNone) then pure none else
      withLocalDeclD `Post (← inferType t.post) fun post => do
      withLocalDecl `inst .instImplicit (← classOf post) fun inst => do
        let gGen ← mkFreshExprSyntheticOpaqueMVar (t.with post)
        let saved ← saveState
        try
          setGoals [gGen.mvarId!]
          localUnveil t.tr splitAssumptions normalize
          let [gF] ← getUnsolvedGoals | throwError "the local form left other than one goal"
          let gF ← splitHinv gF
          let lctx := (← gF.getDecl).lctx
          let instIdx := (lctx.getFVar! inst).index
          let after := lctx.foldl (init := #[]) fun acc d =>
            if d.index > instIdx && !d.isImplementationDetail then acc.push d.fvarId else acc
          let userNames := after.map fun f => (lctx.get! f).userName
          let (_, gR) ← gF.revert after (preserveOrder := true)
          let fr ← instantiateMVars (← gR.getType)
          withLocalDeclD `h fr fun h => do
            gR.assign h
            let prf ← instantiateMVars gGen
            if prf.hasExprMVar then throwError "the local form left a metavariable"
            return some (← mkLambdaFVars #[post, inst, h] prf, userNames)
        catch ex =>
          trace[veil.debug] "joint goal: no local form: {ex.toMessageData}"
          saved.restore
          return none
    match generic? with
    | some (gen, userNames) =>
      let mut goals := #[]
      let mut proofs := #[]
      for i in [0:cs.size] do
        let inst := insts?[i]!.get!
        let ty ← instantiateForall (← inferType gen) #[ps[i]!, inst]
        let .forallE _ fr _ _ := ty | throwError "unexpected generic goal {ty}"
        let gi ← mkFreshExprSyntheticOpaqueMVar fr (tag := names[i]!)
        proofs := proofs.push (mkApp3 gen ps[i]! inst gi)
        goals := goals.push gi.mvarId!
      let (conjPost, conjProof) ← andTriples t ps proofs
      let chain ← chainProof ρ σ conjPost t.post cs
      return ((goals.map (·, some userNames)), t.weaken conjPost t.post conjProof chain)
    | none =>
      let mut goals := #[]
      let mut proofs := #[]
      for i in [0:cs.size] do
        let gi ← mkFreshExprSyntheticOpaqueMVar (t.with ps[i]!) (tag := names[i]!)
        proofs := proofs.push gi
        goals := goals.push gi.mvarId!
      let (conjPost, conjProof) ← andTriples t ps proofs
      let chain ← chainProof ρ σ conjPost t.post cs
      return ((goals.map (·, none)), t.weaken conjPost t.post conjProof chain)
  g.assign proof
  let mut out := #[]
  for (gi, userNames?) in goals do
    let tag ← gi.getTag
    setGoals [gi]
    match userNames? with
    | some userNames =>
      let (_, gi') ← gi.introN userNames.size userNames.toList
      setGoals [gi']
      leafCleanup
      unless (← getUnsolvedGoals).isEmpty do normalize
    | none =>
      -- Each clause's goal is `c₁ → … → cᵢ`, never a conjunction of clauses: the fallback (`unveil`,
      -- `unveil_named`) takes it as an ordinary goal and cannot come back here.
      if ← jointGoal? gi then throwError "a joint goal's clause goal is itself a joint goal"
      fallback
    for g' in ← getUnsolvedGoals do
      g'.setTag tag
      out := out.push g'
  setGoals (out.toList ++ rest)

/-- `unveil` on a joint goal (`prove_veil_invariant_goals`): `jointUnveil`, with
the pre-state's clauses in `hinv` as `unveil` leaves them. On any other goal,
Veil's `unveil`. -/
@[tactic Veil.veil_unveil]
def elabJointUnveil : Tactic := fun _ => do
  let some g := (← getUnsolvedGoals).head? | throwUnsupportedSyntax
  unless ← jointGoal? g do throwUnsupportedSyntax
  jointUnveil pure (do evalTactic (← `(tactic| unveil)))









/-! ## `derive`

`derive [D] from [S₁, …, Sₖ]`, among the clauses (before `#gen_spec`), records
that clause `D` (an invariant or a safety property, named only: its text is not
touched) follows in a single state from the clauses `Sᵢ` under the model's
assumptions. It carries no proof. At `#gen_spec` (`deriveAfterGenSpec`), once
Veil has stated the VCs:

1. The derivation's own goal, `D_derived : ∀ th st, Assumptions th → S₁ th st →
   … → Sₖ th st → D th st`, joins Veil's VC manager as a goal like any other
   (`implicationVC`): its action is `derive` (`deriveAction`, a keyword, so no
   action's name), its property `D`. Under `prove_on_instantiation` it is stated
   on the instantiation, as every VC is (`Module.proofInstantiateVC`), and its
   automatic attempt proves it with the parameters SMT does not see left
   abstract (`Module.proofInstantiateDischarger`). That attempt is the solver's
   on the local form (`harness_derive_smt`): each clause and the assumptions as
   their simplified cores over the fields, as an action goal's
   (`veil_apply_local_wp`). A hand proof, `@[veil] theorem D_derived …`, is
   attached as to any goal; `unveil_named` starts it from the same local form
   (`deriveUnveil`).
2. For each action and the initializer, `<action>_D_derived : (D_derived's
   statement) → VC(S₁) → … → VC(Sₖ) → VC(D)`, each VC as Veil states it
   (`Module.mkInvariantGoalVC`, in the action's primary form): the triples
   conjoined (`meets_and`), the assumptions added (`meets_assumptions`),
   weakened by the implication (`meets_weaken`).
3. Each VC of `D` gets the derivation's goal and the VCs of the `Sᵢ` of its
   action as dependencies in Veil's VC manager, and is never attempted itself:
   once each is proven it is proven (by the lemma), and once one is not, it
   fails, saying which (`startDerivedWatcher`). `#inveil_gen_theorems` declares
   its theorem from the witness the watcher gives it: the lemma applied to the
   derivation goal's witness and its sources'.

Use `derive [D] from []` when the model's assumptions alone imply `D` in every state.
Derivations form no cycle: `D` is none of its sources, and is derived once. -/

syntax (name := deriveClause) "derive " " [" ident "]" " from " " [" ident,* "]"
  (" by " Lean.Parser.Tactic.tacticSeqIndentGt)? : command

/-- The automatic attempt at a derivation's goal: its local form (`deriveLocal`), then the
solver, as an action goal's (`__veil_solve_wplo`). With a list, from only those of its sources (an
attempt from picked premises, and its replay). -/
syntax (name := harnessDeriveSmt) "harness_derive_smt" (" [" ident,* "]")? : tactic

/-- The action of a derivation's goal (`implicationVC`). `derive` is a keyword, so
no action has this name. -/
def deriveAction : Name := `derive

/-- One derivation, as written. -/
structure Derivation where
  veilModule : Name
  target : Name
  sources : Array Name
  ref : Syntax
  deriving Inhabited

/-- The derivations of the module being elaborated, in order, not yet made at `#gen_spec`. -/
initialize derivationsExt : EnvExtension (Array Derivation) ←
  registerEnvExtension (pure #[]) (asyncMode := .local)

/-- One VC of a derived clause, as wired into the VC manager: its manager and
VC, the derivation's goal there (`impl`), its sources' (primary) VCs there, its
action and clause, and the lemma that derives it. -/
structure DerivedVC where
  managerId : Nat
  vc : Nat
  impl : Nat
  sources : Array (Name × Nat)
  act : Name
  target : Name
  lemmaName : Name
  deriving Inhabited

/-- Every derived VC wired so far. -/
initialize derivedVCs : IO.Ref (Array DerivedVC) ← IO.mkRef #[]

/-- One derivation made at `#gen_spec`: its manager, clauses, goal (`implicationVC`) and where it
is written (`#harness_check` reports it, `harnessSources`). -/
structure MadeDerivation where
  managerId : Nat
  target : Name
  sources : Array Name
  vc : Nat
  ref : Syntax
  deriving Inhabited

/-- Every derivation made so far. -/
initialize madeDerivations : IO.Ref (Array MadeDerivation) ← IO.mkRef #[]

/-- The name of the derivation goal of a derived clause (its VC's, and its theorem's). -/
def derivedImplName (target : Name) : Name := Name.mkSimple s!"{target}_derived"

/-- The name of the lemma deriving `target`'s VC at `act`. -/
def derivedLemmaName (act target : Name) : Name := Name.mkSimple s!"{act}_{target}_derived"

/-- The clauses `target` is derived from, directly or through other derivations. -/
partial def derivedFrom (ds : Array Derivation) (target : Name) (seen : Std.HashSet Name := {}) :
    Std.HashSet Name :=
  match ds.find? (·.target == target) with
  | none => seen
  | some d => d.sources.foldl (init := seen) fun acc s =>
      if acc.contains s then acc else derivedFrom ds s (acc.insert s)

@[command_elab deriveClause]
def elabDeriveClause : CommandElab := fun stx => do
  let targetId : Ident := ⟨stx[2]⟩
  let sourceIds : Array Ident := stx[6].getSepArgs.map (⟨·⟩)
  unless stx[8].isNone do
    throwErrorAt stx[8] "derive takes no proof: the derivation is a goal of its own, derive/{targetId.getId} \
      (theorem {derivedImplName targetId.getId}), which the solver attempts at every check; when it does not \
      prove it, prove it as any goal by hand (export_goal, then try_proof)"
  let mod ← getCurrentModule (errMsg := "derive is used inside a Veil module, among its clauses")
  if mod._specFinalizedAt.isSome then
    throwError "derive goes among the clauses, before #gen_spec"
  let clauses := mod.checkableInvariants.map (·.name)
  for c in #[targetId] ++ sourceIds do
    unless clauses.contains c.getId do
      if mod.trustedInvariants.any (·.name == c.getId) then
        throwErrorAt c "trusted invariant {c.getId} cannot be used in derive because it has no initialization or \
          preservation proof. To use this fact as a source, declare an ordinary invariant with the same formula \
          and name it in derive"
      throwErrorAt c "no invariant or safety clause {c.getId} is declared before this derive"
  let target := targetId.getId
  let sources := sourceIds.map (·.getId)
  if sources.contains target then
    throwErrorAt targetId "derivation cycle: {target} is derived from itself"
  for i in [0:sources.size] do
    if sources[:i].toArray.contains sources[i]! then throwErrorAt sourceIds[i]! "{sources[i]!} is listed twice"
  let ds := (derivationsExt.getState (← getEnv)).filter (·.veilModule == mod.name)
  if ds.any (·.target == target) then
    throwErrorAt targetId "{target} is derived already"
  -- No cycle: no source is derived, through other derivations, from the target.
  for (s, sId) in sources.zip sourceIds do
    if (derivedFrom ds s).contains target then
      throwErrorAt sId "derivation cycle: {s} is derived from {target}"
  modifyEnv fun env => derivationsExt.modifyState env
    (·.push { veilModule := mod.name, target, sources, ref := stx })

/-- The primary VC style of `act`: `tr` for a `transition`. -/
def primaryStyle (act : ProcedureSpecification) : VCStyle :=
  if act.info.isTransition then .tr else .wp

/-- The actions (and the initializer) Veil states VCs for. -/
def actsToCheck (mod : Veil.Module) : Array ProcedureSpecification :=
  mod.procedures.filter fun s => match s.info with
    | .action _ _ | .initializer => true
    | .procedure _ => false

/-- The derivation goal of `d` (see the section's doc), as Veil states a VC before
`prove_on_instantiation`: with every parameter of the module. -/
def implicationVC (mod : Veil.Module) (d : Derivation) : CommandElabM (VCData VCMetadata) := withRef d.ref do
  let dependsOn : Std.HashSet Name := Std.HashSet.ofList ([assembledAssumptionsName, d.target] ++ d.sources.toList)
  let (base, extra) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .theoremLike dependsOn)
  let params ← (base ++ extra).mapM (·.binder)
  let (_, assArgs) ← mod.declarationAllBindersArgs assembledAssumptionsName (.derivedDefinition .assumptionLike dependsOn)
  let th := mkIdent `th; let st := mkIdent `st
  let clauseAt := fun (c : Name) => do
    `(term| (@$(mkIdent c) $(← mod.declarationAllArgs c (.stateAssertion .invariant))* $th $st))
  let mut body ← clauseAt d.target
  for s in d.sources.reverse do
    body ← `(term| $(← clauseAt s) → $body)
  body ← `(term| (@$assembledAssumptions $assArgs* $th) → $body)
  let statement ← `(term| ∀ ($th : $environmentTheory) ($st : $environmentState), $body)
  let md : InductionVCMetadata := {
    kind := .primary, style := .wp, «action» := deriveAction, property := d.target,
    baseParams := base, extraParams := extra, stmtDerivedFrom := dependsOn }
  return { name := derivedImplName d.target, params := params, statement := statement,
           metadata := .induction md }

/-- Add `d`'s goal (`implicationVC`, stated on the instantiation if there is one) to
the VC manager, with its automatic attempt (`harness_derive_smt`); its VC and type. -/
def addImplication (mod : Veil.Module) (d : Derivation) : CommandElabM (Nat × Expr) := withRef d.ref do
  let generic ← implicationVC mod d
  let tac ← mod.proofInstantiateDischarger generic (← `(by harness_derive_smt))
  let vc ← mod.proofInstantiateVC generic
  let ty ← liftTermElabM vc.toVCStatement.type
  let vcId ← Verifier.withVCManager fun ref => do
    let (mgr, vcId) := (← ref.get).addVC vc {} #[]
    let mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm tac deriveAction (nameSuffix := "_SMT"))
    ref.set mgr
    return vcId
  return (vcId, ty)

/-! ### The local form of a derivation's goal -/

/-- The hypothesis of clause `clause` in a hand proof's goal (`unveil_named`). -/
def premiseName (clause : Name) : Name :=
  Name.mkSimple ("h_" ++ "_".intercalate (clause.components.map toString))

/-- The derived clause and the sources of a derivation's goal, `∀ …, ∀ th st, Assumptions th →
S₁ th st → … → Sₖ th st → D th st` (`implicationVC`), by their names in the module; none for any
other goal. -/
def deriveGoal? (ty : Expr) : MetaM (Option (Name × Array Name)) := do
  let some mod := (← Veil.localEnv.get).currentModule | return none
  let names : Array Name := mod.checkableInvariants.map (·.name)
  let clauseOf : Expr → Option Name := fun e => do
    let some c := e.consumeMData.getAppFn.constName? | none
    names.find? (mod.name ++ · == c)
  forallTelescope (← instantiateMVars ty) fun xs body => do
    let some target := clauseOf body | return none
    let mut sources := #[]
    let mut i := xs.size
    while i > 0 do
      let some s := clauseOf (← inferType xs[i - 1]!) | break
      sources := sources.push s
      i := i - 1
    if i < 3 then return none
    let some a := (← inferType xs[i - 1]!).consumeMData.getAppFn.constName? | return none
    unless a == mod.name ++ assembledAssumptionsName do return none
    return some (target, sources.reverse)

/-- `e` (a clause or the assumptions, applied) as its simplified core (`<c>.core_simplified`), and
the proof of `e = core` (`<c>.core_simplified_eq`). -/
def coreOf (e : Expr) : MetaM (Expr × Expr) := do
  let some c := e.consumeMData.getAppFn.constName? | throwError "derive: {e} is no clause"
  let eqC ← mkConstWithLevelParams (c ++ `core_simplified_eq)
  let (mvars, _, eqTy) ← forallMetaTelescope (← inferType eqC)
  let some (_, lhs, rhs) := eqTy.eq? | throwError "derive: {c}.core_simplified_eq is no equation"
  unless ← isDefEq lhs e do throwError "derive: {c}.core_simplified_eq does not state {e}"
  return (← instantiateMVars rhs, ← instantiateMVars (mkAppN eqC mvars))

/-- The local form of a derivation's goal (`deriveGoal?`), as `veil_apply_local_wp` gives an
action's: the assumptions `has` and each source `h_<S>` (`premiseName`) in this state, `D` the
goal, each as its simplified core (`coreOf`) over the fields of the theory and the state, which
are locals (`th.<f>`, `st.<f>`) of the type the cores take them at, the plain one a solver sees
(`node → Bool`, not Veil's representation of it); `th` and `st` are gone. -/
def deriveLocal (g : MVarId) : MetaM MVarId := do
  let some mod := (← Veil.localEnv.get).currentModule | throwError "derive: not inside a Veil module"
  let some (target, sources) ← deriveGoal? (← g.getType) | throwError "derive: not a derivation's goal"
  let n := (← instantiateMVars (← g.getType)).getForallArity
  let (xs, g) ← g.introNP n
  let k := sources.size
  let (th, st) := (xs[n - k - 3]!, xs[n - k - 2]!)
  let mut g := g
  -- The assumptions and the sources, named, then as their cores.
  let names := #[`has] ++ sources.map premiseName
  for i in [0:k + 1] do
    g ← g.rename xs[n - k - 1 + i]! names[i]!
  for name in names do
    g ← g.withContext do
      let some decl := (← getLCtx).findFromUserName? name | throwError "derive: lost {name}"
      let (core, pf) ← coreOf (← instantiateMVars decl.type)
      return (← g.replaceLocalDecl decl.fvarId core pf).mvarId
  let (goalCore, goalPf) ← g.withContext do coreOf (← instantiateMVars (← g.getType))
  g ← g.replaceTargetEq goalCore goalPf
  g.withContext do
    -- The fields: the core's arguments that read the theory or the state, with the type the core
    -- takes each at, and named after the module's components in order.
    let fn := goalCore.getAppFn
    let args := goalCore.getAppArgs
    let mut fields : Array (Expr × Expr × Name) := #[]
    let mut ti := 0
    let mut si := 0
    for i in [0:args.size] do
      let a := args[i]!
      let (onTh, onSt) := (a.containsFVar th, a.containsFVar st)
      unless onTh || onSt do continue
      let fnTy ← whnfR (← instantiateForall (← inferType fn) args[:i])
      let .forallE _ dom _ _ := fnTy | throwError "derive: the core of {target} takes no argument {i}"
      let name := if onSt then
          (mod.mutableComponents[si]?.map (`st ++ ·.name)).getD (Name.mkSimple s!"st_{si}")
        else (mod.immutableComponents[ti]?.map (`th ++ ·.name)).getD (Name.mkSimple s!"th_{ti}")
      if onSt then si := si + 1 else ti := ti + 1
      fields := fields.push (a, dom, name)
    let hyps ← names.mapM fun name => do
      let some decl := (← getLCtx).findFromUserName? name | throwError "derive: lost {name}"
      return decl.fvarId
    let (_, g1) ← g.revert hyps (preserveOrder := true)
    let (fvs, g2) ← g1.generalize (fields.map fun (e, _, name) => { expr := e, xName? := some name })
    let mut g3 := g2
    for (fv, (_, dom, _)) in fvs.zip fields do
      g3 ← g3.replaceLocalDeclDefEq fv dom
    let (_, g4) ← g3.introNP hyps.size
    let g5 ← (← g4.tryClear st).tryClear th
    -- The cores unfolded: what they say of the fields.
    g5.withContext do
      let cores := (#[target] ++ sources).map (mod.name ++ · ++ `core_simplified)
        |>.push (mod.name ++ assembledAssumptionsName ++ `core_simplified)
      let unfold := fun (e : Expr) => do
        Core.betaReduce (← deltaExpand (← instantiateMVars e) cores.contains)
      let mut g6 := g5
      for name in names do
        let some decl := (← getLCtx).findFromUserName? name | continue
        g6 ← g6.replaceLocalDeclDefEq decl.fvarId (← unfold decl.type)
      g6.replaceTargetDefEq (← unfold (← g6.getType))

/-- The cleanup Veil's local form gets after its bridge (`veil_apply_local_wp`). -/
def deriveCleanup : TacticM Unit := do
  evalTactic (← `(tactic| (
    try veil_dsimp +instances only [nextSimp] at *
    try veil_dsimp +instances only [↓ reduceStateLabelDomainCodomainDsimproc] at *)))

/-- A derivation's goal in its local form (`deriveLocal`), with only the sources in `kept` (when
given): `what` names the tactic in the error for a name that is no source. -/
def deriveLocalKeeping (what : String) (kept? : Option (Array Name)) : TacticM Unit := do
  let some (target, sources) ← withMainContext do deriveGoal? (← getMainTarget) | throwError "not a derivation's goal"
  if let some kept := kept? then
    for name in kept do
      unless sources.contains name do
        throwError "{what}: {name} is not a source of the derivation of {target}; its sources are {sources.toList}"
  liftMetaTactic fun g => return [← deriveLocal g]
  if let some kept := kept? then
    for name in sources do
      unless kept.contains name do
        evalTactic (← `(tactic| clear $(mkIdent (premiseName name)):ident))

@[tactic harnessDeriveSmt]
def elabHarnessDeriveSmt : Tactic := fun stx => do
  deriveLocalKeeping "harness_derive_smt"
    (if stx[1].isNone then none else some (stx[1][1].getSepArgs.map (·.getId)))
  deriveCleanup
  evalTactic (← `(tactic| (
    open Classical in veil_simp +instances only [smtSimp] at *
    veil_intro_ho
    veil_fol !
    veil_solve)))

/-- `unveil_named` on a derivation's goal: its local form (`deriveLocal`), with only the
sources in `kept` (when given), then `unveil`'s cleanup. -/
def deriveUnveil (kept? : Option (Array Name)) (splitAssumptions : MVarId → MetaM MVarId)
    (normalize : TacticM Unit) : TacticM Unit := do
  deriveLocalKeeping "unveil_named" kept?
  liftMetaTactic fun g => return [← splitAssumptions g]
  deriveCleanup
  normalize
  evalTactic (← `(tactic| (
    open Classical in veil_simp +instances only [↓ Veil.letEq_decide_eq_ite, smtSimp] at *
    veil_intro_ho
    try veil_infer_nonempty
    veil_clear
    veil_simp +instances at *)))

/-! ### The derived VCs -/

/-- Declare the lemma deriving `d.target`'s VC at `act` from the derivation's goal (of
type `implTy`, `addImplication`) and its sources' VCs there (`derivedLemmaName`); its name. -/
def deriveLemma (mod : Veil.Module) (d : Derivation) (implTy : Expr) (act : ProcedureSpecification) :
    CommandElabM Name := withRef d.ref do
  let style := primaryStyle act
  let vcOf := fun (c : Name) => do
    let vc ← mod.mkInvariantGoalVC (mkIdent act.name) (mkIdent c) style
    liftTermElabM vc.toVCStatement.type
  let targetTy ← vcOf d.target
  let sourceTys ← d.sources.mapM vcOf
  let name := (← getCurrNamespace) ++ derivedLemmaName act.name d.target
  liftTermElabM do
    let hyps := #[(`himpl, implTy)] ++ sourceTys.zipIdx.map fun (ty, i) => (Name.mkSimple s!"h{i}", ty)
    let value ← withLocalDeclsDND hyps fun all => do
      let himpl := all[0]!
      let hs := all[1:].toArray
      let proof ← forallTelescope targetTy fun xs body => do
        let some t := Triple.of? body | throwError "derive: not a VC: {body}"
        let mut posts := #[]
        let mut proofs := #[]
        for h in hs do
          let hx := mkAppN h xs
          let some ts := Triple.of? (← instantiateMVars (← inferType hx))
            | throwError "derive: a source's VC has other parameters than {d.target}'s"
          posts := posts.push ts.post; proofs := proofs.push hx
        let (conj, conjProof) ← andTriples t posts proofs
        let (ρ, σ) ← sPropTypes t.post
        let withAssu ← mkSProp ρ σ fun th st => return mkAnd (mkApp t.assu th) (mkApp2 conj th st)
        let assuProof := t.assumptions conj conjProof
        -- `∀ th st, assu th ∧ (S₁ th st ∧ …) → D th st`, by the derivation's goal.
        let hpq ← withLocalDeclD `th ρ fun th => withLocalDeclD `st σ fun st => do
          let parts := posts.map (mkApp2 · th st)
          let conjTy := mkAndN parts.toList
          withLocalDeclD `h (mkAnd (mkApp t.assu th) conjTy) fun h => do
            let hAssu := mkApp3 (mkConst ``And.left) (mkApp t.assu th) conjTy h
            let hConj := mkApp3 (mkConst ``And.right) (mkApp t.assu th) conjTy h
            let (args, _, concl) ← forallMetaTelescope (← inferType himpl)
            unless ← isDefEq concl (mkApp2 t.post th st) do
              throwError "derive: the derivation's goal does not conclude {mkApp2 t.post th st}"
            -- `args`: the parameters, `th`, `st`, the assumptions and each source.
            let hs := args[args.size - posts.size - 1:].toArray
            unless ← isDefEq hs[0]! hAssu do throwError "derive: the assumptions do not match"
            for i in [0:posts.size] do
              unless ← isDefEq hs[i + 1]! (conjunct parts hConj i) do
                throwError "derive: the source {d.sources[i]!} does not match"
            let pf ← instantiateMVars (mkAppN himpl args)
            if pf.hasExprMVar then throwError "derive: the derivation goal's parameters are not determined"
            mkLambdaFVars #[th, st, h] pf
        mkLambdaFVars xs (t.weaken withAssu t.post assuProof hpq)
      mkLambdaFVars all proof
    let ty := (#[implTy] ++ sourceTys).foldr (init := targetTy) fun s acc => mkForall `_ .default s acc
    addDecl (Declaration.thmDecl (mkTheoremValEx name [] ty (← instantiateMVars value) []))
  return name

/-- The VCs of `mgr` that are another's alternative. -/
def alternativeIds (mgr : VCManager VCMetadata SmtResult) : Std.HashSet Nat :=
  mgr.alternativeVCs.fold (init := ∅) fun acc _ alts => alts.foldl (·.insert ·) acc

/-- The primary VC of `act` and `clause` in `mgr`. -/
def findPrimaryVC (mgr : VCManager VCMetadata SmtResult) (act clause : Name) : Option Nat :=
  let alternatives := alternativeIds mgr
  mgr.nodes.toArray.findSome? fun (vcId, vc) =>
    match vc.metadata with
    | .induction i =>
      if i.action == act && i.property == clause && !alternatives.contains vcId then some vcId else none
    | _ => none

/-- `mgr` without the VC `vcId`, which has not started (as `removeVC` in `VeilHarness`). -/
def dropVC (mgr : VCManager VCMetadata SmtResult) (vcId : Nat) : VCManager VCMetadata SmtResult := Id.run do
  let mut downstream := mgr.downstream.erase vcId
  for parent in mgr.upstream[vcId]?.getD {} do
    if let some dependents := downstream[parent]? then
      downstream := downstream.insert parent (dependents.erase vcId)
  return { mgr with
    nodes := mgr.nodes.erase vcId
    upstream := mgr.upstream.erase vcId
    inDegree := mgr.inDegree.erase vcId
    downstream := downstream
    dormantVCs := mgr.dormantVCs.erase vcId
    enabledVCs := mgr.enabledVCs.erase vcId }

/-- What a derived VC's own discharger fails with, if anything starts it (`wireDerived`). -/
def derivedPlaceholder (target act : Name) : String :=
  s!"{target} at {act} is derived (derive): it is proven only through its sources"

/-- The name part of the one discharger of a derived VC. -/
def derivedSuffix : String := "_derived"

/-- Whether `vc` is a derived clause's VC (`wireDerived`). -/
def isDerivedVC (vc : VerificationCondition VCMetadata SmtResult) : Bool :=
  vc.dischargers.any (·.id.name.toString.endsWith derivedSuffix)

/-- Make `d.target`'s VC at `act` a derived one in the VC manager: dependent on
the derivation's goal (`impl`) and its sources' VCs there, without its
alternative, and with one discharger that never starts (its in-degree stays
above its dependencies' count) and whose result `startDerivedWatcher` gives. -/
def wireDerived (d : Derivation) (act : Name) (lemmaName : Name) (impl : Nat) : CommandElabM Unit := do
  Verifier.withVCManager fun ref => do
    let mut mgr ← ref.get
    let some vcId := findPrimaryVC mgr act d.target
      | throwError "derive: Veil stated no VC of {d.target} for {act}"
    let mut sources := #[]
    for s in d.sources do
      let some sId := findPrimaryVC mgr act s | throwError "derive: Veil stated no VC of {s} for {act}"
      sources := sources.push (s, sId)
    for alt in mgr.alternativeVCs[vcId]?.getD #[] do
      mgr := dropVC mgr alt
    mgr := { mgr with alternativeVCs := mgr.alternativeVCs.erase vcId }
    let some vc := mgr.nodes[vcId]? | throwError "derive: lost VC {vcId}"
    mgr := { mgr with nodes := mgr.nodes.insert vcId { vc with dischargers := #[] } }
    -- Never proves: started by any path, it fails; only the watcher gives the VC its result.
    let term ← `(term| by fail $(Syntax.mkStrLit (derivedPlaceholder d.target act)))
    mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm term act (nameSuffix := derivedSuffix))
    let upstream := #[impl] ++ sources.map (·.2)
    let mut downstream := mgr.downstream
    for u in upstream do
      downstream := downstream.insert u ((downstream[u]?.getD {}).insert vcId)
    mgr := { mgr with
      upstream := mgr.upstream.insert vcId (Std.HashSet.ofList upstream.toList)
      -- One more than its dependencies: the manager never starts it.
      inDegree := mgr.inDegree.insert vcId (upstream.size + 1)
      downstream := downstream }
    ref.set mgr
    derivedVCs.modify (·.push { managerId := mgr._managerId, vc := vcId, impl, sources, act,
                                target := d.target, lemmaName })

/-- After `#gen_spec`: make the module's derivations (see the section's doc). -/
def deriveAfterGenSpec (stx : Syntax) : CommandElabM Unit := do
  let mod ← getCurrentModule
  let ds := (derivationsExt.getState (← getEnv)).filter (·.veilModule == mod.name)
  if ds.isEmpty then return
  modifyEnv fun env => derivationsExt.modifyState env (·.filter (·.veilModule != mod.name))
  let mod ← mod.ensureVerificationSpec stx
  -- The cores the local form of a derivation's goal takes (`deriveLocal`), made once, here.
  liftTermElabM do
    for d in ds do
      for c in #[d.target] ++ d.sources do
        unless (← getEnv).contains (mod.name ++ c ++ `core_simplified) do
          mod.simplifyLocalRPropCore c
  for d in ds do
    let some (impl, implTy) ← (try some <$> addImplication mod d
      catch ex => do logErrorAt d.ref ex.toMessageData; pure none) | continue
    let managerId := (← Verifier.readVCManager)._managerId
    madeDerivations.modify (·.push { managerId, target := d.target, sources := d.sources, vc := impl, ref := d.ref })
    for act in actsToCheck mod do
      let lemmaName ← deriveLemma mod d implTy act
      wireDerived d act.name lemmaName impl

register_option harness.goalStatementsOnly : Bool := {
  defValue := false
  descr := "Prepare the specification for exporting selected goal statements"
}

/-- `#gen_spec`, then the module's derivations (`deriveAfterGenSpec`). -/
@[command_elab Veil.genSpec]
def elabGenSpecDerive : CommandElab := fun stx => do
  if harness.goalStatementsOnly.get (← getOptions) then
    -- The conjunction's local simplification is needed by the solver tactics.
    -- Its definition and parameters, which the theorem statements use, are the same.
    let mod ← getCurrentModule
    unless mod.isStateDefined do throwError "goal statements require an already generated state"
    localEnv.modifyModule fun _ => { mod with _useLocalRPropTC := false }
    try Veil.elabGenSpec stx
    finally
      let finalized ← getCurrentModule
      localEnv.modifyModule fun _ => { finalized with _useLocalRPropTC := mod._useLocalRPropTC }
  else
    Veil.elabGenSpec stx
    deriveAfterGenSpec stx

/-- What became of a source goal in `mgr` (a reader's view, with the attached
proofs): proven by its own (primary) VC, which the derivation lemma takes; else,
once that is decided, why it cannot be used: proven only by its alternative VC
(the other form, wp or tr, which the lemma does not take, nor
`#inveil_gen_theorems`), or not proven, with its status; else not decided yet. -/
def sourceStatus (mgr : VCManager VCMetadata SmtResult) (vcId : Nat) : Option (Except String Unit) := Id.run do
  if (mgr.nodes[vcId]?.bind (·.successful)).isSome then return some (.ok ())
  let alternatives := mgr.alternativeVCs[vcId]?.getD #[]
  if alternatives.any (fun v => (mgr.nodes[v]?.bind (·.successful)).isSome) then
    return some (.error "proven only in its other form (its alternative VC), which a derivation does not use")
  let decided := fun (v : Nat) => mgr._doneWith.contains v || mgr.dormantVCs.contains v || !mgr.nodes.contains v
  if (#[vcId] ++ alternatives).all decided then
    return some (.error s!"not proven ({(mgr._doneWith[vcId]?.map (·.kindString)).getD "not run"})")
  return none

/-- Give each derived VC of the current manager its result once its sources are
decided, reading the manager as a check command's view sees it (with the
attached proofs it sees): proven once every source is, failed once one is not.
Runs in the background until each has its result, or the manager is replaced. -/
def startDerivedWatcher : CommandElabM Unit := do
  let read ← Verifier.captureVCManager
  let owner ← Verifier.getVCManagerOwner
  -- Through the frontend: a manager whose work has drained leaves the pool, and a
  -- result published on the shared channel would be lost then.
  let publish := fun (d : Discharger SmtResult) (res : DischargerResult SmtResult) => do
    d.resultPromise.resolve res
    Verifier.applyFrontendRequest owner (.dischargerResult d.id res)
  let first ← liftM read
  let mine := (← derivedVCs.get).filter (·.managerId == first._managerId)
  if mine.isEmpty then return
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      let mgr ← liftM read
      if mgr._managerId != first._managerId then break
      let mut pending := false
      for d in mine do
        if mgr._doneWith.contains d.vc then continue
        let some vc := mgr.nodes[d.vc]? | continue
        let some disch := vc.dischargers.find? (·.id.name.toString.endsWith derivedSuffix) | continue
        if ← IO.hasFinished disch.resultPromise.result? then
          pending := true
          continue
        -- The derivation's goal first, then the sources, each with what it is called in a failure.
        let deps := #[(s!"derivation goal derive/{d.target}", d.impl)] ++
          d.sources.map fun (s, sId) => (s!"source {s} at {d.act}", sId)
        let statuses := deps.map fun (what, vcId) => (what, sourceStatus mgr vcId)
        if let some (what, some (Except.error why)) := statuses.find? fun (_, st) => st matches some (Except.error _) then
          let text := s!"{d.target} at {d.act} is derived (derive), and its {what} is {why}"
          let ex := Exception.error .missing (MessageData.ofFormat text)
          publish disch (.error #[(ex, Json.str text)] 0)
        else if statuses.all fun (_, st) => st matches some (Except.ok _) then
          -- The lemma applied to the derivation goal's witness and the sources', each its own VC's.
          let witnesses := deps.filterMap fun (_, vcId) => (mgr.provenWitness? vcId).map (·.2)
          let witness := mkAppN (mkConst d.lemmaName) witnesses
          publish disch (.proven (some witness) none 0)
        else pending := true
      unless pending do break
      IO.sleep 100
  return

/-- `#check_invariants`, with the derived VCs' results (`startDerivedWatcher`). -/
@[command_elab Veil.checkInvariants]
def elabCheckInvariantsDerive : CommandElab := fun stx => do
  if (← derivedVCs.get).isEmpty then throwUnsupportedSyntax
  startDerivedWatcher
  Veil.elabCheckInvariants stx

/-- `#check_action`, with the derived VCs' results (`startDerivedWatcher`), and the
derivations' goals started: the action's derived goals stand on them. -/
@[command_elab Veil.checkAction]
def elabCheckActionDerive : CommandElab := fun stx => do
  if (← derivedVCs.get).isEmpty then throwUnsupportedSyntax
  Verifier.startFiltered fun m => match m with
    | .induction i => i.action == deriveAction
    | _ => false
  startDerivedWatcher
  Veil.elabCheckAction stx

end InVeil
