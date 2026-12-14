import Lake

open Lake DSL
open System

package InVeil where
  -- Also used by `lake lean` and `lake setup-file` for standalone proof and sketch files.
  leanOptions := #[⟨`weak.veil.smt.finiteModelFind, false⟩, ⟨`weak.veil.smt.monoFallback, true⟩]

require veil from git "https://github.com/verse-lab/veil.git" @ "inveil"

-- The SMT fallback for refinement-chain leaves, from smgmt's Lean v4.35 branch.
require smgmt from git "https://github.com/verse-lab/smgmt.git" @ "lean-v4.35.0"

-- Invariant checks, refinement steps and chain certificates share a fixed
-- set of Mathlib modules (`lemma_library.MATHLIB_IMPORTS`). Mathlib's
-- dependencies are the revisions Veil already pins.
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

-- Structured, headless snapshots of Veil's VC manager (`#harness_check`),
-- spliced into `check-invariants --progress-file` and proof audits.
lean_lib VeilHarness

-- The refinement chain (`docs/design/refinement-chain.md`): the composition theorems
-- (`VeilChain.Compose`, plain Lean) and the bridge from a Veil module to them.
lean_lib VeilChain

/-- Forwards from the C23 entry points of glibc >= 2.38 (`__isoc23_strtol`, ...),
which cvc5's prebuilt static libraries call, to the classic ones: native
refinement checkers link those libraries against the Lean toolchain's sysroot,
whose libc predates them. Compiled with the toolchain's C compiler and flags. -/
target glibcC23Shim pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "VeilRefinement" / "native" / "glibc_c23.c"
  buildLeanO (pkg.buildDir / "native" / "glibc_c23.o") src #[] #["-O2", "-fPIC"]

-- Finite and symbolic refinement checks between two Veil models; it uses only
-- Veil's public API, so Veil itself stays unmodified. A native checker
-- (`VeilRefinement.Native`) links this library's link objects: on Linux, the
-- glibc shim. The rely–guarantee modules are not imported by the root (checks
-- that use them import them directly) but are built with it, as is the TLA+
-- standard-module library (`VeilRefinement.TLA`): agent turns cannot
-- write `.lake/build`, so a module setup leaves unbuilt is unusable there.
lean_lib VeilRefinement where
  moreLinkObjs := if System.Platform.isWindows || System.Platform.isOSX then #[] else #[glibcC23Shim]
  globs := #[.one `VeilRefinement, .submodules `VeilRefinement.RelyGuarantee, .one `VeilRefinement.TLA, .one `VeilRefinement.TLA.FinSet, .one `VeilRefinement.TLA.FinSetOfTSet, .one `VeilRefinement.TLA.FinSetMembers, .one `VeilRefinement.TLA.FinMap]

/-- Veil's native builder with additional, authenticated module objects emitted
by InVeil's content-addressed cache. Keep its ordinary Lake dependencies and
artifact validation aligned with veilModelCheckBuild in the pinned Veil. -/
script inveilRefinementBuild args do
  let [sourceFile, buildDir] := args
    | throw <| IO.userError "usage: lake script run veilModelCheckBuild <source.lean> <build-directory>"
  let buildDir : FilePath := buildDir
  let ws ← getWorkspace
  let lean ← getLeanInstall
  let imports ← IO.ofExcept <| (← IO.FS.readFile (buildDir / "imports.json"))
    |> Lean.Json.parse |>.bind (Lean.fromJson? (α := Array Lean.Name))
  let cached ← IO.ofExcept <| (← IO.FS.readFile (buildDir / "cached-modules.json"))
    |> Lean.Json.parse |>.bind (Lean.fromJson? (α := Array (String × String)))
  let sourceMod? := ws.findModuleBySrc? (FilePath.mk sourceFile |>.normalize)
  let pkg := sourceMod?.map (·.pkg) |>.getD ws.root
  let leanConfig : LeanConfig := sourceMod?.map (·.lib.config.toLeanConfig) |>.getD default
  let exeConfig : LeanExeConfig `ModelCheckerMain := {
    toLeanConfig := { leanConfig with buildType := .relWithDebInfo }
  }
  let exe : LeanExe := ⟨pkg, `ModelCheckerMain, exeConfig⟩
  let mut mods := #[]
  for name in imports do
    if cached.any (fun item => item.1 == name.toString) then continue
    if let some mod := ws.findModule? name then
      mods := mods.push mod
    else unless ← (Lean.modToFilePath lean.leanLibDir name "olean").pathExists do
      throw <| IO.userError s!"cannot find a Lake module or toolchain library for '{name}'"
  let mut libs := mods.foldl (fun acc mod => acc.insert mod.lib) OrdHashSet.empty
  if let some mod := sourceMod? then
    libs := libs.insert mod.lib
  let _ ← ws.runBuild <| withRegisterJob s!"model-check:{buildDir.fileName.getD "ModelCheckerMain"}" do
    -- The emitted C uses an already elaborated environment. Re-elaborating an import
    -- here could change its definitions or run a nested check under our build lock.
    -- Fetch and await Lean artifacts without rebuilding, in the same job store used
    -- below, so native facets reuse these checked jobs rather than scheduling them again.
    let importTraces ← mods.mapM fun mod =>
      return (← (IO.FS.readFile mod.traceFile).toBaseIO).toOption
    for (mod, previousTrace) in mods.zip importTraces do
      let checked ← withTheReader BuildContext (fun ctx => { ctx with noBuild := true })
        mod.leanArts.fetch
      unless (← checked.wait?).isSome do
        error s!"Imported Lean artifacts for '{mod.name}' need rebuilding. Run `lake build +{mod.name}` \
          in this workspace, then reload the importing file before compiling this check."
      -- `noBuild` may still restore cached artifacts. Do not link a different imported
      -- version into C emitted before that restoration.
      unless (← (IO.FS.readFile mod.traceFile).toBaseIO).toOption == previousTrace do
        error s!"Imported Lean artifacts for '{mod.name}' changed during validation. \
          Reload the importing file before compiling this check."
    let c ← inputTextFile (buildDir / "ModelCheckerMain.c")
    -- Lake v4.35 dropped the include-dir argument of `buildLeanO`; the internal variant
    -- falls back to the toolchain's include directory, as `Module.leanIncludeDir?` did.
    let obj ← Internal.buildLeanO (buildDir / "ModelCheckerMain.o") c
      exe.root.weakLeancArgs exe.root.leancArgs
    let mut objs := #[obj]
    for (name, file) in cached do
      if imports.any (fun imported => imported.toString == name) then
        objs := objs.push (← inputBinFile (FilePath.mk file))
    let mut dynlibs := #[]
    -- Mirrors the link-input collection in `LeanExe.recBuildExe`, which cannot be reused
    -- directly: it builds the root module's object from the root's `.lean` source and reads
    -- the root's imports from that source, whereas here the root is C emitted from the
    -- elaborator's environment and the imports come from `imports.json`. It also links into
    -- the package's shared `binDir`, where concurrent checks would overwrite each other.
    -- Lake does not expose the collection on its own, so keep this in sync with
    -- `recBuildExe` when updating the toolchain.
    for mod in mods do
      for facet in mod.nativeFacets exe.supportInterpreter do
        objs := objs.push (← facet.fetch mod)
    for lib in libs.toArray do
      for obj in lib.moreLinkObjs do
        objs := objs.push (← obj.fetchIn lib.pkg)
      for dynlib in lib.moreLinkLibs do
        dynlibs := dynlibs.push (← dynlib.fetchIn lib.pkg)
    -- Compile-time packages (in particular the SMT solver) are not native dependencies.
    let nativePkgs := libs.toArray.foldl (fun acc lib => acc.insert lib.pkg) OrdHashSet.empty
    for dep in nativePkgs.toArray do
      for lib in dep.externLibs do
        objs := objs.push (← lib.static.fetch)
    -- Library link inputs include package inputs, so different libraries can resolve
    -- to the same object. Collect first to retain every dependency's build trace.
    (Job.collectArray objs).bindM (sync := true) fun paths => do
      let mut seen : Std.HashSet FilePath := {}
      let mut unique := #[]
      for path in paths do
        let canonical ← IO.FS.realPath path
        unless seen.contains canonical do
          seen := seen.insert canonical
          unique := unique.push (Job.pure path)
      buildLeanExe (buildDir / exe.fileName) unique dynlibs
        exe.weakLinkArgs exe.linkArgs exe.sharedLean
  return 0

lean_lib ShrinkVCPremises where
  srcDir := "src/inveil/lean"

-- Exported runs use Proofs.*. Published proofs live alongside their experiment.
lean_lib Proofs where
  globs := #[.submodules `Proofs]

lean_lib PublishedProofs where
  -- smgmt reads these limits directly, in milliseconds except for timeout.
  leanOptions := if (get_config? replay) != some "true" then #[] else #[
    ⟨`weak.inveil.replay, true⟩,
    ⟨`weak.harness.timeLimitMargin, (20 : Nat)⟩,
    ⟨`weak.smt.timeout, (20 : Nat)⟩,
    ⟨`weak.smt.fastTimeout, (600 : Nat)⟩,
    ⟨`weak.smt.reconstructTimeout, (20000 : Nat)⟩,
    ⟨`weak.smt.proofStepTimeout, (4000 : Nat)⟩,
    ⟨`weak.smt.wholeReplayWindow, (4000 : Nat)⟩,
    ⟨`weak.smt.wholeSolverWindow, (2000 : Nat)⟩,
    ⟨`weak.smt.specReplayWindow, (2000 : Nat)⟩]
  globs := #[
    .submodules `results.«TLAPS-Bench».proofs,
    .submodules `results.ablation.abstraction.proofs,
    .submodules `results.ablation.«given-invariant».proofs,
    .submodules `results.ablation.«ltl-library».proofs,
    .submodules `results.ablation.«premise-selection».proofs,
    .submodules `results.bft.proofs]
