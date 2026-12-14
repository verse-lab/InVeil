import Smgmt.Core
import Lean.Util.Path
import Std.Async.System

-- Both chain proofs and invariant checks run smgmt. For standalone Lake builds,
-- give it the executable unpacked by the cvc5 dependency before any tactics run.
initialize do
  if (← IO.getEnv "SMT_CVC5_PATH").isSome then return
  -- Lake exposes <package>/.lake/build/lib/lean on LEAN_PATH during builds.
  let some lib ← (← Lean.searchPathRef.get).findM? (fun dir => (dir / "cvc5.olean").pathExists)
    | return
  let pkg ← IO.FS.realPath (lib / ".." / ".." / ".." / "..")
  -- Match the archive name in lean-cvc5's lakefile.
  let os := if System.Platform.isWindows then "Win64" else if System.Platform.isOSX then "macOS" else "Linux"
  let arch := if System.Platform.target.startsWith "x86_64" then "x86_64" else "arm64"
  let exe := if System.Platform.isWindows then "cvc5.exe" else "cvc5"
  let path := pkg / s!"cvc5-{os}-{arch}-static" / "bin" / exe
  Std.Async.System.setEnvVar "SMT_CVC5_PATH" path.toString
