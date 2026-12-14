import BufferedRandomAccessFile

open Lean Elab Command Veil Veil.ModelChecker.Refinement
open BufferedRandomAccessFileConcrete BufferedFileGoals
open scoped BufferedRandomAccessFileConcrete

set_option refinement.requireExact true
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

run_cmd do
  let some model := findExportedModule? (← getEnv) `BufferedRandomAccessFileConcrete
    | throwError "BufferedRandomAccessFile must be compiled with Support.lean"
  declareModelInstance model `BufferedRandomAccessFileConcrete.Checked
    (← `(term| { symbol := FileSymbol, arr := FileArray }))
    (← `(term| { configuredTheory with }))

namespace BufferedFileGoalCheck

open BufferedRandomAccessFileConcrete.Checked (toView)

local instance : DecidableEq BufferedRandomAccessFileConcrete.Checked.State :=
  BufferedRandomAccessFileConcrete.Checked.stateDecEq
local instance : BEq BufferedRandomAccessFileConcrete.Checked.State :=
  ⟨fun a b => decide (a = b)⟩
local instance : Hashable BufferedRandomAccessFileConcrete.Checked.State :=
  BufferedRandomAccessFileConcrete.Checked.stateHash

local instance (th : ConfiguredTheory) (s t : BufferState FileSymbol FileArray) :
    Decidable (sameState th s t) := by unfold sameState; infer_instance

local instance (th : ConfiguredTheory) (s t : AbstractFile FileArray) (n : Int) :
    Decidable (abstractSetLength th s t n) := by
  unfold abstractSetLength isOffset
  split <;> infer_instance

local instance (th : ConfiguredTheory) (s t : BufferState FileSymbol FileArray) (n : Int) :
    Decidable (seek th s t n) := by
  unfold seek
  split <;> infer_instance

local instance (th : ConfiguredTheory) (s t : BufferState FileSymbol FileArray)
    (data : FileArray) : Decidable (requestedRead th s t data) := by
  unfold requestedRead BufferedFileGoals.inv2
  infer_instance

local instance (th : ConfiguredTheory) (s t : BufferState FileSymbol FileArray)
    (data : FileArray) : Decidable (requestedWrite th s t data) := by
  unfold requestedWrite BufferedFileGoals.inv2
  infer_instance

local instance (th : ConfiguredTheory) (s t : AbstractFile FileArray) (pos : Int) :
    Decidable (abstractSeek th s t pos) := by
  unfold abstractSeek isOffset
  infer_instance

local instance (s t : AbstractFile FileArray) (data : FileArray) :
    Decidable (abstractRead s t data) := by
  unfold abstractRead
  infer_instance

local instance (th : ConfiguredTheory) (s t : AbstractFile FileArray) (data : FileArray) :
    Decidable (abstractWrite th s t data) := by
  unfold abstractWrite
  infer_instance

local instance (s t : AbstractFile FileArray) : Decidable (abstractSame s t) := by
  unfold abstractSame
  infer_instance

local instance (th : ConfiguredTheory) (s : BufferState FileSymbol FileArray) :
    Decidable (BufferedFileGoals.inv2 th s) := by
  unfold BufferedFileGoals.inv2
  infer_instance

private def asBuffer (s : BufferedRandomAccessFileConcrete.Checked.State) :
    BufferState FileSymbol FileArray :=
  let view := toView s
  { dirty := view.dirty, length := view.length, curr := view.curr, lo := view.lo,
    buff := view.buff, diskPos := view.diskPos,
    fileContent := view.fileContent, filePointer := view.filePointer }

private def ensure (goal : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError s!"BRAF finite check failed: {goal}")

/-- Check the translated trace properties via their initial, enabledness and
    step judgments on the complete executable graph. Data candidates range
    over all words of every allowed length. Unused positions do not affect
    array equality or any action predicate. -/
def check : IO Unit := do
  let model := BufferedRandomAccessFileConcrete.Checked.model
  let th := configuredTheory
  let offsets := indices 0 th.maxOffset
  let data := (indices 1 th.maxOffset).flatMap (TLA.arraysOfLength (α := FileSymbol))
  let mut pending := model.system.initStates
  for initial in pending do
    let abs := project th (asBuffer initial)
    ensure "Safety initial state" (decide (abs.contents.size = 0 ∧ abs.pointer = 0))
  let mut seen : Std.HashSet BufferedRandomAccessFileConcrete.Checked.State := {}
  let mut transitions := 0
  repeat
    let state :: rest := pending | break
    pending := rest
    if seen.contains state then continue
    seen := seen.insert state
    let pre := asBuffer state
    let absPre := project th pre
    let edges := (model.system.tr model.th state).successes
    if pre.dirty then
      ensure "FlushBufferPossibleWhenDirty" (edges.any fun (label, _) =>
        match label with | .FlushBuffer => true | _ => false)
    else
      ensure "SeekCurrPossibleWhenNotDirty" (edges.any fun (label, target) =>
        match label with | .Seek => decide (seek th pre (asBuffer target) pre.curr) | _ => false)
    for (label, next) in edges do
      pending := next :: pending
      transitions := transitions + 1
      if decide (sameState th pre (asBuffer next)) then continue
      let post := asBuffer next
      let absPost := project th post
      ensure "Safety step" (decide (abstractSame absPre absPost) ||
        offsets.any (fun pos => decide (abstractSeek th absPre absPost pos ∨ abstractSetLength th absPre absPost pos)) ||
        data.any (fun word => decide (abstractWrite th absPre absPost word ∨ abstractRead absPre absPost word)))
      for pos in offsets do
        if seek th pre post pos then
          ensure "SeekCorrect" (decide (abstractSeek th absPre absPost pos))
          ensure "SeekEstablishesInv2" (decide (BufferedFileGoals.inv2 th post))
      if seek th pre post pre.curr then
        ensure "SeekCurrRestoresInv2" (decide (BufferedFileGoals.inv2 th post))
      match label with
      | .FlushBuffer =>
          ensure "FlushBufferCorrect" (decide (abstractSame absPre absPost))
          ensure "FlushBufferMakesProgress" (!post.dirty)
      | .Read1 v => ensure "Read1Correct" (decide (abstractRead absPre absPost (#[v])))
      | .Write1 v => ensure "Write1Correct" (decide (abstractWrite th absPre absPost (#[v])))
      | .Read =>
          for word in data do
            if requestedRead th pre post word then
              ensure "ReadCorrect" (decide (abstractRead absPre absPost word))
      | .WriteAtMost =>
          for word in data do
            if requestedWrite th pre post word then
              ensure "WriteAtMostCorrect" ((indices 1 (word.size : Int)).any fun n =>
                decide (abstractWrite th absPre absPost (TLA.TArray.slice word 0 n)))
      | _ => pure ()
  IO.println s!"Checked BRAF refinement and action goals on {seen.size} states and {transitions} generated transitions"

#eval check

end BufferedFileGoalCheck
