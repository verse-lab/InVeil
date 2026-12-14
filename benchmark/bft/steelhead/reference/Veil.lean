
/-! Read the configured Veil witnesses on the same views as Upstream.lean.
    The benchmark search separately checks the Veil action guards. -/
namespace SteelheadValidation

open TLA

def displayVerdict {n : Nat} [NeZero n] (d : ReadTable (Fin n)) (r : Int) : String :=
  match getVerdict d r with
  | (.waiting, _) => "waiting"
  | (.skipped, _) => "skip"
  | (.committed, b) => toString b.val

def emit [Lean.ToJson α] (value : α) : IO Unit :=
  IO.println ("steelhead: " ++ (Lean.toJson value).compress)

def exercise (tips : List Nat) : IO (List Int × List Nat) := do
  let t := configuredTheory
  let s := tips.foldl (fun v tip => t.unionView v (t.cone (Fin.ofNat 172 tip))) t.emptyView
  emit (tips, idsIn s)
  let mut ps := [t.maxPeriod]
  let mut next : Int := 1
  let mut last : Int := 0
  for j in List.range 7 do
    let p := ps.getLast!
    let boundary := ((j : Int) + 1) * t.intervalWidth
    let hi := max (t.viewTop s) boundary
    let lo := (j : Int) * t.intervalWidth + 1
    let slots := (numbers lo hi).filter fun r => r % (if r ≤ boundary then p else t.maxPeriod) = 0
    let d := t.controlTable s j p
    unless t.controlChecked s d lo hi boundary p do
      throw (IO.userError s!"control decisions violate the Veil rules at interval {j}, tips {tips}")
    emit (j, slots.map (fun r => (r, displayVerdict d r)))
    match slots.find? (fun r => r ≤ boundary ∧ t.verdict d r ≠ .skipped) with
    | none => ps := ps ++ [p]
    | some r =>
      if t.verdict d r = .waiting then break
      let pivot := t.winner d r
      let v := t.cone pivot
      let adv := t.outputTable v ps next
      let top := min (t.viewTop v) (TSeq.len ps * t.intervalWidth)
      unless t.outputChecked v ps adv next top do
        throw (IO.userError s!"agreed output violates the Veil rules at pivot {pivot.val}")
      for k in (numbers next top).takeWhile (fun k => t.verdict adv k ≠ .waiting) do
        next := k + 1
        if t.verdict adv k = .committed then last := k
      let newPeriod := if last + t.intervalWidth < t.roundOf pivot then 1
        else if j = 0 then p else replaySelected t pivot p
      ps := ps ++ [newPeriod]
      emit (pivot.val, next, last, newPeriod)
  let d := t.outputTable s ps 1
  let top := min (t.viewTop s) (TSeq.len ps * t.intervalWidth)
  unless t.outputChecked s ps d 1 top do
    throw (IO.userError s!"output decisions violate the Veil rules at tips {tips}")
  let slots := numbers 1 top
  let settled := slots.takeWhile (fun r => t.verdict d r ≠ .waiting)
  let commits := (t.batch d (settled.getLastD 0)).map Fin.val
  emit (ps, slots.map (fun r => (r, displayVerdict d r)), settled.length, commits)
  return (ps, commits)

def compare : IO Unit := do
  for tips in [[], [36], [37], [68], [120], [168], [168, 169]] do
    let (periods, commits) ← exercise tips
    if tips == [168] then
      unless periods.take 4 == [4, 4, 1, 1] && commits.length ≥ 10 do
        throw (IO.userError "the port must cover failover and nonempty output")

def compareForks : IO Unit := do
  let t := forkReferenceTheory
  let blockIds (test : ForkBlock → Bool) := ((List.finRange 30).filter test).map Fin.val
  for b in List.finRange 30 do
    emit (b.val, forkRound b, (forkAuthor b).val,
      blockIds (fun p => forkParent false p b), blockIds (fun p => forkAncestor false p b))
  for tips in [[], [12], [29], [16], [17], [16, 17], [24, 25, 26, 27]] do
    let s := tips.foldl (fun v tip => t.unionView v (t.cone (Fin.ofNat 30 tip))) t.emptyView
    let top := t.viewTop s
    let plainSlots := numbers 0 top
    let plain := readSlotsFor forkSlots forkAuthor (forkParent false) (forkAncestor false) s plainSlots
      (fun _ => 3) forkKnown
    let ps := [2, 2]
    let adaptive := t.outputTable s ps 1
    let adaptiveTop := min top (TSeq.len ps * t.intervalWidth)
    unless t.outputChecked s ps adaptive 1 adaptiveTop do
      throw (IO.userError s!"invalid adaptive output table for tips {tips}")
    let control := t.controlTable s 0 2
    let controlTop := max top t.intervalWidth
    unless t.controlChecked s control 1 controlTop t.intervalWidth 2 do
      throw (IO.userError s!"invalid control table for tips {tips}")
    emit (tips, blockIds (contains s), plainSlots.map (fun r => (r, displayVerdict plain r)))
    emit ((numbers 1 adaptiveTop).map (fun r => (r, displayVerdict adaptive r)),
      (controlRounds 4 2 top 0 2).map (fun r => (r, displayVerdict control r)))

def allForkViews : List BlockSet :=
  let t := forkReferenceTheory
  (List.finRange 30).foldl (fun views b =>
    (views ++ views.map (fun v => t.unionView v (t.cone b))).eraseDups) [t.emptyView]

def compareAllForkViews : IO Unit := do
  let t := forkReferenceTheory
  unless allForkViews.length == 150 do
    throw (IO.userError s!"expected all 150 causal views, got {allForkViews.length}")
  for v in allForkViews do
    let ids := ((List.finRange 30).filter (contains v)).map Fin.val
    emit ids
    let top := t.viewTop v
    for ps in ([[1], [2], [1, 1], [1, 2], [2, 1], [2, 2]] : List Periods) do
      let last := min top (TSeq.len ps * t.intervalWidth)
      let mut rows := []
      for first in numbers 1 7 do
        let d := t.outputTable v ps first
        unless t.outputChecked v ps d first last do
          throw (IO.userError s!"output row check failed, view {ids}, periods {ps}, cursor {first}")
        rows := ((numbers first last).map (fun r => (r, displayVerdict d r))) :: rows
      emit (ps, rows.reverse)
    for (j, p) in ([(0, 1), (0, 2), (1, 1), (1, 2)] : List (Int × Int)) do
      let boundary := (j + 1) * t.intervalWidth
      let hi := max top boundary
      let d := t.controlTable v j p
      unless t.controlChecked v d (j * t.intervalWidth + 1) hi boundary p do
        throw (IO.userError s!"control row check failed, view {ids}, interval {j}, period {p}")
      emit (j, p, (controlRounds 4 2 top j p).map (fun r => (r, displayVerdict d r)))

def compareReplayScores : IO Unit := do
  for id in [18, 34, 66, 70, 102, 146] do
    let b := Fin.ofNat 172 id
    let scores := (rotatingScores b).map fun (p, score) => (p, score.num, score.den)
    emit (id, scores, rotatingPeriods.map (replaySelected configuredTheory b))
  let round (b : Fin 32) := b.val / 4
  let author (b : Fin 32) : Fin 4 := ⟨b.val % 4, by omega⟩
  let known (r : Int) := leaderAt (r + 1)
  let parent (a b : Fin 32) := round a + 1 == round b
  let ancestor (a b : Fin 32) := a == b || decide (round a < round b)
  let periods : List Int := [1, 2, 4, 8]
  for (wave, expected) in ([(4, [8, 1, 1]), (5, [8, 8, 1])] : List (Nat × List Int)) do
    let scores := periods.map fun p =>
      (p, replayScore (roundsFor round) round author parent ancestor known wave 7 8 p.toNat 28)
    let cost := scoreAt (scaleScores scores)
    let best := bestReplayPeriod periods cost 1
    let selected := ([10, 30, 50] : List Int).map fun epsilon =>
      if 100 * cost best < (100 - epsilon) * cost 1 then best else 1
    unless selected == expected do
      throw (IO.userError s!"healthy replay selection changed at wavelength {wave}")
    emit (wave, scores.map (fun (p, score) => (p, score.num, score.den)), selected)

#eval do
  compare
  compareForks
  compareAllForkViews
  compareReplayScores

end SteelheadValidation
