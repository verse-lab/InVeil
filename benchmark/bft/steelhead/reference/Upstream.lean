import LeanDagTest.Steelhead.Failover
import LeanDagTest.Steelhead.Replay
import LeanDagTest.Steelhead.Counterexamples.ByzantineFloor
import LeanDag.Common.Anchored.Bounded
import Lean

/-! Run in lean-dag at the revision in ../README.md. -/
open LeanDag LeanDag.Steelhead LeanDagTest

namespace SteelheadReference

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def dag := rtDag 42

def unionViews {β : Type} [LinearOrder β] {u : BlockUniverse (Fin 4) β Unit}
    (v w : View (Fin 4) β Unit u) : View (Fin 4) β Unit u where
  ids := v.ids ∪ w.ids
  subset_ids := Finset.union_subset v.subset_ids w.subset_ids
  complete := fun i hi j hj =>
    Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp
      (fun h => v.complete i h j hj) (fun h => w.complete i h j hj))

def viewOf {β : Type} [LinearOrder β] {u : BlockUniverse (Fin 4) β Unit}
    (tips : List β) : View (Fin 4) β Unit u :=
  tips.foldl (fun acc tip =>
    if h : tip ∈ u.ids then unionViews acc (u.historyView tip h) else acc)
    { ids := ∅
      subset_ids := Finset.empty_subset _
      complete := by simp }

inductive Result (β : Type) where
  | waiting | skip | commit (id : β)
  deriving DecidableEq, BEq

def Result.text [ToString β] : Result β → String
  | .waiting => "waiting"
  | .skip => "skip"
  | .commit id => toString id

section RelationOracle

variable {β : Type} [LinearOrder β]

/-- Decide the actual upstream relation with a finite slot bound. A recursive
    premise can only name a higher slot, so its remaining interval shrinks. -/
def decidedWithin (u : BlockUniverse (Fin 4) β Unit) (v : View (Fin 4) β Unit u)
    (s : Slots (Fin 4)) (w : Nat → Nat) (bound k : Nat) (outcome : Option β) :
    Decidable ((steelheadAnchored (Fin 4) β Unit w).DecidedWithin (S := s) u v bound k outcome) := by
  let r := steelheadAnchored (Fin 4) β Unit w
  letI : Slots (Fin 4) := s
  let direct : Prop := match outcome with
    | some b => IsLeaderBlock u k b ∧ r.Commit u v b (s.slotRound k) (s.kind k)
    | none => MahiMahi.DirectSkipIn u v (w (s.kind k)) (s.leader k) (s.slotRound k)
  let certificate (a b : β) : Prop :=
    (MahiMahi.certificates u (w (s.kind k)) b (s.slotRound k) ∩ history u a).Nonempty
  let linked (a : β) : Prop := match outcome with
    | some b => IsLeaderBlock u k b ∧ certificate a b
    | none => ∀ b ∈ u.ids, IsLeaderBlock u k b → ¬ certificate a b
  let anchor (j : Nat) (_ : j ∈ Finset.Ioo k bound) : Prop :=
    r.Eligible (S := s) k j ∧
    (∃ a ∈ u.ids, r.DecidedWithin (S := s) u v bound j (some a) ∧ linked a) ∧
    (∀ m ∈ Finset.Ioo k j, r.Eligible (S := s) k m → r.DecidedWithin (S := s) u v bound m none)
  letI : Decidable direct := by
    unfold direct
    cases outcome <;> infer_instance
  letI (a b : β) : Decidable (certificate a b) := by unfold certificate; infer_instance
  letI (a : β) : Decidable (linked a) := by
    unfold linked
    cases outcome <;> infer_instance
  let anchorDec (j : Nat) (hj : j ∈ Finset.Ioo k bound) : Decidable (anchor j hj) := by
    have lower := (Finset.mem_Ioo.mp hj).1
    have upper := (Finset.mem_Ioo.mp hj).2
    letI (a : β) : Decidable (r.DecidedWithin (S := s) u v bound j (some a)) :=
      decidedWithin u v s w bound j (some a)
    let middleDec (m : Nat) (hm : m ∈ Finset.Ioo k j) : Decidable (r.Eligible (S := s) k m →
        r.DecidedWithin (S := s) u v bound m none) := by
      have mlower := (Finset.mem_Ioo.mp hm).1
      have mupper := (Finset.mem_Ioo.mp hm).2
      letI : Decidable (r.DecidedWithin (S := s) u v bound m none) :=
        decidedWithin u v s w bound m none
      infer_instance
    letI : Decidable (∀ m ∈ Finset.Ioo k j, r.Eligible (S := s) k m →
        r.DecidedWithin (S := s) u v bound m none) :=
      @Finset.decidableDforallFinset _ _ _ middleDec
    unfold anchor
    infer_instance
  let anchored : Prop := ∃ (j : Nat) (hj : j ∈ Finset.Ioo k bound), anchor j hj
  letI : Decidable anchored := by
    unfold anchored
    exact @Finset.decidableDExistsFinset _ _ _ anchorDec
  refine decidable_of_iff (k < bound ∧ (direct ∨ anchored)) ?_
  constructor
  · rintro ⟨hk, hd | ha⟩
    · cases outcome with
      | none => exact .directSkip hk hd
      | some b => exact .directCommit hk hd.1 hd.2
    · obtain ⟨j, hj, helig, ⟨a, ha, hcommitted, hlink⟩, hmid⟩ := ha
      obtain ⟨hkj, hjb⟩ := Finset.mem_Ioo.mp hj
      have hm : ∀ m, k < m → m < j → r.Eligible (S := s) k m →
          r.DecidedWithin (S := s) u v bound m none :=
        fun m hm₁ hm₂ => hmid m (Finset.mem_Ioo.mpr ⟨hm₁, hm₂⟩)
      cases outcome with
      | none =>
        exact AnchoredRule.DecidedWithin.indirectSkip_single rfl hkj hjb helig hcommitted hm
          (fun b hb h => hlink b hb.1 hb ((linkedVia_iff_history ha).mp h))
      | some b =>
        exact AnchoredRule.DecidedWithin.indirectCommit_single rfl (fun _ _ h => h)
          hkj hjb helig hcommitted hm hlink.1 ((linkedVia_iff_history ha).mpr hlink.2)
  · intro d
    refine ⟨d.lt_bound, ?_⟩
    have member {j : Nat} {a : β} (h : r.DecidedWithin (S := s) u v bound j (some a)) :
        a ∈ u.ids := by
      cases h with
      | directCommit _ hL _ => exact hL.1
      | indirectCommit _ _ _ _ _ _ _ hL _ _ => exact hL.1
    cases d with
    | directCommit _ hL hc => exact Or.inl ⟨hL, hc⟩
    | directSkip _ hs => exact Or.inl hs
    | @indirectCommit _ j a b i hkj hjb he ha hm hi _ hL hl _ =>
      have hi0 : i = 0 := by change i < 1 at hi; omega
      subst i
      exact Or.inr ⟨j, Finset.mem_Ioo.mpr ⟨hkj, hjb⟩, he,
        ⟨a, member ha, ha, hL, (linkedVia_iff_history (member ha)).mp hl⟩, fun m hh => hm m (Finset.mem_Ioo.mp hh).1 (Finset.mem_Ioo.mp hh).2⟩
    | @indirectSkip _ j a hkj hjb he ha hm hnone =>
      exact Or.inr ⟨j, Finset.mem_Ioo.mpr ⟨hkj, hjb⟩, he,
        ⟨a, member ha, ha, fun b _ hb h => hnone 0 (by change 0 < 1; omega) b hb ((linkedVia_iff_history (member ha)).mpr h)⟩,
        fun m hh => hm m (Finset.mem_Ioo.mp hh).1 (Finset.mem_Ioo.mp hh).2⟩
termination_by bound - k
decreasing_by all_goals omega

def checkRows (u : BlockUniverse (Fin 4) β Unit) (v : View (Fin 4) β Unit u)
    (s : Slots (Fin 4)) (w : Nat → Nat) (slots : List Nat) (rows : List (Nat × Result β)) : IO Unit := do
  let bound := slots.getLastD 0 + 1
  for (k, verdict) in rows do
    let holds (outcome : Option β) := @decide _ (decidedWithin u v s w bound k outcome)
    let valid := match verdict with
      | .commit b => holds (some b)
      | .skip => holds none
      | .waiting =>
        !holds none && !(u.ids.sort.any (fun b =>
          (u.block b).round == s.slotRound k && (u.block b).creator == s.leader k && holds (some b)))
    unless valid do
      throw (IO.userError s!"slot {k} disagrees with the upstream DecidedWithin relation")

#print axioms decidedWithin

end RelationOracle

/-- Enumerate the upstream anchored relation from high slots to low slots.
    The direct predicates, certificate sets and eligible floor are upstream.
    For one rung the indirect rule tests the nearest eligible non-skip. -/
def read {β : Type} [LinearOrder β] {u : BlockUniverse (Fin 4) β Unit}
    (v : View (Fin 4) β Unit u) (s : Slots (Fin 4)) (w : Nat → Nat)
    (slots : List Nat) : List (Nat × Result β) :=
  let rule := steelheadAnchored (Fin 4) β Unit w
  slots.foldr (fun k later =>
    let time := s.slotRound k
    let wave := w (s.kind k)
    let candidates := (blocksAt u time).filter (fun b => (u.block b).creator = s.leader k)
    let verdict :=
      match (candidates.sort).find? (fun b => decide (MahiMahi.DirectCommitIn u v wave b time)) with
      | some b => Result.commit b
      | none =>
        if MahiMahi.DirectSkipIn u v wave (s.leader k) time then Result.skip
        else
          match later.find? (fun (j, d) => if rule.Eligible (S := s) k j then
            match d with | .skip => false | _ => true
          else false) with
          | some (_, .commit a) =>
            let cone := history u a
            match (candidates.sort).find? (fun b =>
                (MahiMahi.certificates u wave b time).sort.any (fun c => decide (c ∈ cone))) with
            | some b => .commit b
            | none => .skip
          | _ => .waiting
    (k, verdict) :: later) []

def output (v : View (Fin 4) Nat Unit dag) (periods : List Nat) (cursor : Nat) :
    List (Nat × Result Nat) :=
  let slots := adaptiveSlots rtCoin rtKnown 8 (fun j => periods[j]?.getD 1)
  let limit := min ((v.ids.sort.map (fun b => (dag.block b).round)).foldl max 0) (8 * periods.length)
  read v slots rtW ((List.range (limit + 1 - cursor)).map (· + cursor))

def control (v : View (Fin 4) Nat Unit dag) (j period : Nat) : List (Nat × Result Nat) :=
  let s := controlSlots rtCoin 8 4 j period
  let top := max ((j + 1) * 8) ((v.ids.sort.map (fun b => (dag.block b).round)).foldl max 0)
  let indices := (List.range (top + 1)).filter (fun i => j * 8 < s.slotRound i && s.slotRound i ≤ top)
  (read v s (fun _ => 5) indices).map (fun (i, d) => (s.slotRound i, d))

def emit [Lean.ToJson α] (value : α) : IO Unit :=
  IO.println ("steelhead: " ++ (Lean.toJson value).compress)

def rotatingCandidates : List Nat := [1, 2, 4]

/-- Reuse the source evidence when the source's recursive score revisits a
    higher slot. Entries outside the replay window use the original predicate. -/
def cacheEvidence (window : Steelhead.Replay.Evidence (Fin 4)) :
    Steelhead.Replay.Evidence (Fin 4) :=
  let keys := (Steelhead.Replay.rounds window).flatMap fun r =>
    [3, 5].flatMap fun wave => (List.finRange 4).map fun author => (r, wave, author)
  let committed := keys.map fun key => (key, window.commits key.1 key.2.1 key.2.2)
  let skipped := keys.map fun key => (key, window.skips key.1 key.2.1 key.2.2)
  let certified := keys.map fun key => (key, window.certified key.1 key.2.1 key.2.2)
  { window with
    commits := fun r w a => match committed.lookup (r, w, a) with
      | some hit => hit | none => window.commits r w a
    skips := fun r w a => match skipped.lookup (r, w, a) with
      | some hit => hit | none => window.skips r w a
    certified := fun r w a => match certified.lookup (r, w, a) with
      | some hit => hit | none => window.certified r w a }

def rotatingScores (pivot : Nat) : List (Nat × Rat) :=
  let window := cacheEvidence (Steelhead.Replay.ofAnchor dag pivot 8)
  rotatingCandidates.map fun p => (p, Steelhead.Replay.score window rtConfig p)

def rotatingSelect (scores : List (Nat × Rat)) (current : Nat) : Nat :=
  Steelhead.Replay.select rotatingCandidates (fun p => (scores.lookup p).getD 0) current (1 / 2)

def exercise (scores : IO.Ref (Std.HashMap Nat (List (Nat × Rat)))) (tips : List Nat) : IO (List Nat × List Nat) := do
  let v := viewOf (u := dag) tips
  let mut periods := [4]
  let mut next := 1
  let mut last := 0
  emit (tips, v.ids.sort)
  for j in List.range 7 do
    let previous := periods.getLast!
    let scan := control v j previous
    emit (j, scan.map (fun (r, d) => (r, d.text)))
    let pivot := scan.find? (fun (r, d) => r ≤ (j + 1) * 8 && d != .skip)
    match pivot with
    | some (_, .waiting) => break
    | none => periods := periods ++ [previous]
    | some (_, .skip) => throw (IO.userError "a skipped slot cannot be the pivot")
    | some (round, .commit a) =>
      if h : a ∈ dag.ids then
        for (r, d) in (output (dag.historyView a h) periods next).takeWhile (fun p => p.2 != .waiting) do
          next := r + 1
          if let .commit _ := d then last := r
        let period ←
          if last + 8 < round then pure 1
          else if j = 0 then pure previous
          else do
            let cache ← scores.get
            let costs ← match cache[a]? with
              | some known => pure known
              | none =>
                let costs := rotatingScores a
                scores.set (cache.insert a costs)
                pure costs
            pure (rotatingSelect costs previous)
        periods := periods ++ [period]
        emit (a, next, last, period)
      else throw (IO.userError "pivot outside upstream DAG")
  let decisions := output v periods 1
  let settled := decisions.takeWhile (fun p => p.2 != .waiting)
  let commits := settled.filterMap fun p =>
    match p.2 with
    | .commit b => some b
    | _ => none
  emit (periods, decisions.map (fun (r, d) => (r, d.text)), settled.length, commits)
  return (periods, commits)

def compare : IO Unit := do
  let scores ← IO.mkRef ({} : Std.HashMap Nat (List (Nat × Rat)))
  -- Include two incomparable early tips and a union of different tips.
  for tips in [[], [36], [37], [68], [120], [168], [168, 169]] do
    let (periods, commits) ← exercise scores tips
    if tips == [168] then
      unless periods.take 4 == [4, 4, 1, 1] && commits.length ≥ 10 do
        throw (IO.userError "reference must cover failover and nonempty output")

def forkKnown (r : Nat) : Fin 4 := if r % 3 = 0 then 0 else 1

def forkCoin (_ : Nat) : Fin 4 := 1

def compareForks : IO Unit := do
  for b in List.finRange 30 do
    emit (b.val, (bf30.block b).round, (bf30.block b).creator.val,
      ((bf30.block b).refs.sort).map Fin.val, ((history bf30 b).sort).map Fin.val)
  for tips in [[], [12], [29], [16], [17], [16, 17], [24, 25, 26, 27]] do
    let v := viewOf (u := bf30) (tips.map (Fin.ofNat 30))
    let top := (v.ids.sort.map (fun b => (bf30.block b).round)).foldl max 0
    let plain := Slots.uniformSingle 1 (by decide) forkKnown
    let plainIndices := List.range (top + 1)
    let plainReads := read v plain w3 plainIndices
    checkRows bf30 v plain w3 plainIndices plainReads
    let ps := [2, 2]
    let adaptive := adaptiveSlots forkCoin forkKnown 4 (fun j => ps[j]?.getD 1)
    let adaptiveIndices := (List.range (min top (4 * ps.length))).map (· + 1)
    let adaptiveReads := read v adaptive (wavelength 3 5) adaptiveIndices
    checkRows bf30 v adaptive (wavelength 3 5) adaptiveIndices adaptiveReads
    let control := controlSlots forkCoin 4 2 0 2
    let controlIndices := (List.range (max top 4 + 1)).filter
      (fun i => 0 < control.slotRound i && control.slotRound i ≤ max top 4)
    let controlReads := read v control (fun _ => 5) controlIndices
    checkRows bf30 v control (fun _ => 5) controlIndices controlReads
    emit (tips, v.ids.sort.map Fin.val, plainReads.map (fun (r, d) => (r, d.text)))
    emit (adaptiveReads.map (fun (r, d) => (r, d.text)),
      controlReads.map (fun (i, d) => (control.slotRound i, d.text)))
    if tips == [24, 25, 26, 27] then
      unless (plainReads.lookup 0 == some .waiting && plainReads.lookup 3 == some .waiting &&
          plainReads.lookup 4 == some (.commit 17)) do
        throw (IO.userError "ByzantineFloor verdicts changed")

/-- Every downward-closed view is a union of the histories of its blocks. -/
def allForkViews : List (View (Fin 4) (Fin 30) Unit bf30) :=
  (List.finRange 30).foldl (fun views b =>
    let cone := bf30.historyView b (by simp [bf30])
    (views ++ views.map (fun v => unionViews v cone)).eraseDupsBy
      (fun a b => a.ids == b.ids)) [viewOf []]

def compareAllForkViews : IO Unit := do
  unless allForkViews.length == 150 do
    throw (IO.userError s!"expected all 150 causal views, got {allForkViews.length}")
  for v in allForkViews do
    emit (v.ids.sort.map Fin.val)
    let top := (v.ids.sort.map (fun b => (bf30.block b).round)).foldl max 0
    for ps in [[1], [2], [1, 1], [1, 2], [2, 1], [2, 2]] do
      let slots := adaptiveSlots forkCoin forkKnown 4 (fun j => ps[j]?.getD 1)
      let last := min top (4 * ps.length)
      let indices := (List.range last).map (· + 1)
      let rows := read v slots (wavelength 3 5) indices
      checkRows bf30 v slots (wavelength 3 5) indices rows
      -- Restrict the proven rows to each cursor. A derivation only visits
      -- higher slot indices, so changing the lower endpoint has no effect.
      let byCursor := (List.range 7).map fun i =>
        (rows.filter (fun (r, _) => i < r)).map (fun (r, d) => (r, d.text))
      emit (ps, byCursor)
    for (j, p) in [(0, 1), (0, 2), (1, 1), (1, 2)] do
      let slots := controlSlots forkCoin 4 2 j p
      let hi := max top ((j + 1) * 4)
      let indices := (List.range (hi + 1)).filter
        (fun i => j * 4 < slots.slotRound i && slots.slotRound i ≤ hi)
      let rows := read v slots (fun _ => 5) indices
      checkRows bf30 v slots (fun _ => 5) indices rows
      emit (j, p, rows.map (fun (i, d) => (slots.slotRound i, d.text)))

-- These three regression expectations are also theorems in the pinned source.
#check bf30_slot0_undecided
#check bf30_slot3_undecided
#check bf30_slot4

def compareReplayScores : IO Unit := do
  for b in [18, 34, 66, 70, 102, 146] do
    let scores := rotatingScores b
    emit (b, scores.map (fun (p, score) => (p, score.num, score.den)),
      rotatingCandidates.map (rotatingSelect scores))
  let periods := [1, 2, 4, 8]
  for (wave, expected) in ([(4, [8, 1, 1]), (5, [8, 8, 1])] : List (Nat × List Nat)) do
    let config := { rpConfig with wa := wave }
    let scores := periods.map fun p =>
      let score := Steelhead.Replay.score rpWindow config p
      (p, score.num, score.den)
    let selected := [1 / 10, 3 / 10, 1 / 2].map (Steelhead.Replay.update rpWindow config periods 1)
    unless selected == expected do
      throw (IO.userError s!"healthy replay selection changed at wavelength {wave}")
    emit (wave, scores, selected)

#eval do
  compare
  compareForks
  compareAllForkViews
  compareReplayScores

end SteelheadReference
