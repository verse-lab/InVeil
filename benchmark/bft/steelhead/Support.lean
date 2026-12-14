namespace SteelheadValidation

open TLA

abbrev Block := Fin 172
abbrev BlockSet := Array Bool
abbrev Periods := List Int
abbrev Log := List Block

def blockRound (b : Block) : Nat := b.val / 4
def blockAuthor (b : Block) : Fin 4 := ⟨b.val % 4, by omega⟩

def atRound (r : Nat) (n : Fin 4) : Block := ⟨4 * (r % 43) + n.val, by omega⟩

def leaderAt (r : Int) : Fin 4 := ⟨r.toNat % 4, by omega⟩

/-- In the rotating stall, author zero and the previous leader see everyone in
    the previous round. Other authors omit that leader. -/
def parentProp (p b : Block) : Prop :=
  blockRound p + 1 = blockRound b ∧
  (blockAuthor b = 0 ∨ blockAuthor b = leaderAt (blockRound b - 1) ∨
    blockAuthor p ≠ leaderAt (blockRound b - 1))

instance (p b : Block) : Decidable (parentProp p b) := inferInstanceAs (Decidable (_ ∧ _))

def ancestorProp (p b : Block) : Prop :=
  p = b ∨ parentProp p b ∨ blockRound p + 1 < blockRound b

instance (p b : Block) : Decidable (ancestorProp p b) := inferInstanceAs (Decidable (_ ∨ _))

def contains {n : Nat} (s : BlockSet) (b : Fin n) : Bool := s[b.val]?.getD false

def emptyFor (n : Nat) : BlockSet := Array.ofFn (n := n) (fun _ => false)

def history (b : Block) : BlockSet := Array.ofFn (fun p => decide (ancestorProp p b))

def mergeFor (n : Nat) (s t : BlockSet) : BlockSet :=
  Array.ofFn (n := n) (fun b => contains s b || contains t b)

def ceilingFor {n : Nat} (round : Fin n → Nat) (s : BlockSet) : Int :=
  ((((List.finRange n).filter (contains s)).map round).max?.getD 0 : Nat)

def ceilingOf := ceilingFor blockRound

def idsIn (s : BlockSet) : List Nat := ((List.finRange 172).filter (contains s)).map Fin.val

def numbers (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem in_numbers (lo hi k : Int) : k ∈ numbers lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

instance (priority := high) boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo ≤ k → k ≤ hi → p k) :=
  decidable_of_iff (∀ k ∈ numbers lo hi, p k) (by simp [in_numbers, and_imp])

instance (priority := high) boundedExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ k : Int, lo ≤ k ∧ k ≤ hi ∧ p k) :=
  decidable_of_iff (∃ k ∈ numbers lo hi, p k) (by simp [in_numbers, and_assoc])

instance (priority := high) boundedCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi ∧ p k) where
  find _ := (numbers lo hi).filter fun k => decide (p k)
  find_iff k := by simp [in_numbers, and_assoc]

-- The safety check ranges only over positions in one of the two logs.
def sharedLogIndices (a b : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, 1 ≤ k → k ≤ a → k ≤ b → p k) :=
  boundedForall 1 a (fun k => k ≤ b → p k)

structure ReadTable (α : Type) where
  slots : Array (decision_IndT × α)
  ranks : Array Int
  commits : List α
  deriving Inhabited, DecidableEq

abbrev Reading := ReadTable Block

def getVerdict {α : Type} [Inhabited α] (d : ReadTable α) (r : Int) : decision_IndT × α :=
  if r < 0 then (.waiting, default) else d.slots[r.toNat]?.getD (.waiting, default)

def getRank {α : Type} (d : ReadTable α) (r : Int) : Int :=
  if r < 0 then 0 else d.ranks[r.toNat]?.getD 0

/-- The executable index lists the possible block IDs in ascending order.
    A read always checks certificates against the receiver's causal view. -/
def roundsFor {n : Nat} (round : Fin n → Nat) : Array (List (Fin n)) :=
  let blocks := List.finRange n
  let byRound := (List.range ((blocks.map round).max?.getD 0 + 1)).map fun r =>
    blocks.filter fun b => round b = r
  byRound.toArray

def quorumOfAuthors {n : Nat} (author : Fin n → Fin 4)
    (blocks : List (Fin n)) (test : Fin n → Bool) : Bool :=
  3 ≤ (List.finRange 4).countP (fun v => blocks.any (fun b => author b == v && test b))

structure SlotEvidence (n : Nat) where
  candidates : List (Fin n)
  certifiers : List (Fin n)
  certified : Fin n → Fin n → Bool
  blamed : Bool

def slotEvidence {n : Nat} (byRound : Array (List (Fin n))) (author : Fin n → Fin 4)
    (parent ancestor : Fin n → Fin n → Bool) (s : BlockSet) (r w : Int) (leader : Fin 4) :
    SlotEvidence n :=
  let blocksAt (k : Int) := if 0 ≤ k then byRound[k.toNat]?.getD [] else []
  let candidates := (blocksAt r).filter fun b => author b == leader
  let ballots := (blocksAt (r + w - 2)).map fun v =>
    (v, candidates.find? (fun b => ancestor b v))
  let certifiers := (blocksAt (r + w - 1)).filter (contains s)
  let certified (b c : Fin n) := decide (3 ≤ (List.finRange 4).countP (fun voter =>
    ballots.any (fun ballot => author ballot.1 == voter && parent ballot.1 c && ballot.2 == some b)))
  let blamed := decide (3 ≤ (List.finRange 4).countP (fun voter =>
    ballots.any (fun ballot => author ballot.1 == voter && contains s ballot.1 && ballot.2.isNone)))
  ⟨candidates, certifiers, certified, blamed⟩

/- A backward reading whose row equation only observes higher rows.
    This lemma is independent of the block and quorum interpretation. -/
namespace SteelheadBackwardRead

variable {α : Type}

def fill (bound : Nat) (empty : α) (row : Nat → (Nat → α) → α) :
    Nat → Nat → α
  | 0 => fun _ => empty
  | size + 1 =>
    let later := fill bound empty row size
    let slot := bound - size
    let value := row slot later
    fun i => if i = slot then value else later i

def ReadsLater (bound : Nat) (row : Nat → (Nat → α) → α) : Prop :=
  ∀ i ≤ bound, ∀ t u, (∀ j, i < j → j ≤ bound → t j = u j) → row i t = row i u

theorem fill_valid (bound : Nat) (empty : α) (row : Nat → (Nat → α) → α)
    (later : ReadsLater bound row) (size i : Nat) (hsize : size ≤ bound + 1)
    (hi : i ≤ bound) (hfilled : bound - i < size) :
    fill bound empty row size i = row i (fill bound empty row size) := by
  induction size with
  | zero => omega
  | succ size ih =>
    have hsize' : size ≤ bound := by omega
    by_cases heq : i = bound - size
    · calc
        fill bound empty row (size + 1) i = row i (fill bound empty row size) := by
          simp [fill, heq]
        _ = row i (fill bound empty row (size + 1)) := by
          apply later i hi
          intro j hji _
          have hne : j ≠ bound - size := by omega
          simp [fill, hne]
    · have hfilled' : bound - i < size := by omega
      calc
        fill bound empty row (size + 1) i = fill bound empty row size i := by
          simp [fill, heq]
        _ = row i (fill bound empty row size) := ih (by omega) hfilled'
        _ = row i (fill bound empty row (size + 1)) := by
          apply later i hi
          intro j hji _
          have hne : j ≠ bound - size := by omega
          simp [fill, hne]

theorem valid_unique (bound : Nat) (row : Nat → (Nat → α) → α)
    (later : ReadsLater bound row) (t u : Nat → α)
    (ht : ∀ i ≤ bound, t i = row i t) (hu : ∀ i ≤ bound, u i = row i u) :
    ∀ i ≤ bound, t i = u i := by
  suffices h : ∀ size i, i ≤ bound → bound - i < size → t i = u i by
    intro i hi
    exact h (bound + 1) i hi (by omega)
  intro size
  induction size with
  | zero => intro i hi hn; omega
  | succ size ih =>
    intro i hi hn
    rw [ht i hi, hu i hi]
    apply later i hi
    intro j hij hj
    exact ih j hj (by omega)

end SteelheadBackwardRead

private def chooseAnchor {α : Type} (slots : List Int) (i bound : Nat) (floor : Int)
    (later : Nat → decision_IndT × α) : Option (decision_IndT × α) :=
  slots.findSome? fun a =>
    if i < a.toNat ∧ a.toNat ≤ bound ∧ floor ≤ a then
      let verdict := later a.toNat
      if verdict.1 = .skipped then none else some verdict
    else none

private theorem chooseAnchor_congr {α : Type} (slots : List Int) (i bound : Nat) (floor : Int)
    (t u : Nat → decision_IndT × α)
    (agree : ∀ j, i < j → j ≤ bound → t j = u j) :
    chooseAnchor slots i bound floor t = chooseAnchor slots i bound floor u := by
  unfold chooseAnchor
  congr 1
  funext a
  split
  · next h => rw [agree a.toNat h.1 h.2.1]
  · rfl

def readSlotRow {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool) (bound i : Nat) (later : Nat → decision_IndT × Fin n) : decision_IndT × Fin n :=
  let r : Int := i
  if r ∈ slots ∧ available r then
    let w := wave r
    let evidence := slotEvidence byRound author parent ancestor s r w (leader r)
    let direct := evidence.candidates.find? fun b =>
      quorumOfAuthors author evidence.certifiers (evidence.certified b)
    match direct with
    | some b => (.committed, b)
    | none =>
      if evidence.blamed then (.skipped, default)
      else
        match chooseAnchor slots i bound (r + w) later with
        | some (result, anchor) =>
          if result = .waiting then (.waiting, default)
          else match evidence.candidates.find? (fun b => evidence.certifiers.any (fun c =>
              ancestor c anchor && evidence.certified b c)) with
            | some b => (.committed, b)
            | none => (.skipped, default)
        | none => (.waiting, default)
  else (.waiting, default)

theorem readSlotRow_readsLater {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool) (bound : Nat) : SteelheadBackwardRead.ReadsLater bound
      (readSlotRow byRound author parent ancestor s slots wave leader available bound) := by
  intro i _ t u agree
  have anchor := chooseAnchor_congr slots i bound ((i : Int) + wave (i : Int)) t u agree
  simp only [readSlotRow, anchor]

def readRows {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool) (bound : Nat) : Nat → decision_IndT × Fin n :=
  SteelheadBackwardRead.fill bound (.waiting, default)
    (readSlotRow byRound author parent ancestor s slots wave leader available bound) (bound + 1)

/-- Every materialized row obeys its backward decision equation for any input
    DAG, view, and schedule. This concerns the executable decision equations. -/
theorem readRows_valid {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool) (bound i : Nat) (hi : i ≤ bound) :
    let rows := readRows byRound author parent ancestor s slots wave leader available bound
    rows i = readSlotRow byRound author parent ancestor s slots wave leader available bound i rows :=
  SteelheadBackwardRead.fill_valid bound _ _
    (readSlotRow_readsLater byRound author parent ancestor s slots wave leader available bound)
    (bound + 1) i (Nat.le_refl _) hi (by omega)

def readSlotsFor {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool := fun _ => true) : ReadTable (Fin n) := Id.run do
  let len := (slots.getLastD 0 + 1).toNat
  let rows := readRows byRound author parent ancestor s slots wave leader available (len - 1)
  let decisions := Array.ofFn (n := len) (fun i => rows i.val)
  let (ranks, commits) := decisions.foldl (init := (#[], [])) fun (ranks, commits) (v, b) =>
    let commits := if v = .committed then b :: commits else commits
    (ranks.push (commits.length : Int), commits)
  return ⟨decisions, ranks, commits.reverse⟩

theorem readSlotsFor_slots {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4) (available : Int → Bool) :
    let len := (slots.getLastD 0 + 1).toNat
    (readSlotsFor byRound author parent ancestor s slots wave leader available).slots =
      Array.ofFn (n := len) (fun i =>
        readRows byRound author parent ancestor s slots wave leader available (len - 1) i.val) :=
  rfl

/-- A table satisfying these equations must match the executable at every
    scheduled round, even if it was produced by a different evaluator. -/
theorem readRows_unique {n : Nat} [NeZero n] (byRound : Array (List (Fin n)))
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (s : BlockSet) (slots : List Int) (wave : Int → Int) (leader : Int → Fin 4)
    (available : Int → Bool) (bound : Nat) (other : Nat → decision_IndT × Fin n)
    (valid : ∀ i ≤ bound, other i = readSlotRow byRound author parent ancestor s slots wave leader available bound i other) :
    ∀ i ≤ bound, readRows byRound author parent ancestor s slots wave leader available bound i = other i :=
  SteelheadBackwardRead.valid_unique bound _
    (readSlotRow_readsLater byRound author parent ancestor s slots wave leader available bound) _ other
    (readRows_valid byRound author parent ancestor s slots wave leader available bound) valid

structure ReplayTiming where
  decision : Rat
  commit : Rat

/-- The three passes of Algorithm 3 over the pivot's immutable causal window.
    In the 3f+1 pair the vote round is one below the certificate round. -/
def replayScore {n : Nat} (byRound : Array (List (Fin n))) (round : Fin n → Nat)
    (author : Fin n → Fin 4) (parent ancestor : Fin n → Fin n → Bool)
    (known : Int → Fin 4) (asyncWave canary width period : Nat) (pivot : Fin n) : Rat := Id.run do
  let top := round pivot
  let bottom := max 1 (top - width)
  let slots := (List.range (top + 1 - bottom)).map (bottom + ·)
  let window := Array.ofFn (n := n) fun b => ancestor b pivot && decide (bottom ≤ round b ∧ round b ≤ top)
  let sync (r : Nat) := r % period != 0
  let probe (r : Nat) := canary != 0 && r % canary == 0
  let evidence (r wave : Nat) (v : Fin 4) :=
    slotEvidence byRound author parent ancestor window r wave v
  let direct (e : SlotEvidence n) := e.candidates.any fun b =>
    contains window b && quorumOfAuthors author e.certifiers (e.certified b)
  let probes := slots.filter (fun r => sync r && probe r && decide (r + 2 ≤ top))
  let successes : Rat := (probes.countP (fun r => direct (evidence r 3 (known r))) : Nat)
  let count : Rat := probes.length
  let clipped : ReplayTiming := ⟨top, top⟩
  let timing := slots.foldr (init := Array.replicate (top + 1) clipped) fun r later =>
    let wave := if sync r then 3 else asyncWave
    let decideAt : Rat := (r + wave - 1 : Nat)
    let blameAt : Rat := (r + wave - 2 : Nat)
    let value : ReplayTiming :=
      if r + wave - 1 > top then clipped
      else if sync r && !probe r && !probes.isEmpty then
        ⟨(successes * decideAt + (count - successes) * blameAt) / count,
         (successes * decideAt + (count - successes) * top) / count⟩
      else
        let anchor := (slots.find? fun j => r + wave ≤ j &&
          decide ((later[j]?.getD clipped).commit < (top : Rat))).map
            (fun j => later[j]?.getD clipped) |>.getD clipped
        let voters := if sync r then [known r] else List.finRange 4
        let estimates := voters.map fun v =>
          let e := evidence r wave v
          if e.blamed then ⟨blameAt, top⟩
          else if direct e then ⟨decideAt, decideAt⟩
          else
            let certified := e.candidates.any fun b =>
              contains window b && e.certifiers.any (e.certified b)
            ⟨anchor.decision, if certified then anchor.commit else top⟩
        ⟨(estimates.map ReplayTiming.decision).sum / voters.length,
         (estimates.map ReplayTiming.commit).sum / voters.length⟩
    later.set! r value
  let commits := slots.foldr (init := Array.replicate (top + 2) (top : Rat)) fun r later =>
    later.set! r (min (timing[r]?.getD clipped).commit (later[r + 1]?.getD top))
  let mut gate : Rat := bottom
  let mut total : Rat := 0
  for r in slots do
    total := total + (max (commits[r]?.getD top) gate - r)
    gate := max gate (timing[r]?.getD clipped).decision
  return total

-- A single positive denominator per pivot preserves exact comparisons across
-- periods, including the hysteresis inequality in the Veil transition.
def scaleScores (scores : List (Int × Rat)) : List (Int × Int) :=
  let denominator := (scores.map (·.2.den)).prod
  scores.map fun (period, score) => (period, score.num * ((denominator / score.den : Nat) : Int))

def scoreAt (scores : List (Int × Int)) (period : Int) : Int :=
  (scores.lookup period).getD 0

def bestReplayPeriod (candidates : List Int) (cost : Int → Int) (current : Int) : Int :=
  candidates.foldl (fun incumbent candidate =>
    if cost candidate < cost incumbent ||
        (cost candidate == cost incumbent && incumbent != current &&
          (candidate == current || decide (incumbent < candidate))) then candidate else incumbent) current

private abbrev fixtureAsyncWave : Nat := 5

def rotatingPeriods : List Int := [1, 2, 4]

def rotatingScores (pivot : Block) : List (Int × Rat) :=
  rotatingPeriods.map fun p => (p, replayScore (roundsFor blockRound) blockRound blockAuthor
    (fun a b => decide (parentProp a b)) (fun a b => decide (ancestorProp a b))
    leaderAt fixtureAsyncWave 1 8 p.toNat pivot)

def rotatingCosts (pivot : Block) : Int → Int := scoreAt (scaleScores (rotatingScores pivot))

def controlRounds (width maximum top j p : Int) : List Int :=
  let boundary := (j + 1) * width
  let hi := max top boundary
  (numbers (j * width + 1) hi).filter fun r => r % (if r ≤ boundary then p else maximum) = 0

def adaptiveRounds (width top : Int) (ps : Periods) (first : Int) : List Int :=
  numbers first (min top (TSeq.len ps * width))

def isAsync (width : Int) (ps : Periods) (r : Int) : Prop :=
  r % TSeq.nth ps ((r - 1) / width + 1) = 0

local instance (width : Int) (ps : Periods) (r : Int) : Decidable (isAsync width ps r) := by
  unfold isAsync
  infer_instance

abbrev FixtureFor (n : Nat) :=
  Theory (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n)) decision_IndT
def replaySelected {n : Nat} (t : FixtureFor n) (pivot : Fin n) (current : Int) : Int :=
  let best := t.replayBest pivot current
  if 100 * t.replayCost pivot best < (100 - t.hysteresisPercent) * t.replayCost pivot current then best
  else current

instance {n : Nat} [NeZero n] (t : FixtureFor n) (pivot : Fin n) (current a b : Int) :
    Decidable (betterPeriod pivot current a b t) := by
  unfold betterPeriod
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (pivot : Fin n) (current best : Int) :
    Decidable (replayMinimum pivot current best t) := by
  unfold replayMinimum
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (pivot : Fin n) (current best : Int) :
    Decidable (replayImproves pivot current best t) := by
  unfold replayImproves
  infer_instance

abbrev Fixture := FixtureFor 172
abbrev FixtureStateFor (n : Nat) [NeZero n] :=
  State (FieldConcreteType (Fin 4) (Fin n) (Fin 4) BlockSet Periods
    (List (Fin n)) (ReadTable (Fin n)) decision_IndT)

def decidablePrefix {α : Type} [Inhabited α] [DecidableEq α]
    (honest : Fin 4 → Bool) (log : Fin 4 → List α) :
    Decidable (∀ (p q : Fin 4) (i : Int), p ≠ q → honest p = true → honest q = true →
      1 ≤ i → i ≤ TSeq.len (log p) → i ≤ TSeq.len (log q) →
      TSeq.nth (log p) i = TSeq.nth (log q) i) := by
  let agrees (p q : Fin 4) : Prop :=
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log p) → i ≤ TSeq.len (log q) →
      TSeq.nth (log p) i = TSeq.nth (log q) i
  letI (p q : Fin 4) : Decidable (agrees p q) :=
    sharedLogIndices (TSeq.len (log p)) (TSeq.len (log q))
      (fun i => TSeq.nth (log p) i = TSeq.nth (log q) i)
  refine decidable_of_iff (∀ p q : Fin 4, p ≠ q → honest p = true → honest q = true → agrees p q) ?_
  exact ⟨fun h p q i hp hph hqh => h p q hp hph hqh i,
    fun h p q hp hph hqh i => h p q i hp hph hqh⟩

instance {n : Nat} [NeZero n] (t : FixtureFor n) (st : FixtureStateFor n) : Decidable (prefixAgreement t st) :=
  decidablePrefix t.honest
    ((instFieldRepresentation (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n))
      decision_IndT State.Label.outputLog).get st.outputLog)

def periodsOf {n : Nat} [NeZero n] (st : FixtureStateFor n) : Fin 4 → Periods :=
  (instFieldRepresentation (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n))
    decision_IndT State.Label.periods).get st.periods

instance {n : Nat} [NeZero n] (t : FixtureFor n) (st : FixtureStateFor n) :
    Decidable (periodPrefixAgreement t st) :=
  decidablePrefix t.honest (periodsOf st)

def ledgerOf {n : Nat} [NeZero n] (st : FixtureStateFor n) : Fin 4 → List (Fin n) :=
  (instFieldRepresentation (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n))
    decision_IndT State.Label.ledger).get st.ledger

def producedIn {n : Nat} [NeZero n] (st : FixtureStateFor n) : Fin n → Bool :=
  (instFieldRepresentation (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n))
    decision_IndT State.Label.produced).get st.produced

def emittedIn {n : Nat} [NeZero n] (st : FixtureStateFor n) : Fin 4 → Fin n → Bool :=
  (instFieldRepresentation (Fin 4) (Fin n) (Fin 4) BlockSet Periods (List (Fin n)) (ReadTable (Fin n))
    decision_IndT State.Label.emitted).get st.emitted

instance {n : Nat} [NeZero n] (t : FixtureFor n) (st : FixtureStateFor n) :
    Decidable (ledgerPrefixAgreement t st) :=
  decidablePrefix t.honest (ledgerOf st)

instance {n : Nat} [NeZero n] (t : FixtureFor n) (st : FixtureStateFor n) :
    Decidable (ledgerIntegrity t st) := by
  let log := ledgerOf st
  let valid (v : Fin 4) (i : Int) : Prop :=
    producedIn st (TSeq.nth (log v) i) = true ∧ emittedIn st v (TSeq.nth (log v) i) = true
  letI (v : Fin 4) : Decidable (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log v) → valid v i) :=
    boundedForall 1 _ (fun i => valid v i)
  change Decidable (∀ (v : Fin 4) (i : Int), t.honest v = true →
    1 ≤ i → i ≤ TSeq.len (log v) → valid v i)
  refine decidable_of_iff
    (∀ v : Fin 4, t.honest v = true → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log v) → valid v i) ?_
  exact ⟨fun h v i hv => h v hv i, fun h v hv i => h v i hv⟩

instance {n : Nat} [NeZero n] (t : FixtureFor n) (st : FixtureStateFor n) :
    Decidable (ledgerNoDuplicates t st) := by
  let log := ledgerOf st
  let differentPositions (v : Fin 4) (i j : Int) : Prop :=
    i < j → TSeq.nth (log v) i ≠ TSeq.nth (log v) j
  let inner (v : Fin 4) (i : Int) : Prop :=
    ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (log v) → differentPositions v i j
  letI (v : Fin 4) (i : Int) : Decidable (inner v i) := boundedForall 1 _ (differentPositions v i)
  letI (v : Fin 4) : Decidable (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log v) → inner v i) :=
    boundedForall 1 _ (inner v)
  change Decidable (∀ (v : Fin 4) (i j : Int), t.honest v = true → 1 ≤ i → i ≤ TSeq.len (log v) →
    1 ≤ j → j ≤ TSeq.len (log v) → differentPositions v i j)
  refine decidable_of_iff
    (∀ v : Fin 4, t.honest v = true → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log v) → inner v i) ?_
  exact ⟨fun h v i j hv hi hlen => h v hv i hi hlen j, fun h v hv i hi hlen j => h v i j hv hi hlen⟩

instance {n : Nat} [NeZero n] (t : FixtureFor n) (a b : Fin n) : Decidable (blockEarlier a b t) := by
  unfold blockEarlier
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (r : Int) (s : BlockSet) :
    Decidable (coinReady s r t) := by
  unfold coinReady
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (ps : Periods) (r : Int) :
    Decidable (leaderWait ps r t) := by
  unfold leaderWait asyncSlot
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (r : Int) (s : BlockSet) :
    Decidable (holdsLeader s r t) := by
  unfold holdsLeader candidate
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (ps : Periods) (r : Int) :
    Decidable (wantsShare ps r t) := by
  unfold wantsShare asyncSlot
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (ps : Periods) (b : Fin n) :
    Decidable (honestShares ps b t) := by
  unfold honestShares
  infer_instance

def witnessedCoin {n : Nat} (round : Fin n → Nat) (author : Fin n → Fin 4)
    (hasShare : Fin n → Int → Bool) (s : BlockSet) (wave r : Int) : Bool :=
  quorumOfAuthors author (List.finRange n) fun b =>
    decide (r + wave - 1 ≤ (round b : Int)) && contains s b && hasShare b r

section ReadVerification

-- Decide the shared predicates on the finite carriers and bounded intervals.
local instance {n : Nat} [NeZero n] (t : FixtureFor n) (r : Int) (l : Fin 4) (b : Fin n) :
    Decidable (candidate r l b t) := by
  unfold candidate
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (r : Int) (s : BlockSet) :
    Decidable (holdsVotes s r t) := by
  unfold holdsVotes
  dsimp only
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (ps : Periods) (r : Int) :
    Decidable (pacingReady s ps r t) := by
  unfold pacingReady
  infer_instance

instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (b : Fin n) :
    Decidable (coversReceived s b t) := by
  unfold coversReceived
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (r : Int) (l : Fin 4) (v b : Fin n) :
    Decidable (votesFor r l v b t) := by
  unfold votesFor
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (r w : Int) (l : Fin 4) :
    Decidable (blamed s r w l t) := by
  unfold blamed
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (r w : Int) (l : Fin 4) (b c : Fin n) :
    Decidable (certificate r w l b c t) := by
  unfold certificate
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (r w : Int) (l : Fin 4) (b : Fin n) :
    Decidable (direct s r w l b t) := by
  unfold direct
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (r w : Int) (l : Fin 4) (a b : Fin n) :
    Decidable (supportedBy s r w l a b t) := by
  unfold supportedBy
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (r boundary p : Int) : Decidable (controlSlot r boundary p t) := by
  unfold controlSlot
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (ps : Periods) (r : Int) : Decidable (asyncSlot ps r t) := by
  unfold asyncSlot
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (d : ReadTable (Fin n)) (floor hi boundary p a : Int) :
    Decidable (controlAnchor d floor hi boundary p a t) := by
  unfold controlAnchor
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (d : ReadTable (Fin n)) (floor hi a : Int) :
    Decidable (outputAnchor d floor hi a t) := by
  unfold outputAnchor
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (d : ReadTable (Fin n)) (r w : Int) (l : Fin 4) (a : Int) :
    Decidable (anchorVerdict s d r w l a t) := by
  unfold anchorVerdict
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (d : ReadTable (Fin n)) (r hi boundary p : Int) :
    Decidable (controlDecision s d r hi boundary p t) := by
  unfold controlDecision
  dsimp only
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (ps : Periods) (d : ReadTable (Fin n)) (r hi : Int) :
    Decidable (outputDecision s ps d r hi t) := by
  unfold outputDecision
  dsimp only
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (d : ReadTable (Fin n)) (lo hi boundary p : Int) :
    Decidable (controlReadValid s d lo hi boundary p t) := by
  unfold controlReadValid
  infer_instance

local instance {n : Nat} [NeZero n] (t : FixtureFor n) (s : BlockSet) (ps : Periods) (d : ReadTable (Fin n)) (lo hi : Int) :
    Decidable (outputReadValid s ps d lo hi t) := by
  unfold outputReadValid
  infer_instance

abbrev tables : Fixture where
  honest n := n != 0
  member q n := n != q
  author := blockAuthor
  roundOf b := blockRound b
  blockId b := b.val
  parent p b := decide (parentProp p b)
  ancestor p b := decide (ancestorProp p b)
  cone := history
  held := contains
  emptyView := emptyFor 172
  unionView := mergeFor 172
  viewTop := ceilingOf
  accepts n b := (n == 1 || n == 2) && ([68, 120, 168] : List Block).contains b
  initiallyProduced _ := true
  intervalWidth := 8
  maxPeriod := 4
  sequenceBound := 43
  ledgerBound := 172
  knownLeader := leaderAt
  coinLeader _ := 2
  asyncWave := fixtureAsyncWave
  instantCoin := true
  carriesCoinShare _ _ := true
  canarySpacing := 1
  periodCandidate p := rotatingPeriods.contains p
  replayCost := rotatingCosts
  replayBest b := bestReplayPeriod rotatingPeriods (rotatingCosts b)
  hysteresisPercent := 50
  controlTable s j p := readSlotsFor (roundsFor blockRound) blockAuthor
    (fun a b => decide (parentProp a b)) (fun a b => decide (ancestorProp a b))
    s (controlRounds 8 4 (ceilingOf s) j p) (fun _ => fixtureAsyncWave) (fun _ => 2)
  outputTable s ps first := readSlotsFor (roundsFor blockRound) blockAuthor
    (fun a b => decide (parentProp a b)) (fun a b => decide (ancestorProp a b))
    s (adaptiveRounds 8 (ceilingOf s) ps first)
    (fun r => if isAsync 8 ps r then fixtureAsyncWave else 3) (fun r => if isAsync 8 ps r then 2 else leaderAt r)
  verdict d r := (getVerdict d r).1
  winner d r := (getVerdict d r).2
  rank := getRank
  batch d r := d.commits.take (getRank d r).toNat

  controlChecked _ _ _ _ _ _ := false
  outputChecked _ _ _ _ _ := false

def addChecks {n : Nat} [NeZero n] (t : FixtureFor n) : FixtureFor n :=
  { t with
    controlChecked := fun s d lo hi boundary p => decide (controlReadValid s d lo hi boundary p t)
    outputChecked := fun s ps d lo hi => decide (outputReadValid s ps d lo hi t) }

@[irreducible] def checkControl (s : BlockSet) (d : Reading) (lo hi boundary p : Int) : Bool :=
  (addChecks tables).controlChecked s d lo hi boundary p

@[irreducible] def checkOutput (s : BlockSet) (ps : Periods) (d : Reading) (lo hi : Int) : Bool :=
  (addChecks tables).outputChecked s ps d lo hi

theorem checkControl_valid (s : BlockSet) (d : Reading) (lo hi boundary p : Int) :
    checkControl s d lo hi boundary p = true ↔ controlReadValid s d lo hi boundary p tables := by
  unfold checkControl addChecks
  exact Iff.of_eq (@decide_eq_true_eq (controlReadValid s d lo hi boundary p tables) inferInstance)

theorem checkOutput_valid (s : BlockSet) (ps : Periods) (d : Reading) (lo hi : Int) :
    checkOutput s ps d lo hi = true ↔ outputReadValid s ps d lo hi tables := by
  unfold checkOutput addChecks
  exact Iff.of_eq (@decide_eq_true_eq (outputReadValid s ps d lo hi tables) inferInstance)
end ReadVerification

abbrev theoryWithChecks (control : BlockSet → Reading → Int → Int → Int → Int → Bool)
    (output : BlockSet → Periods → Reading → Int → Int → Bool) : Fixture :=
  { tables with controlChecked := control, outputChecked := output }

abbrev configuredTheory : Fixture := theoryWithChecks checkControl checkOutput


theorem atRound_round (r : Nat) (n : Fin 4) (h : r < 43) :
    blockRound (atRound r n) = r := by
  simp only [blockRound, atRound, Nat.mod_eq_of_lt h]
  omega

theorem atRound_author (r : Nat) (n : Fin 4) : blockAuthor (atRound r n) = n := by
  apply Fin.ext
  simp only [blockAuthor, atRound]
  omega

theorem round_lt (b : Block) : blockRound b < 43 := by
  unfold blockRound
  omega

def fullParent (b : Block) : Block :=
  let r := blockRound b
  atRound (r - 1) (if leaderAt (r - 1) = 0 then leaderAt (r - 2) else 0)

theorem has_full_parent : ∀ b : Block, 1 < blockRound b →
    parentProp (fullParent b) b ∧
    (blockAuthor (fullParent b) = 0 ∨
      blockAuthor (fullParent b) = leaderAt (blockRound (fullParent b) - 1)) := by
  decide

set_option maxHeartbeats 12000000 in
theorem witnessesChecks
    (control : BlockSet → Reading → Int → Int → Int → Int → Bool)
    (output : BlockSet → Periods → Reading → Int → Int → Bool)
    (hControl : ∀ s d lo hi boundary p, control s d lo hi boundary p = true ↔
      controlReadValid s d lo hi boundary p tables)
    (hOutput : ∀ s ps d lo hi, output s ps d lo hi = true ↔ outputReadValid s ps d lo hi tables) :
    Assumptions Fixture (Fin 4) Block (Fin 4) BlockSet Periods Log Reading
      decision_IndT (theoryWithChecks control output) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact Int.natCast_nonneg _
  · intro b c h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  · intro b c _ _ _ ha hr
    have hAuth := congrArg Fin.val ha
    change b.val % 4 = c.val % 4 at hAuth
    have hRound := Int.ofNat_inj.mp hr
    unfold blockRound at hRound
    apply Fin.ext
    omega
  · change ∀ q : Fin 4, ∃ n : Fin 4, (n != q) = true
    decide
  · change ∀ q q' : Fin 4, ∃ n : Fin 4, (n != 0) = true ∧ (n != q) = true ∧ (n != q') = true
    decide
  · intro p b h
    have hp : parentProp p b := of_decide_eq_true h
    change (blockRound p : Int) < (blockRound b : Int)
    exact_mod_cast Nat.lt_of_succ_le (Nat.le_of_eq hp.1)
  · intro b hb
    have hb' : 0 < blockRound b := Int.ofNat_lt.mp hb
    refine ⟨leaderAt (blockRound b - 1), ?_⟩
    intro n hn
    have hr := atRound_round (blockRound b - 1) n (by have := round_lt b; omega)
    refine ⟨atRound (blockRound b - 1) n, ?_, ?_, atRound_author _ _⟩
    · apply decide_eq_true
      refine ⟨by omega, Or.inr (Or.inr ?_)⟩
      rw [atRound_author]
      simpa [theoryWithChecks, tables] using hn
    · change (blockRound (atRound (blockRound b - 1) n) : Int) + 1 = blockRound b
      omega
  · intro b hb
    have hb' : 0 < blockRound b := Int.ofNat_lt.mp hb
    have hr := atRound_round (blockRound b - 1) (blockAuthor b) (by have := round_lt b; omega)
    refine ⟨atRound (blockRound b - 1) (blockAuthor b), ?_, ?_, atRound_author _ _⟩
    · apply decide_eq_true
      refine ⟨by omega, ?_⟩
      rw [atRound_author]
      by_cases h : blockAuthor b = leaderAt (blockRound b - 1)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · change (blockRound (atRound (blockRound b - 1) (blockAuthor b)) : Int) + 1 = blockRound b
      omega
  · intro b
    exact decide_eq_true (Or.inl rfl)
  · intro a p b hap hpb
    have hp : parentProp p b := of_decide_eq_true hpb
    rcases (of_decide_eq_true hap : ancestorProp a p) with h | h | h
    · exact decide_eq_true (Or.inr (Or.inl (h ▸ hp)))
    · exact decide_eq_true (Or.inr (Or.inr (by have := hp.1; have := h.1; omega)))
    · exact decide_eq_true (Or.inr (Or.inr (by have := hp.1; omega)))
  · intro a b hab hne
    rcases (of_decide_eq_true hab : ancestorProp a b) with h | h | h
    · exact (hne h).elim
    · exact ⟨a, decide_eq_true h, decide_eq_true (Or.inl rfl)⟩
    · obtain ⟨hp, hall⟩ := has_full_parent b (by omega)
      refine ⟨fullParent b, decide_eq_true hp, decide_eq_true ?_⟩
      have hround := hp.1
      by_cases heq : blockRound a + 1 = blockRound (fullParent b)
      · exact Or.inr (Or.inl ⟨heq, hall.elim Or.inl (Or.inr ∘ Or.inl)⟩)
      · exact Or.inr (Or.inr (by omega))
  · intro a b hab hne
    change (blockRound a : Int) < (blockRound b : Int)
    rcases (of_decide_eq_true hab : ancestorProp a b) with h | h | h
    · exact (hne h).elim
    · have := h.1
      omega
    · omega
  · intro b a
    simp [contains, history, a.isLt]
  · intro b
    simp [contains, emptyFor, b.isLt]
  · intro s t b
    simp [contains, mergeFor, b.isLt]
  · intro s
    exact Int.natCast_nonneg _
  · intro s b hb
    change (blockRound b : Int) ≤ ceilingOf s
    have hmem : blockRound b ∈ ((List.finRange 172).filter (contains s)).map blockRound := by
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨by simp, hb⟩, rfl⟩
    unfold ceilingOf ceilingFor
    generalize hm : (((List.finRange 172).filter (contains s)).map blockRound).max? = m
    cases m with
    | none => simp [List.max?_eq_none_iff.mp hm] at hmem
    | some h => exact_mod_cast (List.max?_eq_some_iff.mp hm).2 _ hmem
  · intro s hs
    change 0 < ceilingOf s at hs
    unfold ceilingOf ceilingFor at hs
    generalize hm : (((List.finRange 172).filter (contains s)).map blockRound).max? = m at hs
    cases m with
    | none => simp at hs
    | some h =>
      obtain ⟨b, hb, hr⟩ := List.mem_map.mp (List.max?_mem hm)
      refine ⟨b, (List.mem_filter.mp hb).2, ?_⟩
      change (blockRound b : Int) = ceilingOf s
      simp [ceilingOf, ceilingFor, hm, hr]
  · change (0 : Int) < 43
    decide
  · intro b
    change (blockRound b : Int) < 43
    exact_mod_cast round_lt b
  · change (0 : Int) < 4 ∧ (4 : Int) ≤ 8
    decide
  · intro p hp
    change rotatingPeriods.contains p = true at hp
    change 1 ≤ p ∧ p ≤ (4 : Int) ∧ (4 : Int) % p = 0
    simp [rotatingPeriods] at hp
    rcases hp with heq | heq | heq <;> subst p <;> decide
  · change rotatingPeriods.contains 1 = true ∧ rotatingPeriods.contains 4 = true
    decide
  · change 0 ≤ (50 : Int) ∧ (50 : Int) < 100
    decide
  · change (5 : Int) = 4 ∨ (5 : Int) = 5
    decide
  · change 0 ≤ (1 : Int) ∧ ((1 : Int) = 0 ∨ (1 : Int) % 2 = 1)
    decide
  · exact LawfulTSeq.len_empty
  · intro s p _ _ _ _
    exact LawfulTSeq.len_append s p
  · intro s p i _ _ _ hi hlen
    exact LawfulTSeq.nth_append_lt s p i hi hlen
  · intro s p _ _ _ _
    exact LawfulTSeq.nth_append_last s p
  · exact LawfulTSeq.len_empty
  · intro s t _ _ _
    exact LawfulTSeq.len_concat s t
  · intro s t i _ hi hlen
    exact LawfulTSeq.nth_concat_left s t i hi hlen
  · intro s t i _ hi hlen
    exact LawfulTSeq.nth_concat_right s t i hi hlen

  · exact hControl
  · exact hOutput
  · intro _ _ _ _
    rfl
  · intro s b _ _
    exact LawfulTSeq.len_append s b
  · intro s b i _ hlo hhi
    exact LawfulTSeq.nth_append_lt s b i hlo hhi
  · intro s b _ _
    exact LawfulTSeq.nth_append_last s b

theorem witness :
    Assumptions Fixture (Fin 4) Block (Fin 4) BlockSet Periods Log Reading
      decision_IndT configuredTheory :=
  witnessesChecks checkControl checkOutput checkControl_valid checkOutput_valid

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions Fixture (Fin 4) Block (Fin 4) BlockSet Periods Log Reading
      decision_IndT configuredTheory) :=
  ⟨witness⟩

/-- The finite DAG from upstream `ByzantineFloor`. Blocks 28 and 29
    equivocate with blocks 0 and 12, respectively. -/
abbrev ForkBlock := Fin 30
abbrev ForkLog := List ForkBlock
abbrev ForkReading := ReadTable ForkBlock

def forkRound (b : ForkBlock) : Nat :=
  if b.val = 28 then 0 else if b.val = 29 then 3 else b.val / 4

def forkAuthor (b : ForkBlock) : Fin 4 :=
  if 28 ≤ b.val then 0 else ⟨b.val % 4, by omega⟩

def forkOmits (p b : ForkBlock) : Bool :=
  let r := forkRound b
  let a := forkAuthor b
  let firstBranch := a == 1 || a == 3
  (r == 1 && (if firstBranch then p == 28 else p == 0)) ||
    (r == 4 && (if firstBranch then p == 29 else p == 12))

-- The executable pacing fixture hides the known leader in block 26's
-- previous round. The unmodified upstream DAG is retained for decision parity.
def forkPrevious (paced : Bool) (p b : ForkBlock) : Bool :=
  (forkRound p + 1 == forkRound b) && !forkOmits p b &&
    !(paced && p == 21 && b == 26)

def forkAncestor (paced : Bool) (p b : ForkBlock) : Bool :=
  (p == b) || forkPrevious paced p b || decide (forkRound p + 1 < forkRound b)

def forkParent (paced : Bool) (p b : ForkBlock) : Bool :=
  let own := Fin.ofNat 30 (4 * (forkRound b - 1) + (forkAuthor b).val)
  forkPrevious paced p b ||
    (paced && forkAuthor b != 0 && decide (forkRound p + 1 < forkRound b) &&
      !forkAncestor paced p own)

def forkInitial (b : ForkBlock) : Bool := decide (forkRound b ≤ 2)

def forkKnown (r : Int) : Fin 4 := if r % 3 = 0 then 0 else 1

def forkCoin (_ : Int) : Fin 4 := 1

def forkCeiling := ceilingFor forkRound

def forkSlots := roundsFor forkRound

def forkPeriods : List Int := [1, 2]

def forkScores (paced : Bool) (pivot : ForkBlock) : List (Int × Rat) :=
  forkPeriods.map fun p =>
    (p, replayScore forkSlots forkRound forkAuthor (forkParent paced) (forkAncestor paced)
      forkKnown fixtureAsyncWave 1 4 p.toNat pivot)

def forkCosts (paced : Bool) (pivot : ForkBlock) : Int → Int := scoreAt (scaleScores (forkScores paced pivot))

def forkShare (b : ForkBlock) (r : Int) : Bool :=
  decide (1 ≤ r) && r % 2 == 0 && (forkRound b : Int) == r + fixtureAsyncWave - 1

abbrev forkTables (instant paced : Bool) : FixtureFor 30 where
  honest n := n != 0
  member q n := n != q
  author := forkAuthor
  roundOf b := forkRound b
  blockId b := b.val
  parent := forkParent paced
  ancestor := forkAncestor paced
  cone b := Array.ofFn (fun p => forkAncestor paced p b)
  held := contains
  emptyView := emptyFor 30
  unionView := mergeFor 30
  viewTop := forkCeiling
  accepts _ b := decide (2 ≤ forkRound b)
  initiallyProduced := forkInitial
  intervalWidth := 4
  maxPeriod := 2
  sequenceBound := 7
  ledgerBound := 30
  knownLeader := forkKnown
  coinLeader := forkCoin
  asyncWave := fixtureAsyncWave
  instantCoin := instant
  carriesCoinShare := forkShare
  canarySpacing := 1
  periodCandidate p := forkPeriods.contains p
  replayCost := forkCosts paced
  replayBest b := bestReplayPeriod forkPeriods (forkCosts paced b)
  hysteresisPercent := 10
  controlTable s j p := readSlotsFor forkSlots forkAuthor (forkParent paced) (forkAncestor paced)
    s (controlRounds 4 2 (forkCeiling s) j p) (fun _ => fixtureAsyncWave) forkCoin
    (fun r => instant || witnessedCoin forkRound forkAuthor forkShare s fixtureAsyncWave r)
  outputTable s ps first := readSlotsFor forkSlots forkAuthor (forkParent paced) (forkAncestor paced)
    s (adaptiveRounds 4 (forkCeiling s) ps first)
    (fun r => if isAsync 4 ps r then fixtureAsyncWave else 3)
    (fun r => if isAsync 4 ps r then forkCoin r else forkKnown r)
    (fun r => instant || !decide (isAsync 4 ps r) || witnessedCoin forkRound forkAuthor forkShare s fixtureAsyncWave r)
  verdict d r := (getVerdict d r).1
  winner d r := (getVerdict d r).2
  rank := getRank
  batch d r := d.commits.take (getRank d r).toNat
  controlChecked _ _ _ _ _ _ := false
  outputChecked _ _ _ _ _ := false

abbrev forkTheory : FixtureFor 30 := addChecks (forkTables false true)

-- The upstream decision relation treats the common coin as already given.
abbrev forkReferenceTheory : FixtureFor 30 := addChecks (forkTables true false)

-- The finite parent and ancestor claims are checked against exactly the table
-- used for extraction. Operational and sequence laws are proved pointwise.
set_option maxHeartbeats 16000000 in
theorem forkWitness (instant paced : Bool) :
    Assumptions (FixtureFor 30) (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading
      decision_IndT (addChecks (forkTables instant paced)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact Int.natCast_nonneg _
  · intro b c h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  · change ∀ b c : ForkBlock, forkInitial b = true → forkInitial c = true →
      (forkAuthor b != 0) = true → forkAuthor b = forkAuthor c →
      (forkRound b : Int) = (forkRound c : Int) → b = c
    decide
  · change ∀ q : Fin 4, ∃ n : Fin 4, (n != q) = true
    decide
  · change ∀ q q' : Fin 4, ∃ n : Fin 4, (n != 0) = true ∧ (n != q) = true ∧ (n != q') = true
    decide
  · change ∀ p b : ForkBlock, forkParent paced p b = true → (forkRound p : Int) < forkRound b
    cases paced <;> decide
  · change ∀ b : ForkBlock, (0 : Int) < forkRound b → ∃ q : Fin 4,
      ∀ n : Fin 4, (n != q) = true → ∃ p : ForkBlock,
        forkParent paced p b = true ∧ (forkRound p : Int) + 1 = forkRound b ∧ forkAuthor p = n
    cases paced <;> decide
  · change ∀ b : ForkBlock, (0 : Int) < forkRound b → ∃ p : ForkBlock,
      forkParent paced p b = true ∧ (forkRound p : Int) + 1 = forkRound b ∧ forkAuthor p = forkAuthor b
    cases paced <;> decide
  · change ∀ b : ForkBlock, forkAncestor paced b b = true
    cases paced <;> decide
  · change ∀ a p b : ForkBlock, forkAncestor paced a p = true → forkParent paced p b = true →
      forkAncestor paced a b = true
    cases paced <;> decide
  · change ∀ a b : ForkBlock, forkAncestor paced a b = true → a ≠ b → ∃ p : ForkBlock,
      forkParent paced p b = true ∧ forkAncestor paced a p = true
    cases paced <;> decide
  · change ∀ a b : ForkBlock, forkAncestor paced a b = true → a ≠ b →
      (forkRound a : Int) < forkRound b
    cases paced <;> decide
  · intro b a
    simp [contains, a.isLt]
  · intro b
    simp [contains, emptyFor, b.isLt]
  · intro s t b
    simp [contains, mergeFor, b.isLt]
  · intro s
    exact Int.natCast_nonneg _
  · intro s b hb
    change (forkRound b : Int) ≤ forkCeiling s
    have hmem : forkRound b ∈ ((List.finRange 30).filter (contains s)).map forkRound :=
      List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨by simp, hb⟩, rfl⟩
    unfold forkCeiling ceilingFor
    generalize hm : (((List.finRange 30).filter (contains s)).map forkRound).max? = m
    cases m with
    | none => simp [List.max?_eq_none_iff.mp hm] at hmem
    | some h => exact_mod_cast (List.max?_eq_some_iff.mp hm).2 _ hmem
  · intro s hs
    change 0 < forkCeiling s at hs
    unfold forkCeiling ceilingFor at hs
    generalize hm : (((List.finRange 30).filter (contains s)).map forkRound).max? = m at hs
    cases m with
    | none => simp at hs
    | some h =>
      obtain ⟨b, hb, hr⟩ := List.mem_map.mp (List.max?_mem hm)
      refine ⟨b, (List.mem_filter.mp hb).2, ?_⟩
      change (forkRound b : Int) = forkCeiling s
      simp [forkCeiling, ceilingFor, hm, hr]
  · change (0 : Int) < 7
    decide
  · change ∀ b : ForkBlock, (forkRound b : Int) < 7
    decide
  · change (0 : Int) < 2 ∧ (2 : Int) ≤ 4
    decide
  · intro p hp
    change forkPeriods.contains p = true at hp
    change 1 ≤ p ∧ p ≤ (2 : Int) ∧ (2 : Int) % p = 0
    simp [forkPeriods] at hp
    rcases hp with heq | heq <;> subst p <;> decide
  · change forkPeriods.contains 1 = true ∧ forkPeriods.contains 2 = true
    decide
  · change 0 ≤ (10 : Int) ∧ (10 : Int) < 100
    decide
  · change (5 : Int) = 4 ∨ (5 : Int) = 5
    decide
  · change 0 ≤ (1 : Int) ∧ ((1 : Int) = 0 ∨ (1 : Int) % 2 = 1)
    decide
  · exact LawfulTSeq.len_empty
  · intro s p _ _ _ _
    exact LawfulTSeq.len_append s p
  · intro s p i _ _ _ hi hlen
    exact LawfulTSeq.nth_append_lt s p i hi hlen
  · intro s p _ _ _ _
    exact LawfulTSeq.nth_append_last s p
  · exact LawfulTSeq.len_empty
  · intro s t _ _ _
    exact LawfulTSeq.len_concat s t
  · intro s t i _ hi hlen
    exact LawfulTSeq.nth_concat_left s t i hi hlen
  · intro s t i _ hi hlen
    exact LawfulTSeq.nth_concat_right s t i hi hlen
  · intro s d lo hi boundary p
    change (addChecks (forkTables instant paced)).controlChecked s d lo hi boundary p = true ↔
      controlReadValid s d lo hi boundary p (forkTables instant paced)
    unfold addChecks
    simp only [decide_eq_true_eq]
  · intro s ps d lo hi
    change (addChecks (forkTables instant paced)).outputChecked s ps d lo hi = true ↔
      outputReadValid s ps d lo hi (forkTables instant paced)
    unfold addChecks
    simp only [decide_eq_true_eq]
  · change ∀ p b : ForkBlock, forkInitial b = true → forkParent paced p b = true → forkInitial p = true
    cases paced <;> decide
  · intro s b _ _
    exact LawfulTSeq.len_append s b
  · intro s b i _ hlo hhi
    exact LawfulTSeq.nth_append_lt s b i hlo hhi
  · intro s b _ _
    exact LawfulTSeq.nth_append_last s b


instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (FixtureFor 30) (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading
      decision_IndT forkTheory) :=
  ⟨forkWitness false true⟩

end SteelheadValidation
