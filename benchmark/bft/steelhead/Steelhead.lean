import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences

/-! Steelhead at the authenticated DAG interface (Mysticeti/Mahi-Mahi).
    The theory fixes possible signed blocks; production and receipt are state.
    All certificates and decisions use a receiver's local causal view. -/
veil module SteelheadConcrete

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

type validator
type block
type quorum
type blockSet
type periodSeq
type logSeq
type reading

enum decision = { waiting, skipped, committed }
open TLA
instantiate ps : TSeq Int periodSeq
instantiate ls : TSeq block logSeq

immutable relation honest : validator → Bool
immutable relation member : quorum → validator → Bool
immutable function author : block → validator
immutable function roundOf : block → Int
immutable function blockId : block → Int
immutable relation parent : block → block → Bool
immutable relation ancestor : block → block → Bool
immutable function cone : block → blockSet
immutable relation held : blockSet → block → Bool
immutable individual emptyView : blockSet
immutable function unionView : blockSet → blockSet → blockSet
immutable function viewTop : blockSet → Int
immutable relation accepts : validator → block → Bool
immutable relation initiallyProduced : block → Bool

immutable individual intervalWidth : Int
immutable individual maxPeriod : Int
-- An execution parameter larger than the DAG's highest round.
immutable individual sequenceBound : Int
immutable individual ledgerBound : Int
immutable function knownLeader : Int → validator
immutable function coinLeader : Int → validator
immutable individual asyncWave : Int
immutable individual instantCoin : Bool
immutable relation carriesCoinShare : block → Int → Bool
immutable individual canarySpacing : Int
immutable relation periodCandidate : Int → Bool
immutable function replayCost : block → Int → Int
immutable function replayBest : block → Int → Int
immutable individual hysteresisPercent : Int

-- Executable witnesses for the finite backward reading. The actions constrain
-- the relevant entries with the same local decision equations on every read.
immutable function controlTable : blockSet → Int → Int → reading
immutable function outputTable : blockSet → periodSeq → Int → reading
immutable function verdict : reading → Int → decision
immutable function winner : reading → Int → block
immutable function rank : reading → Int → Int
immutable function batch : reading → Int → logSeq
immutable relation controlChecked : blockSet → reading → Int → Int → Int → Int → Bool
immutable relation outputChecked : blockSet → periodSeq → reading → Int → Int → Bool

relation produced : block → Bool
function view : validator → blockSet
function periods : validator → periodSeq
function agreedNext : validator → Int
function agreedLast : validator → Int
function outputNext : validator → Int
function outputLog : validator → logSeq
function waitedThrough : validator → Int
function ledgerNext : validator → Int
function ledger : validator → logSeq
relation emitted : validator → block → Bool

#gen_state

assumption [nonnegative_rounds] ∀ b, 0 ≤ roundOf b
assumption [unique_block_ids] ∀ b c, blockId b = blockId c → b = c
assumption [initial_honest_no_equivocation] ∀ b c,
  initiallyProduced b → initiallyProduced c →
  honest (author b) → author b = author c → roundOf b = roundOf c → b = c
assumption [quorum_nonempty] ∀ q, ∃ n, member q n
assumption [honest_quorum_intersection] ∀ q q', ∃ n,
  honest n ∧ member q n ∧ member q' n
assumption [parent_round] ∀ p b, parent p b → roundOf p < roundOf b
assumption [parent_quorum] ∀ b, 0 < roundOf b → ∃ q,
  ∀ n, member q n → ∃ p, parent p b ∧ roundOf p + 1 = roundOf b ∧ author p = n
assumption [self_parent] ∀ b, 0 < roundOf b → ∃ p,
  parent p b ∧ roundOf p + 1 = roundOf b ∧ author p = author b
assumption [ancestor_refl] ∀ b, ancestor b b
assumption [ancestor_step] ∀ a p b, ancestor a p → parent p b → ancestor a b
assumption [ancestor_unroll] ∀ a b, ancestor a b → a ≠ b → ∃ p, parent p b ∧ ancestor a p
assumption [ancestor_round] ∀ a b, ancestor a b → a ≠ b → roundOf a < roundOf b
assumption [cone_membership] ∀ b a, held (cone b) a ↔ ancestor a b
assumption [empty_view] ∀ b, ¬ held emptyView b
assumption [union_membership] ∀ (s t : blockSet) b, held (unionView s t) b ↔ held s b ∨ held t b
assumption [view_top_nonnegative] ∀ s, 0 ≤ viewTop s
assumption [view_top_bound] ∀ s b, held s b → roundOf b ≤ viewTop s
assumption [view_top_attained] ∀ s, 0 < viewTop s → ∃ b, held s b ∧ roundOf b = viewTop s

assumption [sequence_bound] 0 < sequenceBound
assumption [dag_bounded] ∀ b, roundOf b < sequenceBound
assumption [period_bounds] 0 < maxPeriod ∧ maxPeriod ≤ intervalWidth
assumption [candidate_bounds] ∀ (p : Int), periodCandidate p →
  1 ≤ p ∧ p ≤ maxPeriod ∧ maxPeriod % p = 0
assumption [candidate_extremes] periodCandidate 1 ∧ periodCandidate maxPeriod
assumption [hysteresis_bounds] 0 ≤ hysteresisPercent ∧ hysteresisPercent < 100
assumption [wave_bounds] asyncWave = 4 ∨ asyncWave = 5
assumption [canary_bounds] 0 ≤ canarySpacing ∧ (canarySpacing = 0 ∨ canarySpacing % 2 = 1)
assumption [period_empty] TSeq.len (TSeq.empty : periodSeq) = 0
assumption [period_append_length] ∀ (s : periodSeq) (p : Int),
  1 ≤ p → p ≤ maxPeriod → 0 ≤ TSeq.len s → TSeq.len s < sequenceBound →
  TSeq.len (TSeq.append s p) = TSeq.len s + 1
assumption [period_append_earlier] ∀ (s : periodSeq) (p i : Int),
  1 ≤ p → p ≤ maxPeriod → TSeq.len s < sequenceBound → 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s p) i = TSeq.nth s i
assumption [period_append_last] ∀ (s : periodSeq) (p : Int),
  1 ≤ p → p ≤ maxPeriod → 0 ≤ TSeq.len s → TSeq.len s < sequenceBound →
  TSeq.nth (TSeq.append s p) (TSeq.len s + 1) = p
assumption [log_empty] TSeq.len (TSeq.empty : logSeq) = 0
assumption [log_concat_length] ∀ (s t : logSeq),
  0 ≤ TSeq.len s → 0 ≤ TSeq.len t → TSeq.len s + TSeq.len t ≤ sequenceBound →
  TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [log_concat_left] ∀ (s t : logSeq) (i : Int), TSeq.len s + TSeq.len t ≤ sequenceBound →
  1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [log_concat_right] ∀ (s t : logSeq) (i : Int), TSeq.len s + TSeq.len t ≤ sequenceBound →
  TSeq.len s < i →
  i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)

theory ghost relation candidate (r : Int) (l : validator) (b : block) :=
  roundOf b = r ∧ author b = l

theory ghost relation votesFor (r : Int) (l : validator) (v b : block) :=
  candidate r l b ∧ ancestor b v ∧
  (∀ c, candidate r l c → ancestor c v → blockId b ≤ blockId c)

theory ghost relation blamed (s : blockSet) (r w : Int) (l : validator) :=
  ∃ q, ∀ n, member q n → ∃ v,
    held s v ∧ roundOf v = r + w - 2 ∧ author v = n ∧
    (∀ b, candidate r l b → ¬ ancestor b v)

theory ghost relation certificate (r w : Int) (l : validator) (b c : block) :=
  roundOf c = r + w - 1 ∧
  (∃ q, ∀ n, member q n → ∃ v,
    parent v c ∧ roundOf v = r + w - 2 ∧ author v = n ∧ votesFor r l v b)

theory ghost relation direct (s : blockSet) (r w : Int) (l : validator) (b : block) :=
  candidate r l b ∧ (∃ q, ∀ n, member q n → ∃ c,
    held s c ∧ author c = n ∧ certificate r w l b c)

theory ghost relation supportedBy (s : blockSet) (r w : Int) (l : validator) (a b : block) :=
  candidate r l b ∧ (∃ c, held s c ∧ ancestor c a ∧ certificate r w l b c)

theory ghost relation controlSlot (r boundary p : Int) :=
  r % (if r ≤ boundary then p else maxPeriod) = 0

theory ghost relation asyncSlot (ps : periodSeq) (r : Int) :=
  r % TSeq.nth ps ((r - 1) / intervalWidth + 1) = 0

theory ghost relation coinReady (s : blockSet) (r : Int) :=
  instantCoin ∨ (∃ q, ∀ n, member q n → ∃ b,
    held s b ∧ r + asyncWave - 1 ≤ roundOf b ∧ author b = n ∧ carriesCoinShare b r)

theory ghost relation wantsShare (ps : periodSeq) (r : Int) :=
  r % maxPeriod = 0 ∨ (r ≤ TSeq.len ps * intervalWidth ∧ asyncSlot ps r)

theory ghost relation honestShares (ps : periodSeq) (b : block) :=
  ∀ r : Int, 1 ≤ r → r ≤ roundOf b - asyncWave + 1 →
    (carriesCoinShare b r → wantsShare ps r) ∧
    (wantsShare ps r → carriesCoinShare b r ∨ ∃ a,
      ancestor a b ∧ author a = author b ∧ r + asyncWave - 1 ≤ roundOf a ∧
      roundOf a < roundOf b ∧ carriesCoinShare a r)

theory ghost relation leaderWait (ps : periodSeq) (r : Int) :=
  1 ≤ r ∧ ((0 < canarySpacing ∧ r % canarySpacing = 0) ∨
    (r ≤ TSeq.len ps * intervalWidth ∧ ¬ asyncSlot ps r))

theory ghost relation holdsLeader (s : blockSet) (r : Int) :=
  ∃ b, held s b ∧ candidate r (knownLeader r) b

theory ghost relation holdsVotes (s : blockSet) (r : Int) :=
  let l := knownLeader r
  ∃ b q, candidate r l b ∧ (∀ n, member q n → ∃ v,
    held s v ∧ roundOf v = r + 1 ∧ author v = n ∧ votesFor r l v b)

theory ghost relation pacingReady (s : blockSet) (ps : periodSeq) (r : Int) :=
  (leaderWait ps (r - 1) → holdsLeader s (r - 1)) ∧
    (leaderWait ps (r - 2) → leaderWait ps (r - 1) → holdsVotes s (r - 2))

theory ghost relation coversReceived (s : blockSet) (b : block) :=
  ∀ c, held s c → roundOf c < roundOf b →
    parent c b ∨ ∃ own, parent own b ∧ roundOf own + 1 = roundOf b ∧
      author own = author b ∧ ancestor c own

theory ghost relation controlAnchor (d : reading) (floor hi boundary p a : Int) :=
  floor ≤ a ∧ a ≤ hi ∧ controlSlot a boundary p ∧ verdict d a = committed ∧
  (∀ k : Int, floor ≤ k → k ≤ a - 1 → controlSlot k boundary p → verdict d k = skipped)

theory ghost relation outputAnchor (d : reading) (floor hi a : Int) :=
  floor ≤ a ∧ a ≤ hi ∧ verdict d a = committed ∧
  (∀ k : Int, floor ≤ k → k ≤ a - 1 → verdict d k = skipped)

theory ghost relation anchorVerdict (s : blockSet) (d : reading) (r w : Int) (l : validator) (a : Int) :=
  ((∃ b, supportedBy s r w l (winner d a) b) →
    verdict d r = committed ∧ supportedBy s r w l (winner d a) (winner d r) ∧
    (∀ b, supportedBy s r w l (winner d a) b → blockId (winner d r) ≤ blockId b)) ∧
  ((¬ ∃ b, supportedBy s r w l (winner d a) b) → verdict d r = skipped)

theory ghost relation controlDecision (s : blockSet) (d : reading) (r hi boundary p : Int) :=
  let l := coinLeader r
  let directWin := ∃ b, direct s r asyncWave l b
  (¬ coinReady s r → verdict d r = waiting) ∧
  (coinReady s r →
    (directWin → verdict d r = committed ∧ direct s r asyncWave l (winner d r) ∧
      (∀ b, direct s r asyncWave l b → blockId (winner d r) ≤ blockId b)) ∧
    (¬ directWin →
      (blamed s r asyncWave l → verdict d r = skipped) ∧
      (¬ blamed s r asyncWave l →
        ((¬ ∃ a : Int, r + asyncWave ≤ a ∧ a ≤ hi ∧ controlAnchor d (r + asyncWave) hi boundary p a) →
          verdict d r = waiting) ∧
        (∀ a : Int, r + asyncWave ≤ a → a ≤ hi → controlAnchor d (r + asyncWave) hi boundary p a →
          anchorVerdict s d r asyncWave l a))))

theory ghost relation outputDecision (s : blockSet) (ps : periodSeq) (d : reading) (r hi : Int) :=
  let w : Int := if asyncSlot ps r then asyncWave else 3
  let l := if asyncSlot ps r then coinLeader r else knownLeader r
  let directWin := ∃ b, direct s r w l b
  let available := ¬ asyncSlot ps r ∨ coinReady s r
  (¬ available → verdict d r = waiting) ∧
  (available →
    (directWin → verdict d r = committed ∧ direct s r w l (winner d r) ∧
      (∀ b, direct s r w l b → blockId (winner d r) ≤ blockId b)) ∧
    (¬ directWin →
      (blamed s r w l → verdict d r = skipped) ∧
      (¬ blamed s r w l →
        ((¬ ∃ a : Int, r + w ≤ a ∧ a ≤ hi ∧ outputAnchor d (r + w) hi a) →
          verdict d r = waiting) ∧
        (∀ a : Int, r + w ≤ a → a ≤ hi → outputAnchor d (r + w) hi a →
          anchorVerdict s d r w l a))))

theory ghost relation controlReadValid (s : blockSet) (d : reading)
    (lo hi boundary p : Int) :=
  ∀ r : Int, lo ≤ r → r ≤ hi → controlSlot r boundary p → controlDecision s d r hi boundary p

theory ghost relation outputReadValid (s : blockSet) (ps : periodSeq) (d : reading)
    (lo hi : Int) :=
  ∀ r : Int, lo ≤ r → r ≤ hi → outputDecision s ps d r hi

theory ghost function outputTop (s : blockSet) (ps : periodSeq) : Int :=
  if viewTop s ≤ TSeq.len ps * intervalWidth then viewTop s else TSeq.len ps * intervalWidth

attribute [local smtSimp]
  candidate votesFor blamed certificate direct supportedBy controlSlot asyncSlot coinReady wantsShare
  honestShares leaderWait holdsLeader holdsVotes pacingReady coversReceived controlAnchor
  outputAnchor anchorVerdict controlDecision outputDecision controlReadValid outputReadValid outputTop

-- These are executable decisions of the two bounded formulas.
assumption [control_check] ∀ s d (lo hi boundary p : Int),
  controlChecked s d lo hi boundary p ↔ controlReadValid s d lo hi boundary p
assumption [output_check] ∀ s ps d (lo hi : Int),
  outputChecked s ps d lo hi ↔ outputReadValid s ps d lo hi
assumption [initial_parent_closure] ∀ p b, initiallyProduced b → parent p b → initiallyProduced p

-- The ledger orders each leader's newly delivered causal history by round and
-- block ID. The sequence laws apply up to the finite block capacity.
assumption [ledger_append_length] ∀ (s : logSeq) b,
  0 ≤ TSeq.len s → TSeq.len s < ledgerBound → TSeq.len (TSeq.append s b) = TSeq.len s + 1
assumption [ledger_append_earlier] ∀ (s : logSeq) b (i : Int),
  TSeq.len s < ledgerBound → 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s b) i = TSeq.nth s i
assumption [ledger_append_last] ∀ (s : logSeq) b,
  0 ≤ TSeq.len s → TSeq.len s < ledgerBound → TSeq.nth (TSeq.append s b) (TSeq.len s + 1) = b

theory ghost relation betterPeriod (pivot : block) (current a b : Int) :=
  replayCost pivot a < replayCost pivot b ∨
    (replayCost pivot a = replayCost pivot b ∧ a ≠ b ∧
      (a = current ∨ (b ≠ current ∧ b < a)))

theory ghost relation replayMinimum (pivot : block) (current best : Int) :=
  periodCandidate best ∧
    (∀ p : Int, 1 ≤ p → p ≤ maxPeriod → periodCandidate p → ¬ betterPeriod pivot current p best)

theory ghost relation replayImproves (pivot : block) (current best : Int) :=
  100 * replayCost pivot best < (100 - hysteresisPercent) * replayCost pivot current

theory ghost relation blockEarlier (a b : block) :=
  roundOf a < roundOf b ∨ (roundOf a = roundOf b ∧ blockId a < blockId b)

attribute [local smtSimp] blockEarlier betterPeriod replayMinimum replayImproves

after_init {
  produced B := initiallyProduced B
  view N := emptyView
  periods N := TSeq.append (TSeq.empty : periodSeq) maxPeriod
  agreedNext N := (1 : Int)
  agreedLast N := (0 : Int)
  outputNext N := (1 : Int)
  outputLog N := TSeq.empty
  waitedThrough N := (0 : Int)
  ledgerNext N := (1 : Int)
  ledger N := TSeq.empty
  emitted N B := false
}

-- A block's signature fixes its author, round, and parents. The honest
-- author can produce it only after receiving all of those parents.
action LeaderTimeout (b : block) {
  let n := author b
  let r := roundOf b
  require honest n
  require ¬ produced b
  require waitedThrough n < r
  require ∀ c, produced c → author c = n → roundOf c ≠ r
  require ∀ p, parent p b → produced p ∧ held (view n) p
  require ¬ pacingReady (view n) (periods n) r
  waitedThrough n := r
}

action Propose (b : block) {
  let n := author b
  require honest n
  require ¬ produced b
  require ∀ c, produced c → author c = n → roundOf c ≠ roundOf b
  require ∀ p, parent p b → produced p ∧ held (view n) p
  require coversReceived (view n) b
  require instantCoin ∨ honestShares (periods n) b
  require pacingReady (view n) (periods n) (roundOf b) ∨ roundOf b ≤ waitedThrough n
  produced b := true
}

action ByzPropose (b : block) {
  require ¬ honest (author b)
  require ¬ produced b
  require ∀ p, parent p b → produced p
  produced b := true
}

action Deliver (n : validator) (tip : block) {
  require honest n
  require accepts n tip
  require produced tip
  let incoming := cone tip
  require ∃ b, held incoming b ∧ ¬ held (view n) b
  view n := unionView (view n) incoming
}

action ScanInterval (n : validator) {
  require honest n
  let ps := periods n
  require 1 ≤ TSeq.len ps ∧ TSeq.len ps < sequenceBound
  let j := (TSeq.len ps - 1 : Int)
  let p := TSeq.nth ps (j + 1)
  require 1 ≤ p ∧ p ≤ maxPeriod ∧ periodCandidate p
  let boundary := ((j + 1) * intervalWidth : Int)
  let lo := (j * intervalWidth + 1 : Int)
  let s := view n
  let hi := (if viewTop s ≤ boundary then boundary else viewTop s : Int)
  let d := controlTable s j p
  require controlChecked s d lo hi boundary p
  let stop : Int :| lo ≤ stop ∧ stop ≤ boundary + 1 ∧
    (stop ≤ boundary → controlSlot stop boundary p ∧ verdict d stop ≠ skipped) ∧
    (∀ r : Int, lo ≤ r → r ≤ stop - 1 → controlSlot r boundary p → verdict d r = skipped)
  if stop = boundary + 1 then
    periods n := TSeq.append ps p
  else
    require verdict d stop = committed
    let pivot := winner d stop
    let v := cone pivot
    let first := agreedNext n
    let top := outputTop v ps
    let upper := (if first ≤ top then top + 1 else first : Int)
    let adv := outputTable v ps first
    require outputChecked v ps adv first top
    let next : Int :| first ≤ next ∧ next ≤ upper ∧
      (next ≤ top → verdict adv next = waiting) ∧
      (∀ r : Int, first ≤ r → r ≤ next - 1 → verdict adv r ≠ waiting)
    let oldLast := agreedLast n
    let last : Int :| oldLast ≤ last ∧ last ≤ (if oldLast < next then next - 1 else oldLast) ∧
      (last ≠ oldLast → first ≤ last ∧ verdict adv last = committed) ∧
      (∀ r : Int, first ≤ r → r ≤ next - 1 → verdict adv r = committed → r ≤ last)
    let best := replayBest pivot p
    let stalled := last + intervalWidth < roundOf pivot
    require stalled ∨ j = 0 ∨ replayMinimum pivot p best
    let newPeriod := (if stalled then 1
      else if j = 0 then p else if replayImproves pivot p best then best else p : Int)
    agreedNext n := next
    agreedLast n := last
    periods n := TSeq.append ps newPeriod
}

action Publish (n : validator) {
  require honest n
  let s := view n
  let ps := periods n
  let first := outputNext n
  let hi := outputTop s ps
  require first ≤ hi
  let d := outputTable s ps first
  require outputChecked s ps d first hi
  let next : Int :| first + 1 ≤ next ∧ next ≤ hi + 1 ∧
    (next ≤ hi → verdict d next = waiting) ∧
    (∀ r : Int, first ≤ r → r ≤ next - 1 → verdict d r ≠ waiting)
  let commits := batch d (next - 1)
  require rank d (first - 1) = 0
  require TSeq.len commits = rank d (next - 1)
  require ∀ r : Int, first ≤ r → r ≤ next - 1 →
    ((verdict d r = committed →
      rank d r = rank d (r - 1) + 1 ∧ TSeq.nth commits (rank d r) = winner d r) ∧
     (verdict d r ≠ committed → rank d r = rank d (r - 1)))
  require 0 ≤ TSeq.len (outputLog n) ∧ 0 ≤ TSeq.len commits
  require TSeq.len (outputLog n) + TSeq.len commits ≤ sequenceBound
  outputLog n := TSeq.concat (outputLog n) commits
  outputNext n := next
}

action Linearize (n : validator) {
  require honest n
  let i := ledgerNext n
  require 1 ≤ i ∧ i ≤ TSeq.len (outputLog n)
  let leader := TSeq.nth (outputLog n) i
  if ∃ b, ancestor b leader ∧ ¬ emitted n b then
    let b : block :| ancestor b leader ∧ ¬ emitted n b ∧
      (∀ c, ancestor c leader → ¬ emitted n c → ¬ blockEarlier c b)
    require produced b
    let old := ledger n
    require 0 ≤ TSeq.len old ∧ TSeq.len old < ledgerBound
    ledger n := TSeq.append old b
    emitted n b := true
  else
    ledgerNext n := i + 1
}

safety [prefixAgreement]
  P ≠ Q → honest P → honest Q →
  1 ≤ (I : Int) → I ≤ TSeq.len (outputLog P) → I ≤ TSeq.len (outputLog Q) →
  TSeq.nth (outputLog P) I = TSeq.nth (outputLog Q) I

safety [periodPrefixAgreement]
  P ≠ Q → honest P → honest Q →
  1 ≤ (I : Int) → I ≤ TSeq.len (periods P) → I ≤ TSeq.len (periods Q) →
  TSeq.nth (periods P) I = TSeq.nth (periods Q) I

safety [ledgerPrefixAgreement]
  P ≠ Q → honest P → honest Q →
  1 ≤ (I : Int) → I ≤ TSeq.len (ledger P) → I ≤ TSeq.len (ledger Q) →
  TSeq.nth (ledger P) I = TSeq.nth (ledger Q) I

safety [ledgerIntegrity]
  honest N → 1 ≤ (I : Int) → I ≤ TSeq.len (ledger N) →
  produced (TSeq.nth (ledger N) I) ∧ emitted N (TSeq.nth (ledger N) I)

safety [ledgerNoDuplicates]
  honest N → 1 ≤ (I : Int) → I ≤ TSeq.len (ledger N) →
  1 ≤ (J : Int) → J ≤ TSeq.len (ledger N) → I < J →
  TSeq.nth (ledger N) I ≠ TSeq.nth (ledger N) J

-- INVEIL_INVARIANTS
#gen_spec

-- INVEIL_CHECK

#register_module
end SteelheadConcrete
