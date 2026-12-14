import VeilRefinement.Frontend
import VeilRefinement.TLA.ArrayEnumeration
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilChain
import ShrinkVCPremises

/-! BufferedRandomAccessFileModel and its source safety and action goals. -/
private abbrev logicalFileContents [TLA.TArray α σ] (file buff : σ)
    (lo length buffSz : Int) (pad : α) : σ :=
  let relevant := TLA.TArray.slice buff 0 (min buffSz (length - lo))
  if TLA.TArray.len relevant > 0 then TLA.TArray.write file lo relevant pad else file

veil module BufferedRandomAccessFile

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

open TLA TLA.TArray

attribute [local smtSimp] logicalFileContents TLA.TArray.write TLA.TArray.resize Int.min_def Int.max_def

type symbol
type arr
instantiate outside : TLA.ArrayOutside symbol
instantiate arrays : TLA.TArray symbol arr
instantiate inputWords : TLA.ArrayEnumeration symbol arr

immutable relation isSymbol : symbol → Bool
immutable individual arbSym : symbol
immutable individual maxOffset : Int
immutable individual buffSz : Int
-- Witnesses of `SymbolsIsFinite` (see the assumptions below).
immutable individual numSymbols : Nat
immutable function symbolIdx : symbol → Nat

individual dirty : Bool
individual length : Int
individual curr : Int
individual lo : Int
individual buff : arr
individual diskPos : Int
individual fileContent : arr
individual filePointer : Int

-- Previous values of the source stuttering tuple.
individual prev_dirty : Bool
individual prev_length : Int
individual prev_curr : Int
individual prev_lo : Int
individual prev_buff : arr
individual prev_diskPos : Int
individual prev_fileContent : arr
individual prev_filePointer : Int

#gen_state
prove_on_instantiation { arr := Array symbol }

assumption [len_nonneg] ∀ (a : arr), 0 ≤ len a
assumption [len_set] ∀ (a : arr) (i : Int) (v : symbol), len (set a i v) = len a
assumption [get_set] ∀ (a : arr) (i j : Int) (v : symbol), 0 ≤ j → j < len a →
    get (set a i v) j = if j = i then v else get a j
assumption [len_replicate] ∀ (n : Int) (v : symbol), len (replicate n v : arr) = (if 0 ≤ n then n else 0)
assumption [get_replicate] ∀ (n i : Int) (v : symbol), 0 ≤ i → i < n → get (replicate n v : arr) i = v
assumption [len_slice] ∀ (a : arr) (lo hi : Int), len (slice a lo hi) = (if 0 ≤ hi - lo then hi - lo else 0)
assumption [get_slice] ∀ (a : arr) (lo hi i : Int), 0 ≤ i → i < hi - lo →
    get (slice a lo hi) i = get a (lo + i)
assumption [len_concat] ∀ (a b : arr), len (concat a b) = len a + len b
assumption [get_concat_left] ∀ (a b : arr) (i : Int), 0 ≤ i → i < len a → get (concat a b) i = get a i
assumption [get_concat_right] ∀ (a b : arr) (i : Int), len a ≤ i → i < len a + len b →
    get (concat a b) i = get b (i - len a)
assumption [ext] ∀ (a b : arr), len a = len b →
    (∀ i, 0 ≤ i → i < len a → get a i = get b i) → a = b

-- Only the source symbol domain, including the distinguished padding value,
-- is finite. The carrier also represents arbitrary raw values.
theory ghost relation inSymbolDomain (s : symbol) := isSymbol s ∨ s = arbSym
assumption [arbitrary_symbol_is_distinct] ¬ isSymbol arbSym
assumption [symbols_finite_range] ∀ s : symbol, inSymbolDomain s → symbolIdx s < numSymbols
assumption [symbols_finite_injective] ∀ s1 s2 : symbol,
  inSymbolDomain s1 → inSymbolDomain s2 → symbolIdx s1 = symbolIdx s2 → s1 = s2
assumption [symbols_nonempty] ∃ s : symbol, isSymbol s
assumption [max_offset_is_nat] maxOffset ≥ (0 : Int)
assumption [buff_sz_positive] buffSz ≥ (1 : Int)

ghost function logicalFile : arr := logicalFileContents fileContent buff lo length buffSz arbSym
ghost function diskF (i : Int) : symbol :=
  if (0 : Int) ≤ i ∧ i < len fileContent then get fileContent i else arbSym
ghost function bufferRead (i : Int) : symbol := get buff i
ghost relation inv2 := lo ≤ curr ∧ curr < lo + buffSz

after_init {
  dirty := false
  length := (0 : Int)
  curr := (0 : Int)
  lo := (0 : Int)
  buff := replicate buffSz arbSym
  diskPos := (0 : Int)
  filePointer := (0 : Int)
  fileContent := replicate (0 : Int) arbSym
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
}

action FlushBuffer {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  require dirty
  let n := min (length - lo) buffSz
  if n > (0 : Int) then
    fileContent := write fileContent lo (slice buff 0 n) arbSym
    filePointer := lo + n
    diskPos := lo + n
  dirty := false
}

action Seek {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  let pos : Int :| (0 : Int) ≤ pos ∧ pos ≤ maxOffset
  require (pos < lo ∨ pos ≥ lo + buffSz) → ¬ dirty
  if pos < lo ∨ pos ≥ lo + buffSz then
    let newLo := (pos / buffSz) * buffSz
    let n := max (0 : Int) (min buffSz (len fileContent - newLo))
    buff := concat (slice fileContent newLo (newLo + n)) (replicate (buffSz - n) arbSym)
    filePointer := min (newLo + buffSz) (len fileContent)
    diskPos := filePointer
    lo := newLo
  curr := pos
}

action SetLength {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  let n : Int :| (0 : Int) ≤ n ∧ n ≤ maxOffset
  let oldLen := len fileContent
  fileContent := resize fileContent n arbSym
  if oldLen > n ∧ filePointer > n then
    filePointer := n
  else
    let fp : Int :| (0 : Int) ≤ fp ∧ fp ≤ maxOffset
    filePointer := fp
  length := n
  diskPos := filePointer
  if curr > n then
    curr := n
  let keep := max (0 : Int) (min buffSz (n - lo))
  buff := concat (slice buff 0 keep) (replicate (buffSz - keep) arbSym)
}

action Read1 (b : symbol) {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  require inSymbolDomain b
  require inv2
  require curr < length
  require b = bufferRead (curr - lo)
  curr := curr + (1 : Int)
}

-- `\E symbol \in SymbolOrArbitrary : Write1(symbol)`
action Write1 (b : symbol) {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  require inSymbolDomain b
  require curr + (1 : Int) ≤ maxOffset
  require inv2
  buff := set buff (curr - lo) b
  curr := curr + (1 : Int)
  dirty := true
  -- `length' = Max(length, curr')`
  length := max length curr
}

action Read {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  let dl : Int :| (1 : Int) ≤ dl ∧ dl ≤ maxOffset
  let data : arr :| len data = dl
  require ∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)
  require inv2
  let readable := min (lo + buffSz) length - curr
  require readable ≥ (0 : Int)
  let n := min dl readable
  let off := curr - lo
  require data = slice buff off (off + n)
  curr := curr + n
}

action WriteAtMost {
  prev_dirty := dirty
  prev_length := length
  prev_curr := curr
  prev_lo := lo
  prev_buff := buff
  prev_diskPos := diskPos
  prev_fileContent := fileContent
  prev_filePointer := filePointer
  let dl : Int :| (1 : Int) ≤ dl ∧ dl ≤ maxOffset
  let data : arr :| len data = dl
  require ∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)
  require inv2
  let n := min dl (lo + buffSz - curr)
  require curr + n ≤ maxOffset
  let off := curr - lo
  buff := concat (concat (slice buff 0 off) (slice data 0 n)) (slice buff (off + n) (len buff))
  dirty := true
  curr := curr + n
  length := max length curr
}

safety [TypeOK]
  ((0 : Int) ≤ length ∧ length ≤ maxOffset) ∧
  ((0 : Int) ≤ curr ∧ curr ≤ maxOffset) ∧
  ((0 : Int) ≤ lo ∧ lo ≤ maxOffset) ∧ len buff = buffSz ∧
  (∀ i : Int, 0 ≤ i → i < len buff → inSymbolDomain (get buff i)) ∧
  ((0 : Int) ≤ diskPos ∧ diskPos ≤ maxOffset) ∧
  ((0 : Int) ≤ len fileContent ∧ len fileContent ≤ maxOffset) ∧
  (∀ i : Int, 0 ≤ i → i < len fileContent → inSymbolDomain (get fileContent i)) ∧
  ((0 : Int) ≤ filePointer ∧ filePointer ≤ maxOffset)

safety [Inv1] length = len logicalFile ∧ diskPos = filePointer
safety [Inv3] ∀ i : Int, lo ≤ i → i < min (lo + buffSz) length →
  get logicalFile i = get buff (i - lo)
safety [Inv4] ∀ i : Int, 0 ≤ i → i < length →
  ¬ (lo ≤ i ∧ i < min (lo + buffSz) length) → get logicalFile i = diskF i
safety [Inv5] (∃ i : Int, lo ≤ i ∧ i < min (lo + buffSz) length ∧
  diskF i ≠ get buff (i - lo)) → dirty

-- The antecedents below are relations between the two source snapshots.
-- An edge may satisfy several source actions, regardless of its Veil label.
ghost function prevLogicalFile : arr :=
  logicalFileContents prev_fileContent prev_buff prev_lo prev_length buffSz arbSym
ghost relation sourceStutters :=
  dirty = prev_dirty ∧ length = prev_length ∧ curr = prev_curr ∧ lo = prev_lo ∧ buff = prev_buff ∧ diskPos = prev_diskPos ∧ fileContent = prev_fileContent ∧ filePointer = prev_filePointer
ghost relation previousInv2 := prev_lo ≤ prev_curr ∧ prev_curr < prev_lo + buffSz

ghost relation wasFlush :=
  prev_dirty ∧ ¬ dirty ∧ length = prev_length ∧ curr = prev_curr ∧ lo = prev_lo ∧ buff = prev_buff ∧
  (let n := min (prev_length - prev_lo) buffSz
   if n > (0 : Int) then
     fileContent = write prev_fileContent prev_lo (slice prev_buff 0 n) arbSym ∧
     filePointer = prev_lo + n ∧ diskPos = prev_lo + n
   else fileContent = prev_fileContent ∧ filePointer = prev_filePointer ∧ diskPos = prev_diskPos)

-- Seek fixes its parameter to the post-state cursor.
ghost relation wasSeek :=
  (0 : Int) ≤ curr ∧ curr ≤ maxOffset ∧ dirty = prev_dirty ∧ length = prev_length ∧ fileContent = prev_fileContent ∧
  (if curr < prev_lo ∨ curr ≥ prev_lo + buffSz then
     let base := (curr / buffSz) * buffSz
     let n := max (0 : Int) (min buffSz (len prev_fileContent - base))
     ¬ prev_dirty ∧ lo = base ∧
       buff = concat (slice prev_fileContent base (base + n)) (replicate (buffSz - n) arbSym) ∧
       filePointer = min (base + buffSz) (len prev_fileContent) ∧ diskPos = filePointer
   else lo = prev_lo ∧ buff = prev_buff ∧ diskPos = prev_diskPos ∧ filePointer = prev_filePointer)

ghost relation wasWrite1 (v : symbol) :=
  previousInv2 ∧ prev_curr + 1 ≤ maxOffset ∧ buff = set prev_buff (prev_curr - prev_lo) v ∧
  curr = prev_curr + 1 ∧ dirty ∧ length = max prev_length curr ∧
  lo = prev_lo ∧ diskPos = prev_diskPos ∧ fileContent = prev_fileContent ∧ filePointer = prev_filePointer
ghost relation wasRead1 (v : symbol) :=
  previousInv2 ∧ prev_curr < prev_length ∧ v = get prev_buff (prev_curr - prev_lo) ∧
  curr = prev_curr + 1 ∧ dirty = prev_dirty ∧ length = prev_length ∧ lo = prev_lo ∧ buff = prev_buff ∧ diskPos = prev_diskPos ∧ fileContent = prev_fileContent ∧ filePointer = prev_filePointer

ghost relation wasWriteAtMost (data : arr) :=
  let n := min (len data) (prev_lo + buffSz - prev_curr)
  let off := prev_curr - prev_lo
  previousInv2 ∧ prev_curr + n ≤ maxOffset ∧
    buff = concat (concat (slice prev_buff 0 off) (slice data 0 n)) (slice prev_buff (off+n) (len prev_buff)) ∧
    curr = prev_curr + n ∧ dirty ∧ length = max prev_length curr ∧ lo = prev_lo ∧ diskPos = prev_diskPos ∧ fileContent = prev_fileContent ∧ filePointer = prev_filePointer
ghost relation wasRead (data : arr) :=
  let readable := min (prev_lo + buffSz) prev_length - prev_curr
  let n := min (len data) readable
  let off := prev_curr - prev_lo
  previousInv2 ∧ readable ≥ (0 : Int) ∧ data = slice prev_buff off (off+n) ∧
    curr = prev_curr + n ∧ dirty = prev_dirty ∧ length = prev_length ∧ lo = prev_lo ∧ buff = prev_buff ∧ diskPos = prev_diskPos ∧ fileContent = prev_fileContent ∧ filePointer = prev_filePointer

ghost relation projectedWrite (data : arr) :=
  prev_curr + len data ≤ maxOffset ∧ curr = prev_curr + len data ∧
  logicalFile = write prevLogicalFile prev_curr data arbSym
ghost relation projectedRead (data : arr) :=
  data = slice prevLogicalFile prev_curr (min (prev_curr + len data) (len prevLogicalFile)) ∧
  curr = prev_curr + len data ∧ logicalFile = prevLogicalFile

safety [FlushBufferCorrect]
  sourceStutters ∨ (wasFlush → curr = prev_curr ∧ logicalFile = prevLogicalFile)
safety [SeekCorrect] sourceStutters ∨ (wasSeek → logicalFile = prevLogicalFile)
safety [SeekEstablishesInv2] sourceStutters ∨ (wasSeek → inv2)
safety [Write1Correct]
  sourceStutters ∨ ∀ v : symbol, inSymbolDomain v → wasWrite1 v → projectedWrite (replicate 1 v)
safety [Read1Correct]
  sourceStutters ∨ ∀ v : symbol, inSymbolDomain v → wasRead1 v → projectedRead (replicate 1 v)
safety [WriteAtMostCorrect]
  sourceStutters ∨ ∀ dl : Int, (1 : Int) ≤ dl → dl < maxOffset + 1 →
    ∀ data : arr, len data = dl →
      (∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)) →
      wasWriteAtMost data → ∃ n : Int, (1 : Int) ≤ n ∧ n < dl + 1 ∧ projectedWrite (slice data 0 n)
safety [ReadCorrect]
  sourceStutters ∨ ∀ dl : Int, (1 : Int) ≤ dl → dl < maxOffset + 1 →
    ∀ data : arr, len data = dl →
      (∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)) →
      wasRead data → projectedRead data

-- lemma module braf_window
section
theorem braf_write_window {α σ : Type} [TLA.TArray α σ] [TLA.LawfulTArray α σ]
    (L P buff pbuff fc d : σ) (lo c k pl l bsz : Int) (arb : α)
    (hlo : 0 ≤ lo) (hc : lo ≤ c) (hk : 0 ≤ k) (hck : c + k ≤ lo + bsz)
    (hd : TLA.TArray.len d = k)
    (hl : l = max pl (c + k))
    (hin : ∀ j, 0 ≤ j → j < k → TLA.TArray.get buff (c - lo + j) = TLA.TArray.get d j)
    (hout : ∀ j, 0 ≤ j → j < bsz → (j < c - lo ∨ c - lo + k ≤ j) → TLA.TArray.get buff j = TLA.TArray.get pbuff j)
    (hpad : ∀ j, 0 ≤ j → j < bsz → pl ≤ lo + j → TLA.TArray.get pbuff j = arb)
    (hfc : TLA.TArray.len fc ≤ pl)
    (hPlen : TLA.TArray.len P = pl)
    (hP3 : ∀ i, lo ≤ i → i < min (lo + bsz) pl → TLA.TArray.get P i = TLA.TArray.get pbuff (i - lo))
    (hP4 : ∀ i, 0 ≤ i → i < pl → ¬ (lo ≤ i ∧ i < min (lo + bsz) pl) →
      TLA.TArray.get P i = (if 0 ≤ i ∧ i < TLA.TArray.len fc then TLA.TArray.get fc i else arb))
    (hLlen : TLA.TArray.len L = l)
    (hL3 : ∀ i, lo ≤ i → i < min (lo + bsz) l → TLA.TArray.get L i = TLA.TArray.get buff (i - lo))
    (hL4 : ∀ i, 0 ≤ i → i < l → ¬ (lo ≤ i ∧ i < min (lo + bsz) l) →
      TLA.TArray.get L i = (if 0 ≤ i ∧ i < TLA.TArray.len fc then TLA.TArray.get fc i else arb)) :
    L = TLA.TArray.write P c d arb := by
  have hlen : TLA.TArray.len (TLA.TArray.write P c d arb) = l := by
    rw [TLA.TArray.len_write _ _ _ _ (by omega), hPlen, hd]; omega
  apply TLA.LawfulTArray.ext
  · rw [hlen, hLlen]
  · intro i hi0 hi1
    rw [hLlen] at hi1
    rw [TLA.TArray.get_write P c d arb i (by omega) hi0 (by rw [hPlen, hd]; omega), hPlen, hd]
    by_cases hW : lo ≤ i ∧ i < min (lo + bsz) l
    · rw [hL3 i hW.1 hW.2]
      by_cases h1 : i < c
      · rw [if_pos h1]
        rw [hout (i - lo) (by omega) (by omega) (Or.inl (by omega))]
        by_cases h2 : i < pl
        · rw [if_pos h2, hP3 i hW.1 (by omega)]
        · rw [if_neg h2]
          exact hpad (i - lo) (by omega) (by omega) (by omega)
      · rw [if_neg h1]
        by_cases h2 : i < c + k
        · rw [if_pos h2]
          have := hin (i - c) (by omega) (by omega)
          have e : c - lo + (i - c) = i - lo := by omega
          rw [e] at this
          exact this
        · rw [if_neg h2]
          rw [hout (i - lo) (by omega) (by omega) (Or.inr (by omega)), hP3 i hW.1 (by omega)]
    · rw [hL4 i hi0 hi1 hW]
      by_cases h1 : i < c
      · rw [if_pos h1]
        by_cases h2 : i < pl
        · rw [if_pos h2, hP4 i hi0 h2 (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
      · rw [if_neg h1, if_neg (by omega : ¬ i < c + k)]
        rw [hP4 i hi0 (by omega) (by omega)]
end

-- lemma module braf_resize
section
theorem braf_resize_window {α σ : Type} [TLA.TArray α σ] [TLA.LawfulTArray α σ]
    (L L' buff buff' fc fc' : σ) (lo n pl bsz : Int) (arb : α)
    (hlo : 0 ≤ lo) (hn : 0 ≤ n)
    (hfc' : ∀ i, 0 ≤ i → i < n → TLA.TArray.get fc' i = (if i < TLA.TArray.len fc then TLA.TArray.get fc i else arb))
    (hfc'len : TLA.TArray.len fc' = n)
    (hbuff' : ∀ j, 0 ≤ j → j < bsz → lo + j < n → TLA.TArray.get buff' j = TLA.TArray.get buff j)
    (hpad : ∀ j, 0 ≤ j → j < bsz → pl ≤ lo + j → TLA.TArray.get buff j = arb)
    (hfc : TLA.TArray.len fc ≤ pl)
    (hPlen : TLA.TArray.len L = pl)
    (hP3 : ∀ i, lo ≤ i → i < min (lo + bsz) pl → TLA.TArray.get L i = TLA.TArray.get buff (i - lo))
    (hP4 : ∀ i, 0 ≤ i → i < pl → ¬ (lo ≤ i ∧ i < min (lo + bsz) pl) →
      TLA.TArray.get L i = (if 0 ≤ i ∧ i < TLA.TArray.len fc then TLA.TArray.get fc i else arb))
    (hL'len : TLA.TArray.len L' = n)
    (hL'3 : ∀ i, lo ≤ i → i < min (lo + bsz) n → TLA.TArray.get L' i = TLA.TArray.get buff' (i - lo))
    (hL'4 : ∀ i, 0 ≤ i → i < n → ¬ (lo ≤ i ∧ i < min (lo + bsz) n) →
      TLA.TArray.get L' i = (if 0 ≤ i ∧ i < TLA.TArray.len fc' then TLA.TArray.get fc' i else arb)) :
    L' = TLA.TArray.resize L n arb := by
  have hlen : TLA.TArray.len (TLA.TArray.resize L n arb) = n := by
    rw [TLA.TArray.len_resize]; omega
  apply TLA.LawfulTArray.ext
  · rw [hlen, hL'len]
  · intro i hi0 hi1
    rw [hL'len] at hi1
    rw [TLA.TArray.get_resize L n i arb hi0 hi1, hPlen]
    by_cases hW : lo ≤ i ∧ i < min (lo + bsz) n
    · rw [hL'3 i hW.1 hW.2, hbuff' (i - lo) (by omega) (by omega) (by omega)]
      by_cases h2 : i < pl
      · rw [if_pos h2, hP3 i hW.1 (by omega)]
      · rw [if_neg h2]
        exact hpad (i - lo) (by omega) (by omega) (by omega)
    · rw [hL'4 i hi0 hi1 hW, if_pos (by omega), hfc' i hi0 hi1]
      by_cases h2 : i < pl
      · rw [if_pos h2, hP4 i hi0 h2 (by omega)]
        by_cases h3 : i < TLA.TArray.len fc
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
end

-- Baseline invariant for BufferedRandomAccessFile (direct inference).
--
-- Structure of the argument:
--  * representation (TypeOK split into its conjuncts; TypeOK derived from them);
--  * length bookkeeping (Inv1 derived): the disk file is never longer than the
--    logical file, and is shorter only when the buffer covers the logical end;
--  * the buffer beyond the logical end of file holds padding (arbSym);
--  * a clean buffer agrees with the disk (Inv5 and clean_logical derived);
--  * Inv3 / Inv4 are definitional facts about logicalFile (derived);
--  * the previous state (prev_*) satisfies copies of the clauses the history
--    properties need; every history property is derived in one state from
--    those copies and the current-state clauses.

-- ## Representation (TypeOK conjuncts)
-- motivated by: TypeOK is one big conjunction; split so failures are precise.
invariant [length_range] (0 : Int) ≤ length ∧ length ≤ maxOffset
invariant [curr_range] (0 : Int) ≤ curr ∧ curr ≤ maxOffset
invariant [lo_range] (0 : Int) ≤ lo ∧ lo ≤ maxOffset
invariant [buff_len] len buff = buffSz
invariant [buff_dom] ∀ I : Int, 0 ≤ I → I < len buff → inSymbolDomain (get buff I)
invariant [diskPos_range] (0 : Int) ≤ diskPos ∧ diskPos ≤ maxOffset
invariant [fc_len_range] (0 : Int) ≤ len fileContent ∧ len fileContent ≤ maxOffset
invariant [fc_dom] ∀ I : Int, 0 ≤ I → I < len fileContent → inSymbolDomain (get fileContent I)
invariant [fp_range] (0 : Int) ≤ filePointer ∧ filePointer ≤ maxOffset

-- components of TypeOK: typeok
derive [TypeOK] from [length_range, curr_range, lo_range, buff_len, buff_dom, diskPos_range, fc_len_range, fc_dom, fp_range]

-- ## Length bookkeeping (argument: writes only extend the logical file inside the buffer)
-- motivated by: Inv1 (length = len logicalFile) unfolds to these two facts.
-- components: length
invariant [fc_le_length] len fileContent ≤ length
-- components: length
invariant [fc_short_buffered] len fileContent < length → lo < length ∧ length ≤ lo + buffSz
-- components: length
invariant [diskPos_eq_fp] diskPos = filePointer

-- components of Inv1: length, logical
derive [Inv1] from [lo_range, fc_le_length, fc_short_buffered, diskPos_eq_fp]

-- ## Padding (argument: positions past the logical end read as arbSym, as the abstract write pads)
-- motivated by: Write1 / WriteAtMost past the end of file must expose arbSym padding.
-- components: buffer
invariant [buff_tail_pad] ∀ J : Int, 0 ≤ J → J < buffSz → length ≤ lo + J → get buff J = arbSym

-- ## A clean buffer agrees with the disk (argument; Inv5 derived)
-- motivated by: Seek leaves the buffer only when clean; it then refills from disk.
-- components: clean
invariant [clean_len] ¬ dirty → len fileContent = length
-- components: clean
invariant [clean_buf] ¬ dirty → ∀ I : Int, lo ≤ I → I < lo + buffSz → I < length →
  get buff (I - lo) = get fileContent I

-- components of Inv5: clean
-- (lo_range: diskF reads arbSym at negative indices, so 0 ≤ lo is needed)
derive [Inv5] from [lo_range, clean_len, clean_buf]

-- ## Definitional facts about logicalFile
-- components of Inv3: logical
derive [Inv3] from [lo_range]
-- components of Inv4: logical
derive [Inv4] from [lo_range, fc_le_length, fc_short_buffered]

-- components: clean, logical
invariant [clean_logical] ¬ dirty → logicalFile = fileContent
derive [clean_logical] from [Inv1, Inv3, Inv4, clean_len, clean_buf]

-- ## The previous state satisfies the clauses the history properties use (copies)
-- motivated by: every history property is about the step prev -> current; the
-- step's pre-state satisfied the current-state clauses, which every action copies
-- into prev_*.
-- components: prev
invariant [prev_lo_range] (0 : Int) ≤ prev_lo ∧ prev_lo ≤ maxOffset
-- components: prev
invariant [prev_length_range] (0 : Int) ≤ prev_length ∧ prev_length ≤ maxOffset
-- components: prev
invariant [prev_buff_len] len prev_buff = buffSz
-- components: prev, length
invariant [prev_fc_le_length] len prev_fileContent ≤ prev_length
-- components: prev, buffer
invariant [prev_buff_tail_pad] ∀ J : Int, 0 ≤ J → J < buffSz → prev_length ≤ prev_lo + J →
  get prev_buff J = arbSym
-- components: prev, logical
invariant [prev_Inv1] prev_length = len prevLogicalFile
-- components: prev, logical
invariant [prev_Inv3] ∀ i : Int, prev_lo ≤ i → i < min (prev_lo + buffSz) prev_length →
  get prevLogicalFile i = get prev_buff (i - prev_lo)
-- components: prev, logical
invariant [prev_Inv4] ∀ i : Int, 0 ≤ i → i < prev_length →
  ¬ (prev_lo ≤ i ∧ i < min (prev_lo + buffSz) prev_length) →
  get prevLogicalFile i =
    (if (0 : Int) ≤ i ∧ i < len prev_fileContent then get prev_fileContent i else arbSym)
-- components: prev, clean, logical
invariant [prev_clean_logical] ¬ prev_dirty → prevLogicalFile = prev_fileContent

-- ## History properties, each derived in one state
-- components of FlushBufferCorrect: history
derive [FlushBufferCorrect] from [clean_logical]
-- components of SeekCorrect: history
derive [SeekCorrect] from [clean_logical, prev_clean_logical]
-- components of SeekEstablishesInv2: history
derive [SeekEstablishesInv2] from []
-- components of Write1Correct: history
derive [Write1Correct] from [Inv1, Inv3, Inv4, fc_le_length, prev_lo_range, prev_length_range, prev_buff_len, prev_fc_le_length, prev_buff_tail_pad, prev_Inv1, prev_Inv3, prev_Inv4]
-- components of Read1Correct: history
derive [Read1Correct] from [prev_lo_range, prev_buff_len, prev_Inv1, prev_Inv3]
-- components of WriteAtMostCorrect: history
derive [WriteAtMostCorrect] from [Inv1, Inv3, Inv4, fc_le_length, prev_lo_range, prev_length_range, prev_buff_len, prev_fc_le_length, prev_buff_tail_pad, prev_Inv1, prev_Inv3, prev_Inv4]
-- components of ReadCorrect: history
derive [ReadCorrect] from [prev_lo_range, prev_buff_len, prev_Inv1, prev_Inv3]
set_option synthInstance.maxHeartbeats 0
#gen_spec

/-- Recover the library interface from the first-order assumptions in a
    symbolic refinement or temporal proof. -/
theorem lawfulArrays {symbol arr : Type} [DecidableEq symbol] [Inhabited symbol]
    [DecidableEq arr] [Inhabited arr] [TLA.ArrayOutside symbol] [TLA.TArray symbol arr]
    [TLA.ArrayEnumeration symbol arr] (th : Theory symbol arr)
    (h : Assumptions (ρ := Theory symbol arr) symbol arr th) : TLA.LawfulTArray symbol arr := by
  obtain ⟨hn, hs, gs, hr, gr, hl, gl, hc, gc₁, gc₂, he, _⟩ := h
  refine ⟨hn, hs, gs, ?_, gr, ?_, gl, hc, gc₁, gc₂, he⟩
  · simpa only [Int.max_def] using hr
  · simpa only [Int.max_def] using hl

namespace BufferedFileGoals
variable {symbol arr : Type} [TLA.TArray symbol arr]
-- Endpoint view for the remaining source temporal formula. History is
-- bookkeeping, so its fields do not participate in action atoms or stutter.
structure BufferState (symbol arr : Type) where
  dirty : Bool
  length : Int
  curr : Int
  lo : Int
  buff : arr
  diskPos : Int
  fileContent : arr
  filePointer : Int
  deriving DecidableEq

structure AbstractFile (arr : Type) where
  contents : arr
  pointer : Int
  deriving DecidableEq

def logicalContent (th : Theory symbol arr) (s : State (FieldAbstractType symbol arr)) : arr :=
  logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym

def project (th : Theory symbol arr) (s : BufferState symbol arr) : AbstractFile arr :=
  ⟨logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym, s.curr⟩

def sameState (_ : Theory symbol arr) (s t : BufferState symbol arr) : Prop := s = t
def abstractSame (s t : AbstractFile arr) : Prop := s = t
def isOffset (th : Theory symbol arr) (offset : Int) : Prop := 0 ≤ offset ∧ offset ≤ th.maxOffset

def validData (th : Theory symbol arr) (data : arr) : Prop :=
  1 ≤ len data ∧ len data ≤ th.maxOffset ∧
  ∀ i, 0 ≤ i → i < len data → th.isSymbol (get data i) ∨ get data i = th.arbSym

def abstractSeek (th : Theory symbol arr) (s s' : AbstractFile arr) (pos : Int) : Prop :=
  isOffset th pos ∧ s'.pointer = pos ∧ s'.contents = s.contents

def abstractSetLength (th : Theory symbol arr) (s s' : AbstractFile arr) (n : Int) : Prop :=
  s'.contents = resize s.contents n th.arbSym ∧
  (if n < len s.contents ∧ n < s.pointer then s'.pointer = n else isOffset th s'.pointer)

def abstractRead (s s' : AbstractFile arr) (output : arr) : Prop :=
  output = slice s.contents s.pointer (min (s.pointer + len output) (len s.contents)) ∧
  s'.pointer = s.pointer + len output ∧ s'.contents = s.contents

def abstractWrite (th : Theory symbol arr) (s s' : AbstractFile arr) (data : arr) : Prop :=
  s.pointer + len data ≤ th.maxOffset ∧
  s'.contents = write s.contents s.pointer data th.arbSym ∧
  s'.pointer = s.pointer + len data

def abstractNext (th : Theory symbol arr) (s s' : AbstractFile arr) : Prop :=
  (∃ pos, isOffset th pos ∧ (abstractSeek th s s' pos ∨ abstractSetLength th s s' pos)) ∨
    ∃ data, validData th data ∧ (abstractWrite th s s' data ∨ abstractRead s s' data)

def inv2 (th : Theory symbol arr) (s : BufferState symbol arr) : Prop :=
  s.lo ≤ s.curr ∧ s.curr < s.lo + th.buffSz

/-- `Seek(pos)` itself has no offset restriction. `Next` supplies the
    restriction, and `ENABLED Seek(curr)` uses the unrestricted operator. -/
def seek (th : Theory symbol arr) (s s' : BufferState symbol arr) (pos : Int) : Prop :=
  s'.curr = pos ∧ s'.dirty = s.dirty ∧ s'.length = s.length ∧ s'.fileContent = s.fileContent ∧
  if pos < s.lo ∨ pos ≥ s.lo + th.buffSz then
    let base := pos / th.buffSz * th.buffSz
    let n := max 0 (min th.buffSz (len s.fileContent - base))
    s.dirty = false ∧ s'.lo = base ∧
    s'.buff = concat (slice s.fileContent base (base + n)) (replicate (th.buffSz - n) th.arbSym) ∧
    s'.filePointer = min (base + th.buffSz) (len s.fileContent) ∧ s'.diskPos = s'.filePointer
  else s'.lo = s.lo ∧ s'.diskPos = s.diskPos ∧ s'.filePointer = s.filePointer ∧ s'.buff = s.buff

def requestedRead (th : Theory symbol arr) (s s' : BufferState symbol arr)
    (data : arr) : Prop :=
  inv2 th s ∧
  let readable := min (s.lo + th.buffSz) s.length - s.curr
  let consumed := min (len data) readable
  let off := s.curr - s.lo
  0 ≤ readable ∧ data = slice s.buff off (off + consumed) ∧
    s'.curr = s.curr + consumed

def requestedWrite (th : Theory symbol arr) (s s' : BufferState symbol arr)
    (data : arr) : Prop :=
  inv2 th s ∧
  let written := min (len data) (s.lo + th.buffSz - s.curr)
  let off := s.curr - s.lo
  s'.curr = s.curr + written ∧
    s'.buff = concat (concat (slice s.buff 0 off) (slice data 0 written))
      (slice s.buff (off + written) (len s.buff))

variable [Inhabited symbol] [Inhabited arr] [TLA.ArrayOutside symbol] [TLA.ArrayEnumeration symbol arr]

def seekCurr (th : Theory symbol arr) (s t : BufferState symbol arr) : Prop :=
  seek th s t s.curr

noncomputable def flushProgress (th : Theory symbol arr) (s t : BufferState symbol arr) : Prop := by
  classical
  let pair : State (FieldAbstractType symbol arr) := {
    dirty := t.dirty, length := t.length, curr := t.curr, lo := t.lo, buff := t.buff,
    diskPos := t.diskPos, fileContent := t.fileContent, filePointer := t.filePointer,
    prev_dirty := s.dirty, prev_length := s.length, prev_curr := s.curr, prev_lo := s.lo,
    prev_buff := s.buff, prev_diskPos := s.diskPos, prev_fileContent := s.fileContent,
    prev_filePointer := s.filePointer }
  exact wasFlush th pair → t.dirty = false

def seekCurrRestores (th : Theory symbol arr) (s t : BufferState symbol arr) : Prop :=
  seek th s t s.curr → inv2 th t

end BufferedFileGoals

-- Read the source variables through Veil's field representation for this proof.
open Lean.Parser.Term in
local macro "fileView% " st:ident : term => do
  let rep := Lean.mkIdent `χ_rep
  let fields ← #[`dirty, `length, `curr, `lo, `buff, `diskPos, `fileContent, `filePointer].mapM
    fun field => do
      let proj := Lean.mkIdent (`BufferedRandomAccessFile.State ++ field)
      let label := Lean.mkIdent (`BufferedRandomAccessFile.State.Label ++ field)
      `(structInstField| $(Lean.mkIdent field):ident :=
          ($rep $label).get ($proj (IsSubStateOf.getFrom $st)))
  `({ $fields:structInstField,* })

open BufferedFileGoals
local macro "fileStep% " pred:ident : term =>
  `(fun s t => $pred (IsSubReaderOf.readFrom $(Lean.mkIdent `__veil_th)) (fileView% s) (fileView% t))

temporal (only := verify) [Inv2CanAlwaysBeRestored]
  □ (⌜ dirty ⌝ → Enabled FlushBuffer) ∧
  □ (⟨ fileStep% flushProgress ⟩ ∨ ⟨ fileStep% sameState ⟩) ∧
  □ (⌜ ¬ dirty ⌝ → Enabled (fileStep% seekCurr)) ∧
  □ (⟨ fileStep% seekCurrRestores ⟩ ∨ ⟨ fileStep% sameState ⟩)

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_diskPos_eq_fp (ρ : Type) (σ : Type) (symbol : Type) [symbol_dec_eq : DecidableEq.{1} symbol]
    [symbol_inhabited : Inhabited.{1} symbol] [outside : TLA.ArrayOutside symbol] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory symbol (Array symbol)) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
        (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
        (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@Assumptions ρ symbol symbol_dec_eq symbol_inhabited (Array symbol)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
        (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
        (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) ρ_sub)
      (fun _ _ => True)
      (@diskPos_eq_fp ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
        (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
        (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
        (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named []

@[veil]
theorem ReadCorrect_derived (ρ : Type) (σ : Type) (symbol : Type) [symbol_dec_eq : DecidableEq.{1} symbol]
    [symbol_inhabited : Inhabited.{1} symbol] [outside : TLA.ArrayOutside symbol] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory symbol (Array symbol)) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ symbol symbol_dec_eq symbol_inhabited (Array symbol)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
          (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
          (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) ρ_sub th) →
        (@prev_lo_range ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
            (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
            (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
            ρ_sub th st) →
          (@prev_buff_len ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
              (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
              (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@prev_Inv1 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                σ_sub ρ_sub th st) →
              (@prev_Inv3 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                  σ_sub ρ_sub th st) →
                (@ReadCorrect ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                  σ_sub ρ_sub th st) := by
  unveil_named [prev_Inv1, prev_Inv3]
  right
  intro data dl h1 h2 h3 h4 hlo hcurr hle hdata hcurr' hd hl hlo' hb hdp hfc hfp
  have hs := congrArg Array.size hdata
  simp only [Array.size_ofFn] at hs
  have hk : (data.size : ℤ) ≤ (if st.prev_lo + th.buffSz ≤ st.prev_length then st.prev_lo + th.buffSz else st.prev_length) - st.prev_curr := by
    by_contra hk
    rw [if_neg hk] at hs
    omega
  rw [if_pos hk] at hcurr'
  refine ⟨?data, ?curr, ?fc⟩
  case fc =>
    generalize st.fileContent = F at hfc ⊢
    generalize st.buff = B at hb ⊢
    generalize st.length = L at hl ⊢
    generalize st.lo = O at hlo' ⊢
    subst hfc hb hl hlo'
    rfl
  case curr => omega
  case data =>
    apply Array.ext
    case h₁ =>
      rw [Array.size_ofFn]
      have h5 := h_prev_Inv1
      simp [Array.size_ofFn, Array.size_append] at h5 ⊢
      rw [← h5]
      clear hs hcurr' h_prev_Inv3 h_prev_Inv1 h4 hdata
      split_ifs at hk hle ⊢ <;> omega
    case h₂ =>
      intro i hi1 hi2
      rw [Array.getElem_ofFn]
      have e := congrArg (fun a : Array symbol => a[i]?) hdata
      simp only [Array.getElem?_ofFn, Array.getElem?_eq_getElem hi1] at e
      simp only [if_pos hk, add_sub_cancel_left, Int.toNat_natCast, dif_pos hi1, Option.some.injEq] at e
      have h5 := h_prev_Inv3 (st.prev_curr + i) (by omega) (by omega)
      have h6 : st.prev_curr - st.prev_lo + (i : ℤ) = st.prev_curr + (i : ℤ) - st.prev_lo := by omega
      have hge : (0:ℤ) ≤ st.prev_curr + (i : ℤ) - st.prev_lo := by omega
      have hge' : st.prev_lo ≤ st.prev_curr + (i : ℤ) := by omega
      rw [e, h6]
      refine Eq.trans ?_ (h5.symm.trans ?_)
      · simp only [arrayRead, hge, hge', true_and]
      · rfl

@[veil]
theorem WriteAtMostCorrect_derived (ρ : Type) (σ : Type) (symbol : Type) [symbol_dec_eq : DecidableEq.{1} symbol]
    [symbol_inhabited : Inhabited.{1} symbol] [outside : TLA.ArrayOutside symbol] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory symbol (Array symbol)) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ symbol symbol_dec_eq symbol_inhabited (Array symbol)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
          (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
          (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) ρ_sub th) →
        (@Inv1 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
            (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
            (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
            ρ_sub th st) →
          (@Inv3 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
              (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
              (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@Inv4 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                σ_sub ρ_sub th st) →
              (@fc_le_length ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                  σ_sub ρ_sub th st) →
                (@prev_lo_range ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                    (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                    (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                    (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                    (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                    σ_sub ρ_sub th st) →
                  (@prev_length_range ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                      (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                      (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                      (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                      (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@prev_buff_len ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                        (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                        (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                        (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                        (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@prev_fc_le_length ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                          (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                          (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                          (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                          (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@prev_buff_tail_pad ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                            (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                            (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                            (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                            (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) →
                          (@prev_Inv1 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                              (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                              (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                              (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                              (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@prev_Inv3 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@prev_Inv4 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@WriteAtMostCorrect ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [Inv1, Inv3, Inv4, fc_le_length, prev_lo_range, prev_length_range, prev_buff_len, prev_fc_le_length, prev_buff_tail_pad, prev_Inv1, prev_Inv3, prev_Inv4]
  right
  intro data dl h1 h2 h3 h4 hp1 hp2 hmax hbuff hcurr hdirty hlen hlo hdisk hfc hfp
  generalize hn : (if (data.size : ℤ) ≤ st.prev_lo + th.buffSz - st.prev_curr then (data.size : ℤ) else st.prev_lo + th.buffSz - st.prev_curr) = n at *
  have W := @braf_write_window symbol (Array symbol) _ _
  have hbuff' : st.buff = TLA.TArray.concat (TLA.TArray.concat (TLA.TArray.slice st.prev_buff 0 (st.prev_curr - st.prev_lo)) (TLA.TArray.slice data 0 n)) (TLA.TArray.slice st.prev_buff (st.prev_curr - st.prev_lo + n) (TLA.TArray.len st.prev_buff)) := by
    rw [hbuff]
    simp [TLA.TArray.concat, TLA.TArray.slice, TLA.TArray.len]
  have e1 : ∀ (a : Array symbol) (lo i : ℤ), lo ≤ i → (if h : lo ≤ i ∧ (i - lo).toNat < a.size then a[(i - lo).toNat] else ArrayOutside.read a (i - lo)) = TLA.TArray.get a (i - lo) := by
    intro a lo i h
    simp [TLA.TArray.get, TLA.arrayRead, h, Int.sub_nonneg]
  have hn1 : 1 ≤ n ∧ n ≤ dl ∧ n ≤ st.prev_lo + th.buffSz - st.prev_curr := by
    split_ifs at hn <;> omega
  have lA : TLA.TArray.len (TLA.TArray.slice st.prev_buff 0 (st.prev_curr - st.prev_lo)) = st.prev_curr - st.prev_lo := by
    rw [TLA.LawfulTArray.len_slice]; omega
  have lB : TLA.TArray.len (TLA.TArray.slice data 0 n) = n := by
    rw [TLA.LawfulTArray.len_slice]; omega
  have lC : TLA.TArray.len (TLA.TArray.slice st.prev_buff (st.prev_curr - st.prev_lo + n) (TLA.TArray.len st.prev_buff)) = th.buffSz - (st.prev_curr - st.prev_lo + n) := by
    rw [TLA.LawfulTArray.len_slice]
    have : TLA.TArray.len st.prev_buff = th.buffSz := h_prev_buff_len
    omega
  have hin : ∀ j : ℤ, 0 ≤ j → j < n → TLA.TArray.get st.buff (st.prev_curr - st.prev_lo + j) = TLA.TArray.get (TLA.TArray.slice data 0 n) j := by
    intro j hj0 hjk
    rw [hbuff', TLA.LawfulTArray.get_concat_left _ _ _ (by omega) (by rw [TLA.LawfulTArray.len_concat]; omega),
      TLA.LawfulTArray.get_concat_right _ _ _ (by omega) (by omega)]
    congr 1
    omega
  have hout : ∀ j : ℤ, 0 ≤ j → j < th.buffSz → (j < st.prev_curr - st.prev_lo ∨ st.prev_curr - st.prev_lo + n ≤ j) → TLA.TArray.get st.buff j = TLA.TArray.get st.prev_buff j := by
    intro j hj0 hjb hj
    have hpl : TLA.TArray.len st.prev_buff = th.buffSz := h_prev_buff_len
    rcases hj with hj | hj
    · rw [hbuff', TLA.LawfulTArray.get_concat_left _ _ _ hj0 (by rw [TLA.LawfulTArray.len_concat]; omega),
        TLA.LawfulTArray.get_concat_left _ _ _ hj0 (by omega), TLA.LawfulTArray.get_slice _ _ _ _ hj0 (by omega)]
      congr 1
      omega
    · rw [hbuff', TLA.LawfulTArray.get_concat_right _ _ _ (by rw [TLA.LawfulTArray.len_concat]; omega) (by rw [TLA.LawfulTArray.len_concat]; omega),
        TLA.LawfulTArray.len_concat, TLA.LawfulTArray.get_slice _ _ _ _ (by omega) (by omega)]
      congr 1
      omega
  have key : ∀ (L P : Array symbol),
      st.length = ↑L.size →
      (∀ i : ℤ, st.lo ≤ i → (i < if st.lo + th.buffSz ≤ st.length then st.lo + th.buffSz else st.length) →
        TLA.TArray.get L i = (if h : st.lo ≤ i ∧ (i - st.lo).toNat < st.buff.size then st.buff[(i - st.lo).toNat] else ArrayOutside.read st.buff (i - st.lo))) →
      (∀ i : ℤ, 0 ≤ i → i < st.length → (st.lo ≤ i → (if st.lo + th.buffSz ≤ st.length then st.lo + th.buffSz else st.length) ≤ i) →
        TLA.TArray.get L i = if 0 ≤ i ∧ i < ↑st.fileContent.size then TLA.TArray.get st.fileContent i else th.arbSym) →
      st.prev_length = ↑P.size →
      (∀ i : ℤ, st.prev_lo ≤ i → (i < if st.prev_lo + th.buffSz ≤ st.prev_length then st.prev_lo + th.buffSz else st.prev_length) →
        TLA.TArray.get P i = (if h : st.prev_lo ≤ i ∧ (i - st.prev_lo).toNat < st.prev_buff.size then st.prev_buff[(i - st.prev_lo).toNat] else ArrayOutside.read st.prev_buff (i - st.prev_lo))) →
      (∀ i : ℤ, 0 ≤ i → i < st.prev_length → (st.prev_lo ≤ i → (if st.prev_lo + th.buffSz ≤ st.prev_length then st.prev_lo + th.buffSz else st.prev_length) ≤ i) →
        TLA.TArray.get P i = if 0 ≤ i ∧ i < ↑st.prev_fileContent.size then TLA.TArray.get st.prev_fileContent i else th.arbSym) →
      L = TLA.TArray.write P st.prev_curr (TLA.TArray.slice data 0 n) th.arbSym := by
    intro L P hA hB hC hD hE hF
    rw [hlo] at hB hC
    rw [hfc] at hC
    refine W L P st.buff st.prev_buff st.prev_fileContent (TLA.TArray.slice data 0 n) st.prev_lo st.prev_curr n st.prev_length st.length th.buffSz th.arbSym ?_ ?_ ?_ ?_ ?_ ?_ hin hout ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · exact lB
    · split_ifs at hlen <;> omega
    · intro j hj0 hjb hpl
      exact h_prev_buff_tail_pad j hj0 hjb hpl
    · exact h_prev_fc_le_length
    · exact hD.symm
    · intro i hi hi'
      refine (hE i hi (by simp only [Int.min_def] at hi'; split_ifs at hi' ⊢ <;> omega)).trans (e1 _ _ _ hi)
    · intro i hi0 hil hnot
      exact hF i hi0 hil (by intro h; simp only [Int.min_def] at hnot; split_ifs at hnot ⊢ <;> omega)
    · exact hA.symm
    · intro i hi hi'
      refine (hB i hi (by simp only [Int.min_def] at hi'; split_ifs at hi' ⊢ <;> omega)).trans (e1 _ _ _ hi)
    · intro i hi0 hil hnot
      exact hC i hi0 hil (by intro h; simp only [Int.min_def] at hnot; split_ifs at hnot ⊢ <;> omega)
  refine ⟨n, by omega, by omega, by omega, by omega, ?_⟩
  refine (key _ _ h_Inv1.1 h_Inv3 h_Inv4 h_prev_Inv1 h_prev_Inv3 h_prev_Inv4).trans ?_
  have e1' : max n 0 = n := (by omega)
  have e2 : max 0 (-st.prev_curr) = 0 := (by omega)
  have e3 : (if st.prev_curr ≤ 0 then -st.prev_curr else 0) = 0 := (by split_ifs <;> omega)
  have e4 : max 0 (st.prev_curr + n) = st.prev_curr + n := (by omega)
  have e5 : (if 0 ≤ st.prev_curr + n then st.prev_curr + n else 0) = st.prev_curr + n := (by split_ifs <;> omega)
  simp [TLA.TArray.write, TLA.TArray.resize, TLA.TArray.concat, TLA.TArray.slice, TLA.TArray.len, TLA.TArray.replicate, e1', e2, e3, e4, e5, Int.min_def]
  apply Array.ext <;> (try intro i hi₁ hi₂) <;> simp [Array.getElem_append, e1', e2, e3, e4, e5]

@[veil]
theorem Write1Correct_derived (ρ : Type) (σ : Type) (symbol : Type) [symbol_dec_eq : DecidableEq.{1} symbol]
    [symbol_inhabited : Inhabited.{1} symbol] [outside : TLA.ArrayOutside symbol] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain symbol (Array symbol) __veil_f)
          (State.Label.toCodomain symbol (Array symbol) __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory symbol (Array symbol)) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ symbol symbol_dec_eq symbol_inhabited (Array symbol)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
          (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
          (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
          (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) ρ_sub th) →
        (@Inv1 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
            (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
            (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
            (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
            ρ_sub th st) →
          (@Inv3 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
              (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
              (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
              (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@Inv4 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                σ_sub ρ_sub th st) →
              (@fc_le_length ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                  σ_sub ρ_sub th st) →
                (@prev_lo_range ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                    (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                    (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                    (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                    (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep χ_rep_lawful
                    σ_sub ρ_sub th st) →
                  (@prev_length_range ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                      (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                      (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                      (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                      (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@prev_buff_len ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                        (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                        (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                        (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                        (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@prev_fc_le_length ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                          (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                          (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                          (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                          (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@prev_buff_tail_pad ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                            (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                            (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                            (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                            (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) →
                          (@prev_Inv1 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                              (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                              (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                              (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                              (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@prev_Inv3 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@prev_Inv4 ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@Write1Correct ρ σ symbol symbol_dec_eq symbol_inhabited (Array symbol)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_dec_eq symbol symbol_dec_eq)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arr_inhabited symbol) outside
                                  (@_root_.BufferedRandomAccessFile.proof_inst.arrays symbol outside)
                                  (@_root_.BufferedRandomAccessFile.proof_inst.inputWords symbol outside) χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [Inv1, Inv3, Inv4, fc_le_length, prev_lo_range, prev_length_range, prev_buff_len, prev_fc_le_length, prev_buff_tail_pad, prev_Inv1, prev_Inv3, prev_Inv4]
  right
  intro v hv h1 h2 h3 hbuff hcurr hdirty hlen hlo hdisk hfc hfp
  refine ⟨h3, hcurr, ?_⟩
  have H : ∀ L P : Array symbol, st.length = TLA.TArray.len L →
      (∀ i, st.prev_lo ≤ i → i < min (st.prev_lo + th.buffSz) st.length → TLA.TArray.get L i = TLA.TArray.get st.buff (i - st.prev_lo)) →
      (∀ i, 0 ≤ i → i < st.length → ¬ (st.prev_lo ≤ i ∧ i < min (st.prev_lo + th.buffSz) st.length) →
        TLA.TArray.get L i = (if 0 ≤ i ∧ i < TLA.TArray.len st.prev_fileContent then TLA.TArray.get st.prev_fileContent i else th.arbSym)) →
      st.prev_length = TLA.TArray.len P →
      (∀ i, st.prev_lo ≤ i → i < min (st.prev_lo + th.buffSz) st.prev_length → TLA.TArray.get P i = TLA.TArray.get st.prev_buff (i - st.prev_lo)) →
      (∀ i, 0 ≤ i → i < st.prev_length → ¬ (st.prev_lo ≤ i ∧ i < min (st.prev_lo + th.buffSz) st.prev_length) →
        TLA.TArray.get P i = (if 0 ≤ i ∧ i < TLA.TArray.len st.prev_fileContent then TLA.TArray.get st.prev_fileContent i else th.arbSym)) →
      L = TLA.TArray.write P st.prev_curr (TLA.TArray.replicate 1 v) th.arbSym := by
    intro L P hLlen hL3 hL4 hPlen hP3 hP4
    have hb : st.buff = TLA.TArray.set st.prev_buff (st.prev_curr - st.prev_lo) v := by
      rw [hbuff, if_neg (by omega)]
      show _ = (if st.prev_curr - st.prev_lo < 0 then _ else _)
      rw [if_neg (by omega)]
    have hbl : TLA.TArray.len st.prev_buff = th.buffSz := h_prev_buff_len
    refine braf_write_window L P st.buff st.prev_buff st.prev_fileContent (TLA.TArray.replicate 1 v) st.prev_lo st.prev_curr 1 st.prev_length st.length th.buffSz th.arbSym h_prev_lo_range.1 h1 (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ h_prev_fc_le_length hPlen.symm hP3 hP4 hLlen.symm hL3 hL4
    · rw [TLA.LawfulTArray.len_replicate]; omega
    · rw [hlen, hcurr, Int.max_def]
    · intro j hj0 hj1
      have : j = 0 := by omega
      subst this
      rw [hb, TLA.LawfulTArray.get_set _ _ _ _ (by omega) (by omega), if_pos (by omega), TLA.LawfulTArray.get_replicate _ _ _ (by omega) (by omega)]
    · intro j hj0 hj1 hj2
      rw [hb, TLA.LawfulTArray.get_set _ _ _ _ hj0 (by omega), if_neg (by omega)]
    · exact h_prev_buff_tail_pad
  simp only [hlo, hfc] at h_Inv1 h_Inv3 h_Inv4 ⊢
  have key := H _ _ h_Inv1.1
    (fun i a b => by
      have := h_Inv3 i a (by rw [Int.min_def] at b; exact b)
      simpa [TLA.TArray.get, arrayRead, sub_nonneg] using this)
    (fun i a b c => by
      exact h_Inv4 i a b (fun hl => by
        simp only [Int.min_def] at c; split_ifs at c ⊢ <;> omega))
    h_prev_Inv1
    (fun i a b => by
      have := h_prev_Inv3 i a (by rw [Int.min_def] at b; exact b)
      simpa [TLA.TArray.get, arrayRead, sub_nonneg] using this)
    (fun i a b c => by
      exact h_prev_Inv4 i a b (fun hl => by
        simp only [Int.min_def] at c; split_ifs at c ⊢ <;> omega))
  refine key.trans ?_
  have hc0 : 0 ≤ st.prev_curr := by omega
  have e2 : max 0 (-st.prev_curr) = 0 := (by omega)
  have e3 : (if st.prev_curr ≤ 0 then -st.prev_curr else 0) = 0 := (by split_ifs <;> omega)
  have e4 : max 0 (st.prev_curr + 1) = st.prev_curr + 1 := (by omega)
  have e5 : (if 0 ≤ st.prev_curr + 1 then st.prev_curr + 1 else 0) = st.prev_curr + 1 := (by split_ifs <;> omega)
  simp [TLA.TArray.write, TLA.TArray.resize, TLA.TArray.concat, TLA.TArray.slice, TLA.TArray.len, TLA.TArray.replicate, e2, e3, e4, e5, Int.min_def]
  apply Array.ext <;> (try intro i hi₁ hi₂) <;> simp [Array.getElem_append, e2, e3, e4, e5]
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/bufferedrandomaccessfile/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BufferedRandomAccessFile
