import VeilRefinement.Frontend
import VeilRefinement.TLA.ArrayEnumeration

/-! BufferedRandomAccessFileModel and its source safety and action goals. -/
private abbrev logicalFileContents [TLA.TArray α σ] (file buff : σ)
    (lo length buffSz : Int) (pad : α) : σ :=
  let relevant := TLA.TArray.slice buff 0 (min buffSz (length - lo))
  if TLA.TArray.len relevant > 0 then TLA.TArray.write file lo relevant pad else file

veil module BufferedRandomAccessFileConcrete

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

-- INVEIL_INVARIANTS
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
      let proj := Lean.mkIdent (`BufferedRandomAccessFileConcrete.State ++ field)
      let label := Lean.mkIdent (`BufferedRandomAccessFileConcrete.State.Label ++ field)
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

-- INVEIL_CHECK
#register_module

end BufferedRandomAccessFileConcrete
