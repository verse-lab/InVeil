import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«bufferedrandomaccessfile».Original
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

/-!
# BufferedRandomAccessFile refines RandomAccessFileAbstract

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

veil module RandomAccessFileAbstract

open TLA TLA.TArray

attribute [local smtSimp] TLA.TArray.write TLA.TArray.resize Int.min_def Int.max_def

type symbol
type arr
instantiate outside : TLA.ArrayOutside symbol
instantiate arrays : TLA.TArray symbol arr
instantiate inputWords : TLA.ArrayEnumeration symbol arr

immutable relation isSymbol : symbol → Bool
immutable individual arbSym : symbol
immutable individual maxOffset : Int

individual fileContent : arr
individual filePointer : Int

#gen_state
prove_on_instantiation { arr := Array symbol }

assumption [arraySemantics] TLA.LawfulTArray symbol arr

theory ghost relation inSymbolDomain (s : symbol) := isSymbol s ∨ s = arbSym

after_init {
  fileContent := replicate (0 : Int) arbSym
  filePointer := (0 : Int)
}

action Seek {
  let pos : Int :| (0 : Int) ≤ pos ∧ pos ≤ maxOffset
  filePointer := pos
}

action SetLength {
  let n : Int :| (0 : Int) ≤ n ∧ n ≤ maxOffset
  let oldLen := len fileContent
  fileContent := resize fileContent n arbSym
  if oldLen > n ∧ filePointer > n then
    filePointer := n
  else
    let pos : Int :| (0 : Int) ≤ pos ∧ pos ≤ maxOffset
    filePointer := pos
}

action Read {
  let dl : Int :| (1 : Int) ≤ dl ∧ dl ≤ maxOffset
  let data : arr :| len data = dl
  require ∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)
  require data = slice fileContent filePointer (min (filePointer + dl) (len fileContent))
  filePointer := filePointer + dl
}

action Write {
  let dl : Int :| (1 : Int) ≤ dl ∧ dl ≤ maxOffset
  let data : arr :| len data = dl
  require ∀ i : Int, (0 : Int) ≤ i → i < dl → inSymbolDomain (get data i)
  require filePointer + dl ≤ maxOffset
  fileContent := write fileContent filePointer data arbSym
  filePointer := filePointer + dl
}

set_option synthInstance.maxHeartbeats 0
#gen_spec

-- The mapped array operations are shared with the concrete model. For exact
-- finite validation, Lean proves this assumption on the selected carrier.
instance {symbol arr : Type} [DecidableEq symbol] [Inhabited symbol]
    [DecidableEq arr] [Inhabited arr] [TLA.ArrayOutside symbol] [TLA.TArray symbol arr]
    [TLA.ArrayEnumeration symbol arr] [law : TLA.LawfulTArray symbol arr] (th : Theory symbol arr) :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions
      (Assumptions (ρ := Theory symbol arr) symbol arr th) := ⟨law⟩

#register_module
end RandomAccessFileAbstract

/-! ## Refinement map -/

-- The two substitutions in the upstream RAF instance.
refinement_map Safety {
  sorts symbol := symbol
        arr := arr
  theory_map th => {
    isSymbol := th.isSymbol
    arbSym := th.arbSym
    maxOffset := th.maxOffset
  }
  state_map c => {
    fileContent := BufferedRandomAccessFile.BufferedFileGoals.logicalContent th c
    filePointer := c.curr
  }
}

#refinement_goal Safety : BufferedRandomAccessFile => RandomAccessFileAbstract

/-! ## Forward simulation -/

open BufferedRandomAccessFile

open Classical TLA TLA.TArray Veil

private abbrev logicalFileContents [TLA.TArray α σ] (file buff : σ)
    (lo length buffSz : Int) (pad : α) : σ :=
  let relevant := TLA.TArray.slice buff 0 (min buffSz (length - lo))
  if TLA.TArray.len relevant > 0 then TLA.TArray.write file lo relevant pad else file

private theorem logicalContent_eq {symbol arr : Type} [TLA.TArray symbol arr]
    (th : Theory symbol arr) (s : State (FieldAbstractType symbol arr)) :
    BufferedFileGoals.logicalContent th s =
      logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym := by
  rfl

/-- Simulation at a fixed interpretation of the model parameters. -/
theorem Safety.forwardSimulation (symbol arr : Type)
    [symbol_dec_eq : DecidableEq symbol] [symbol_inhabited : Inhabited symbol]
    [arr_dec_eq : DecidableEq arr] [arr_inhabited : Inhabited arr]
    [outside : TLA.ArrayOutside symbol] [arrays : TLA.TArray symbol arr]
    [inputWords : TLA.ArrayEnumeration symbol arr]
    (hInv : ∀ th s, (relationalTransitionSystem symbol arr).reachable th s →
      Invariants (Theory symbol arr) (State (FieldAbstractType symbol arr))
        symbol arr (FieldAbstractType symbol arr) th s) :
    VeilChain.Simulation (relationalTransitionSystem symbol arr)
      (RandomAccessFileAbstract.relationalTransitionSystem symbol arr)
      (Safety.theoryMap symbol arr) (Safety.stateMap symbol arr)
      (relationalTransitionSystem symbol arr).reachable := by
  constructor
  · intro th h
    have := @lawfulArrays symbol arr (fun a b => Classical.propDecidable (a = b)) _ (fun a b => Classical.propDecidable (a = b)) _ _ _ _ th h
    exact this
  · intro th s h hi
    veil_dsimp only [Init, RandomAccessFileAbstract.Init] at hi ⊢
    simp only [nextSimp, substateSimp] at hi ⊢
    have law := @lawfulArrays symbol arr (fun a b => Classical.propDecidable (a = b)) _ (fun a b => Classical.propDecidable (a = b)) _ _ _ _ th h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb⟩ := h
    subst hi
    simp only [Safety.stateMap, logicalContent_eq, logicalFileContents]
    veil_dsimp +instances only [substateSimp, Safety.theoryMap]
    have hb' : th.buffSz ≥ 1 := hb
    have hlen : len (slice (replicate th.buffSz th.arbSym : arr) 0 (min th.buffSz (0 - 0))) = 0 := by
      rw [law.len_slice]; omega
    rw [hlen]
    simp
  · intro th s lbl post hass hr hs
    have hrp : (relationalTransitionSystem symbol arr).reachable th post :=
      RelationalTransitionSystem.reachable.step s post hr ⟨lbl, hs⟩
    have hI := hInv th s hr
    have hI' := hInv th post hrp
    simp only [Invariants] at hI hI'
    have law := @lawfulArrays symbol arr (fun a b => Classical.propDecidable (a = b)) _ (fun a b => Classical.propDecidable (a = b)) _ _ _ _ th hass
    cases lbl
    case FlushBuffer =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hd, hs⟩ := hs
      obtain ⟨-, -, -, -, -, hF, -⟩ := hI'
      right
      split_ifs at hs with hn
      · subst post
        veil_dsimp only [FlushBufferCorrect, sourceStutters, wasFlush, logicalFile, prevLogicalFile] at hF
        veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hF
        simp only [Safety.stateMap, BufferedFileGoals.logicalContent]
        rcases hF with hst | hF
        · exact absurd hst.1 (by simp [hd])
        · obtain ⟨-, hL⟩ := hF (by simp [hd, hn])
          rw [hL]
      · subst post
        rfl
    case Seek =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Seek, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      obtain ⟨x, hx0, hx1, hcl, hs⟩ := hs
      refine ⟨x, hx0, hx1, ?_⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hclog, -, -, -, -, -, -, -, -, -⟩ := hI
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hclog', -, -, -, -, -, -, -, -, -⟩ := hI'
      split_ifs at hs with hout
      · have hd := hcl hout
        subst post
        veil_dsimp only [clean_logical, logicalFile] at hclog hclog'
        veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hclog hclog'
        simp only [Safety.stateMap, BufferedFileGoals.logicalContent]
        rw [hclog hd, hclog' hd]
      · subst post
        rfl
    case SetLength =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.SetLength, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      simp only [Safety.stateMap, Safety.theoryMap, logicalContent_eq]
      obtain ⟨-, hInv1', hInv3', hInv4', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI'
      obtain ⟨-, hInv1, hInv3, hInv4, -, -, -, -, -, -, -, -, -, hcurr, hlor, hbl, -, -, -, -, -, hfcle, -, -, hbtp, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI
      veil_dsimp only [Inv1, Inv3, Inv4, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hInv1' hInv3' hInv4'
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hInv1' hInv3' hInv4'
      veil_dsimp only [Inv1, Inv3, Inv4, curr_range, lo_range, fc_le_length, buff_tail_pad, buff_len, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hInv1 hInv3 hInv4 hcurr hlor hfcle hbtp hbl
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hInv1 hInv3 hInv4 hcurr hlor hfcle hbtp hbl
      obtain ⟨x, hx0, hx1, hs⟩ := hs
      refine ⟨x, hx0, hx1, ?_⟩
      have hpost : post.fileContent = resize s.fileContent x th.arbSym ∧
          post.buff = concat (slice s.buff 0 (max 0 (min th.buffSz (x - s.lo))))
            (replicate (th.buffSz - max 0 (min th.buffSz (x - s.lo))) th.arbSym) ∧
          post.lo = s.lo ∧ post.length = x ∧ post.curr = (if s.curr > x then x else s.curr) := by
        split_ifs at hs
        · subst post
          exact ⟨rfl, rfl, rfl, rfl, (if_pos ‹s.curr > x›).symm⟩
        · subst post
          exact ⟨rfl, rfl, rfl, rfl, (if_neg ‹¬ s.curr > x›).symm⟩
        · obtain ⟨y, -, -, hs⟩ := hs
          subst post
          exact ⟨rfl, rfl, rfl, rfl, (if_pos ‹s.curr > x›).symm⟩
        · obtain ⟨y, -, -, hs⟩ := hs
          subst post
          exact ⟨rfl, rfl, rfl, rfl, (if_neg ‹¬ s.curr > x›).symm⟩
      obtain ⟨hpfc, hpbuff, hplo, hplen, hpcurr⟩ := hpost
      rw [hplo, hplen] at hInv1' hInv3' hInv4'
      haveI := law
      have hkey : logicalFileContents post.fileContent post.buff s.lo x th.buffSz th.arbSym =
          resize (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym) x th.arbSym :=
        braf_resize_window (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym)
          (logicalFileContents post.fileContent post.buff s.lo x th.buffSz th.arbSym)
          s.buff post.buff s.fileContent post.fileContent s.lo x s.length th.buffSz th.arbSym
          hlor.1 hx0
          (fun i hi0 hi1 => by rw [hpfc]; exact TLA.TArray.get_resize s.fileContent x i th.arbSym hi0 hi1)
          (by rw [hpfc, TLA.TArray.len_resize]; omega)
          (fun j hj0 hj1 hj2 => by
            obtain ⟨k, hk⟩ : ∃ k, k = max 0 (min th.buffSz (x - s.lo)) := ⟨_, rfl⟩
            rw [hpbuff, ← hk]
            have hsl := law.len_slice s.buff 0 k
            rw [law.get_concat_left (slice s.buff 0 k) (replicate (th.buffSz - k) th.arbSym) j hj0 (by omega),
              law.get_slice s.buff 0 k j hj0 (by omega), Int.zero_add])
          hbtp hfcle hInv1.1.symm hInv3 hInv4 hInv1'.1.symm hInv3' hInv4'
      rw [hplo, hplen, hkey, hpcurr]
      by_cases hB : s.curr > x
      · rw [if_pos hB]
        by_cases hA : len (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym) > x
        · have hc : len (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym) > x ∧
              s.curr > x := ⟨hA, hB⟩
          exact (if_pos hc).mpr rfl
        · have hc : ¬ (len (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym) > x ∧
              s.curr > x) := fun h => hA h.1
          exact (if_neg hc).mpr ⟨x, hx0, hx1, rfl⟩
      · rw [if_neg hB]
        have hc : ¬ (len (logicalFileContents s.fileContent s.buff s.lo s.length th.buffSz th.arbSym) > x ∧
            s.curr > x) := fun h => hB h.2
        exact (if_neg hc).mpr ⟨s.curr, hcurr.1, hcurr.2, rfl⟩
    case Read1 b =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Read, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      simp only [Safety.stateMap, Safety.theoryMap, BufferedFileGoals.logicalContent]
      obtain ⟨-, -, -, -, -, -, -, -, -, hR1C', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlenr, hcurr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI
      veil_dsimp only [Read1Correct, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hR1C'
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hR1C'
      veil_dsimp only [length_range, curr_range, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hlenr hcurr
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hlenr hcurr
      obtain ⟨hbd, hlo, hhi, hlt, hbv, hs⟩ := hs
      subst post
      dsimp only at hR1C' ⊢
      have hlen1 : len (replicate 1 b : arr) = 1 := by rw [law.len_replicate]; omega
      rcases hR1C' with hst | hR
      · exfalso
        obtain ⟨-, -, hc, -⟩ := hst
        omega
      · obtain ⟨h1, h2, h3⟩ := hR b hbd ⟨⟨hlo, hhi⟩, hlt, hbv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hlen1] at h1 h2
        refine ⟨1, le_refl _, by omega, replicate 1 b, hlen1, ?_, h1, ?_⟩
        · intro i hi0 hi1
          rw [law.get_replicate 1 i b hi0 hi1]
          exact hbd
        · rw [h3]
    case Write1 b =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Write, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      simp only [Safety.stateMap, Safety.theoryMap, BufferedFileGoals.logicalContent]
      obtain ⟨-, -, -, -, -, -, -, -, hW1C', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlenr, hcurr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI
      veil_dsimp only [Write1Correct, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hW1C'
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hW1C'
      veil_dsimp only [length_range, curr_range, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hlenr hcurr
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hlenr hcurr
      obtain ⟨hbd, hmo, hlo, hhi, hs⟩ := hs
      subst post
      dsimp only at hW1C' ⊢
      have hlen1 : len (replicate 1 b : arr) = 1 := by rw [law.len_replicate]; omega
      rcases hW1C' with hst | hW
      · exfalso
        obtain ⟨-, -, hc, -⟩ := hst
        omega
      · obtain ⟨h1, h2, h3⟩ := hW b hbd ⟨⟨hlo, hhi⟩, hmo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hlen1] at h1 h2
        refine ⟨1, le_refl _, by omega, replicate 1 b, hlen1, ?_, h1, ?_⟩
        · intro i hi0 hi1
          rw [law.get_replicate 1 i b hi0 hi1]
          exact hbd
        · rw [h3]
    case Read =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Read, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      simp only [Safety.stateMap, Safety.theoryMap, BufferedFileGoals.logicalContent]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRC', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI'
      veil_dsimp only [ReadCorrect, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hRC'
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hRC'
      obtain ⟨dl, hdl1, hdl2, data, hlen, hsym, hlo, hhi, hrd, hdata, hs⟩ := hs
      subst post
      dsimp only at hRC' ⊢
      have hsl := law.len_slice s.buff (s.curr - s.lo) (s.curr - s.lo + min dl (min (s.lo + th.buffSz) s.length - s.curr))
      rw [← hdata, hlen] at hsl
      rcases hRC' with hst | hR
      · exfalso
        obtain ⟨-, -, hc, -⟩ := hst
        omega
      · obtain ⟨h1, h2, h3⟩ := hR dl hdl1 (by omega) data hlen hsym ⟨⟨hlo, hhi⟩, hrd, by rw [hlen]; exact hdata, by rw [hlen], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hlen] at h1 h2
        refine ⟨dl, hdl1, hdl2, data, hlen, hsym, h1, ?_⟩
        rw [h2]
    case WriteAtMost =>
      veil_dsimp only [Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      left
      refine ⟨.Write, ?_⟩
      veil_dsimp only [RandomAccessFileAbstract.Next, RandomAccessFileAbstract.NextTr]
      simp only [nextSimp, substateSimp]
      simp only [Safety.stateMap, Safety.theoryMap, BufferedFileGoals.logicalContent]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hWAMC', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hI'
      veil_dsimp only [WriteAtMostCorrect, sourceStutters, wasFlush, wasSeek, wasWrite1, wasRead1, wasWriteAtMost, wasRead, projectedWrite, projectedRead, previousInv2, logicalFile, prevLogicalFile, diskF, bufferRead, inv2] at hWAMC'
      veil_dsimp +instances only [nextSimp, substateSimp, State.Label.toCodomain, State.Label.toDomain] at hWAMC'
      obtain ⟨dl, hdl1, hdl2, data, hlen, hsym, hlo, hhi, hmo, hs⟩ := hs
      subst post
      dsimp only at hWAMC' ⊢
      rcases hWAMC' with hst | hW
      · exfalso
        obtain ⟨-, -, hc, -⟩ := hst
        omega
      · obtain ⟨n, hn1, hn2, h1, h2, h3⟩ := hW dl hdl1 (by omega) data hlen hsym ⟨⟨hlo, hhi⟩, by rw [hlen]; exact hmo, by rw [hlen], by rw [hlen], rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hsl : len (slice data 0 n) = n := by rw [law.len_slice]; omega
        rw [hsl] at h1 h2
        refine ⟨n, hn1, by omega, slice data 0 n, hsl, ?_, h1, ?_⟩
        · intro i hi0 hi1
          rw [law.get_slice data 0 n i hi0 (by omega), Int.zero_add]
          exact hsym i hi0 (by omega)
        · rw [h3, h2]

/-- The safety proof establishes the invariant for `Array symbol`. -/
theorem Safety.refines (symbol : Type)
    [Inhabited symbol] [TLA.ArrayOutside symbol] :
    VeilChain.Simulation (relationalTransitionSystem symbol (Array symbol))
      (RandomAccessFileAbstract.relationalTransitionSystem symbol (Array symbol))
      (Safety.theoryMap symbol (Array symbol)) (Safety.stateMap symbol (Array symbol))
      (relationalTransitionSystem symbol (Array symbol)).reachable := by
  apply Safety.forwardSimulation
  exact BufferedRandomAccessFile.HeadCorrect symbol

#chain_audit Safety.refines certificate BufferedRandomAccessFile
