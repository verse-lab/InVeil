import VeilRefinement.Frontend
import VeilRefinement.TLA.ArrayEnumeration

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
