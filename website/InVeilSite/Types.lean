/-! Data types for the experiment results shown on the site. -/

namespace InVeilSite

inductive Status where
  | solved | unsolved | violation | missing
deriving BEq, Repr, Inhabited

/-- One tool's outcome on one specification. `links` are labelled GitHub URLs. -/
structure Outcome where
  status : Status
  cost : Option Float
  minutes : Option Float
  links : List (String × String)
deriving Inhabited

/-- A property InVeil proved: `kind` is safety, liveness, temporal, refinement or theorem.
`defUrl` points at its declaration (empty for refinements, which have none of their own) and
`proofUrl` at the theorem or proof block that proves it; all URLs are GitHub line ranges. -/
structure Target where
  kind : String
  name : String
  defUrl : String
  proofUrl : String
  /-- The full name of the Lean theorem at `proofUrl`. -/
  theoremName : String
  /-- The TLA+ THEOREM in the TLAPS-Bench task that states the property, and its name
  ("THEOREM" when unnamed); empty when no theorem mentions the property. -/
  specUrl : String
  specTheorem : String
deriving Inhabited

/-- A saved InVeil proof package under results/TLAPS-Bench/proofs. -/
structure Package where
  /-- Lake commands that check the package with Lean alone. -/
  replay : List String
  targets : List Target
  /-- Labelled links to the package's models and invariant, as line ranges. -/
  files : List (String × String)
  /-- The refinement steps, by name, each linked to its Lean file. -/
  steps : List (String × String)
deriving Inhabited

/-- A row of the TLAPS-Bench comparison. `hard` marks the hardest specifications, listed first. -/
structure SpecRow where
  name : String
  url : String
  hard : Bool
  tlaps : Outcome
  inveil : Outcome
  /-- The TLA+ side: the TLAPS proof of each theorem and the task's modules, as line ranges. -/
  tlaLinks : List (String × String)
  packages : List Package
deriving Inhabited

/-- A pointer into a proof file on GitHub. -/
structure Highlight where
  title : String
  path : String
  lines : Option (Nat × Nat)
  url : String
  desc : String
deriving Inhabited

/-- A BFT case study. -/
structure BftRow where
  name : String
  sourceLang : String
  source : String
  actions : Nat
  clauses : Nat
  validation : String
  proved : Bool
  minutes : Option Float
  cost : Option Float
  traceSteps : Nat
  dirUrl : String
  /-- The Lake command that checks the safety theorem; empty for violations. -/
  check : String
  summary : String
  highlights : List Highlight
deriving Inhabited

end InVeilSite
