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

/-- A property InVeil proved: `kind` is safety, liveness, refinement or theorem. -/
structure Target where
  kind : String
  name : String
  url : String
  /-- The Lean proof as the harness checks it, or empty (safety is proved by the invariant). -/
  proof : String
deriving Inhabited

/-- A saved InVeil proof package under results/TLAPS-Bench/proofs. -/
structure Package where
  replay : List String
  targets : List Target
  files : List (String × String)
deriving Inhabited

/-- A row of the TLAPS-Bench comparison. `hard` marks the hardest specifications, listed first. -/
structure SpecRow where
  name : String
  url : String
  hard : Bool
  tlaps : Outcome
  inveil : Outcome
  tlapsSolution : String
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
  summary : String
  highlights : List Highlight
deriving Inhabited

end InVeilSite
