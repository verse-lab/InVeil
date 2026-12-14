module

public import Lean.Expr
public import Lean.Data.Json.Basic
import all Lean.Elab.Idbg

public section

namespace InVeil

/-- Store the exact constant and universe names of a proof across Lean workers. -/
def workerProofToJson (proof : Lean.Expr) : Lean.Json := Lean.Idbg.exprToJson proof

def workerProofFromJson? (json : Lean.Json) : Except String Lean.Expr := Lean.Idbg.exprFromJson? json

end InVeil
