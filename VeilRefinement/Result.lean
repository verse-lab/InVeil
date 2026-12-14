import Lean

namespace Veil.ModelChecker.Refinement.Result
open Lean

register_option refinement.resultKey : String := {
  defValue := ""
  descr := "Internal identity of a step in one refinement session" }

initialize events : IO.Ref (Array (String × Json)) ← IO.mkRef #[]
initialize completionTimes : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

/-- A time-limited walk that checked nothing is not passing evidence. -/
def normalize (json : Json) : Json := Id.run do
  if json.getObjValD "result" != .str "no_violation_found" ||
      (json.getObjValD "termination_reason").getObjValD "kind" != .str "time_limit" then return json
  if (json.getObjValAs? Nat "traces_run").toOption.getD 0 > 0 then return json
  if let .obj entries := json.getObjValD "transitions_checked" then
    if entries.toList.any (fun (_, v) => v.getNat?.toOption.getD 0 > 0) then return json
  return (json.setObjVal! "result" "budget_exhausted").setObjVal! "coverage" (toJson (0 : Nat))

def publish (key : String) (json : Json) : IO Unit := do
  let now ← IO.monoMsNow
  completionTimes.modify (·.insert key now)
  events.modify (·.push (key, normalize json))

def finishedAt (key : String) : IO (Option Nat) := do
  return (← completionTimes.get)[key]?

def latest (key : String) : IO (Option Json) := do
  return (← events.get).toList.reverse.findSome? fun (name, json) => if name == key then some json else none

end Veil.ModelChecker.Refinement.Result
