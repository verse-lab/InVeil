/-! Replay the extracted Veil actions on the second equivocation in ByzantineFloor. -/
#gen_executable

namespace ForkReplay

open SteelheadValidation
open Veil Veil.ModelChecker

abbrev ReplayState := FixtureStateFor 30
abbrev ReplayLabel := Label (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading decision_IndT

def system :=
  letI : LogSwitch := ⟨false⟩
  enumerableTransitionSystem (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading
    decision_IndT forkTheory

def localView (s : ReplayState) : Fin 4 → BlockSet :=
  (instFieldRepresentation (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading
    decision_IndT State.Label.view).get s.view

def log (s : ReplayState) : Fin 4 → ForkLog :=
  (instFieldRepresentation (Fin 4) ForkBlock (Fin 4) BlockSet Periods ForkLog ForkReading
    decision_IndT State.Label.outputLog).get s.outputLog

def matching (s : ReplayState) (a : ReplayLabel) : List ReplayState :=
  (system.tr forkTheory s).successes.filterMap fun (label, next) =>
    if label == a then some next else none

def step (s : ReplayState) (a : ReplayLabel) : IO ReplayState := do
  match matching s a with
  | [next] =>
    unless decide (prefixAgreement forkTheory next) &&
        decide (periodPrefixAgreement forkTheory next) &&
        decide (ledgerPrefixAgreement forkTheory next) &&
        decide (ledgerIntegrity forkTheory next) &&
        decide (ledgerNoDuplicates forkTheory next) do
      throw (IO.userError s!"Steelhead safety failed after {repr a}")
    return next
  | _ => throw (IO.userError s!"expected exactly one successor for {repr a}")

def replay : IO Unit := do
  let [initial] := system.initStates
    | throw (IO.userError "expected exactly one initial state")
  unless (matching initial (.Deliver 1 12)).isEmpty && (matching initial (.Propose 13)).isEmpty &&
      (matching initial (.ByzPropose 17)).isEmpty && (matching initial (.ByzPropose 16)).isEmpty do
    throw (IO.userError "delivery, honest-parent or Byzantine-author guard did not hold")
  let s ← step initial (.ByzPropose 12)
  let s ← step s (.ByzPropose 29)
  unless (matching s (.ByzPropose 29)).isEmpty do
    throw (IO.userError "a signed block could be proposed twice")
  let s ← step s (.Deliver 1 12)
  let s ← step s (.Deliver 2 29)
  let split := localView s
  unless contains (split 1) (12 : ForkBlock) && !contains (split 1) (29 : ForkBlock) &&
      contains (split 2) (29 : ForkBlock) && !contains (split 2) (12 : ForkBlock) do
    throw (IO.userError "honest receivers did not observe distinct forks")
  let mut s := s
  for b in (List.finRange 30).filter (fun b => 3 ≤ forkRound b && b != 12 && b != 29) do
    let author := forkAuthor b
    if author == 0 then
      s ← step s (.ByzPropose b)
    else
      for p in (List.finRange 30).filter (fun p => forkParent true p b) do
        if !contains (localView s author) p then
          s ← step s (.Deliver author p)
      let blocked := (matching s (.Propose b)).isEmpty
      if (b == 21 || b == 26) && !blocked then
        throw (IO.userError "proposal ignored a vote or leader wait")
      if blocked then
        s ← step s (.LeaderTimeout b)
      s ← step s (.Propose b)
  for n in ([1, 2] : List (Fin 4)) do
    -- Before delivery of the certificate round, the first control slot waits.
    unless (matching s (.ScanInterval n)).isEmpty do
      throw (IO.userError "control advanced before receiving its quorum")
    for b in ([24, 25] : List ForkBlock) do
      s ← step s (.Deliver n b)
    unless !decide (coinReady (localView s n) 2 forkTheory) &&
        (matching s (.ScanInterval n)).isEmpty do
      throw (IO.userError "fewer than three shares opened the coin")
    s ← step s (.Deliver n 26)
    unless decide (coinReady (localView s n) 2 forkTheory) do
      throw (IO.userError "a quorum of three distinct shares did not open the coin")
    s ← step s (.Deliver n 27)
    s ← step s (.ScanInterval n)
    s ← step s (.Publish n)
    for _ in List.range 12 do
      s ← step s (.Linearize n)
    unless (matching s (.Linearize n)).isEmpty do
      throw (IO.userError "linearization did not consume both leaders")
  unless periodsOf s 1 == [2, 2] && periodsOf s 2 == [2, 2] &&
      (log s 1).map Fin.val == [5, 9] && log s 1 == log s 2 do
    throw (IO.userError s!"unexpected periods/logs: {repr (periodsOf s 1, log s 1)}")
  unless (ledgerOf s 1).map Fin.val == [0, 1, 2, 3, 5, 28, 4, 6, 7, 9] &&
      ledgerOf s 1 == ledgerOf s 2 do
    throw (IO.userError s!"unexpected ledgers: {repr (ledgerOf s 1, ledgerOf s 2)}")
  IO.println "Steelhead Veil replay reached all seven actions and matched both leader and block logs."

#eval replay

end ForkReplay

namespace RotatingReplay

open SteelheadValidation
open Veil Veil.ModelChecker

abbrev ReplayState := FixtureStateFor 172
abbrev ReplayLabel := Label (Fin 4) Block (Fin 4) BlockSet Periods Log Reading decision_IndT

def system :=
  letI : LogSwitch := ⟨false⟩
  enumerableTransitionSystem (Fin 4) Block (Fin 4) BlockSet Periods Log Reading
    decision_IndT configuredTheory

def step (s : ReplayState) (a : ReplayLabel) : IO ReplayState := do
  let next := (system.tr configuredTheory s).successes.filterMap fun (label, next) =>
    if label == a then some next else none
  match next with
  | [s] => return s
  | _ => throw (IO.userError s!"expected exactly one rotating-stall successor for {repr a}")

def replay : IO Unit := do
  let [initial] := system.initStates
    | throw (IO.userError "expected exactly one rotating-stall initial state")
  let mut s ← step initial (.Deliver 1 168)
  for _ in List.range 4 do
    s ← step s (.ScanInterval 1)
  unless (periodsOf s 1).take 4 == [4, 4, 1, 1] do
    throw (IO.userError s!"unexpected period history in Veil transitions: {periodsOf s 1}")
  IO.println "Steelhead Veil replay exercised the rotating-stall interval scans."

#eval replay

end RotatingReplay
