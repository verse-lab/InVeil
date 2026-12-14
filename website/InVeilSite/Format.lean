import VersoBlog
import InVeilSite.Types

/-! Number formatting and small HTML helpers. -/

open Verso.Output

namespace InVeilSite

def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def roundNat (x : Float) : Nat := if x ≤ 0 then 0 else x.round.toUInt64.toNat

/-- `45.91` as `"45.91"`. -/
def money (x : Float) : String :=
  let c := roundNat (x * 100)
  s!"{c / 100}.{pad2 (c % 100)}"

/-- Agent minutes as in the paper: `42m`, `5h 02m`. -/
def duration (x : Float) : String :=
  let m := roundNat x
  if m < 60 then s!"{m}m" else s!"{m / 60}h {pad2 (m % 60)}m"

/-- A coordinate with one decimal, for SVG. -/
def coord (x : Float) : String :=
  let neg := x < 0
  let t := roundNat (x.abs * 10)
  (if neg then "-" else "") ++ s!"{t / 10}.{t % 10}"

/-- Numbers with thousands separators: `5443` as `"5,443"`. -/
partial def thousands (n : Nat) : String :=
  if n < 1000 then toString n
  else
    let r := n % 1000
    thousands (n / 1000) ++ "," ++ (if r < 10 then s!"00{r}" else if r < 100 then s!"0{r}" else toString r)

def el (name : String) (attrs : Array (String × String) := #[]) (children : Array Html := #[]) : Html :=
  .tag name attrs (.seq children)

def txt (s : String) : Html := .text true s

def link (href text : String) (cls : String := "") : Html :=
  let attrs := #[("href", href)] ++ (if cls.isEmpty then #[] else #[("class", cls)])
  el "a" attrs #[txt text]

def extLink (href text : String) (cls : String := "") : Html :=
  let attrs := #[("href", href), ("target", "_blank"), ("rel", "noopener")] ++
    (if cls.isEmpty then #[] else #[("class", cls)])
  el "a" attrs #[txt text]

def Outcome.label (o : Outcome) : String :=
  match o.status with
  | .solved => "Solved"
  | .unsolved => "Unsolved"
  | .violation => "Violation found"
  | .missing => "—"

def Outcome.cls (o : Outcome) : String :=
  match o.status with
  | .solved => "solved"
  | .unsolved => "unsolved"
  | .violation => "violation"
  | .missing => "missing"

end InVeilSite
