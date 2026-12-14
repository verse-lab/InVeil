import VeilRefinement.Frontend

/-! Translation of `PirateShip/PirateShipProof/PirateShip.tla`
    (reached through `PirateShip/PirateShipProofDefs.tla`) and the eight
    state-invariant theorems of `PirateShip/PirateShipProof.tla`.

    Encoding choices:

    * `R` is the sort `replica`; `Cardinality` is `TSet.count`, with the
      immutable `allR` forced by `all_replicas_total` to contain every replica.
      `BR` is the immutable set `brSet`. The `*_count_lawful` and
      `rSet_filter_lawful` assumptions tie `count` and `filter` to
      membership (the `TSet` class does not), so `count` is the number of
      members of any set value.
    * Sets of QC indices (`SUBSET QC`, `QC == Nat`) are a second `TSet` over
      `Nat`. Sets of replicas inside batches (`auditQCVotes`) are `replicaSet`.
    * Sequences are `List`s (1-based TLA+ index `i` is list index `i - 1`).
      Batches and messages are structures; record field `type` is renamed
      `mtype` (Lean keyword) and the batch field `view` is `bview`.
    * Equality of batches/branches compares the set-valued fields
      extensionally (`batchEq`, `branchEq`), as TLA+ set equality does.
    * `Leader(v) == ReplicaSeq[(v % N) + 1]` uses an immutable `replicaSeq`
      constrained to be onto `R` on `0..N-1`, which is what the `CHOOSE`
      definition of `ReplicaSeq` says. -/

veil module PirateShipConcrete

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type replica
type replicaSet
instantiate rSet : TSet replica replicaSet
type qcSet
instantiate qSet : TSet Nat qcSet
type txn

@[veil_decl] inductive MsgType
| AppendEntries
| Vote
| ViewChange
| NewView
deriving instance Veil.Enumeration for MsgType

@[veil_decl] structure Batch (txn replicaSet qcSet : Type) where
  bview : Nat
  tx : List txn
  auditQC : qcSet
  auditQCVotes : replicaSet
  commitQC : qcSet

@[veil_decl] structure Msg (txn replicaSet qcSet : Type) where
  mtype : MsgType
  mview : Nat
  mbranch : List (Batch txn replicaSet qcSet)

/-! ### Pure helpers transcribed from `PirateShip.tla` and the community
modules (`SequencesExt`, `FiniteSetsExt`, `Functions`). -/

/-- `s[i]` for a 1-based `i`; `none` outside `1..Len(s)`. -/
def at1 {α : Type} (l : List α) (i : Nat) : Option α :=
  if i = 0 then none else l[i - 1]?

def selectLastAux {α : Type} (p : α → Bool) : List α → Nat → Nat → Nat
  | [], _, acc => acc
  | x :: xs, i, acc => selectLastAux p xs (i + 1) (if p x then i else acc)

/-- `SelectLastInSeq(s, Test)`: last 1-based index satisfying `Test`, else 0. -/
def selectLastIdx {α : Type} (p : α → Bool) (l : List α) : Nat :=
  selectLastAux p l 1 0

def selectFirstAux {α : Type} (p : α → Bool) : List α → Nat → Nat
  | [], _ => 0
  | x :: xs, i => if p x then i else selectFirstAux p xs (i + 1)

/-- `SelectInSeq(s, Test)`: first 1-based index satisfying `Test`, else 0. -/
def selectFirstIdx {α : Type} (p : α → Bool) (l : List α) : Nat :=
  selectFirstAux p l 1

/-- `Max(S)` for a set of naturals (`0` for the empty set, where it is
unspecified upstream; never applied to an empty set by the callers). -/
def qsMax {ν : Type} [TSet Nat ν] (s : ν) : Nat :=
  (TSet.toList s).foldl Nat.max 0

/-- Extensional set equality. -/
def setEq {α κ : Type} [TSet α κ] (a b : κ) : Bool :=
  decide (TSet.isSubset a b) && decide (TSet.isSubset b a)

/-- Batch equality, extensional on the set-valued fields. -/
def batchEq {τ ρ κ ν : Type} [DecidableEq τ] [TSet ρ κ] [TSet Nat ν]
    (x y : Batch τ κ ν) : Bool :=
  decide (x.bview = y.bview) && decide (x.tx = y.tx) &&
  setEq x.auditQC y.auditQC && setEq x.auditQCVotes y.auditQCVotes &&
  setEq x.commitQC y.commitQC

/-- Branch (sequence of batches) equality. -/
def branchEq {τ ρ κ ν : Type} [DecidableEq τ] [TSet ρ κ] [TSet Nat ν]
    (l1 l2 : List (Batch τ κ ν)) : Bool :=
  decide (l1.length = l2.length) && (l1.zip l2).all (fun p => batchEq p.1 p.2)

/-- `HighestCommitQC(b)`. -/
def highestCommitQC {τ κ ν : Type} [TSet Nat ν] (b : List (Batch τ κ ν)) : Nat :=
  match at1 b (selectLastIdx (fun x => !TSet.isEmpty x.commitQC) b) with
  | some x => qsMax x.commitQC
  | none => 0

/-- `HighestAuditQC(b)`. -/
def highestAuditQC {τ κ ν : Type} [TSet Nat ν] (b : List (Batch τ κ ν)) : Nat :=
  match at1 b (selectLastIdx (fun x => !TSet.isEmpty x.auditQC) b) with
  | some x => qsMax x.auditQC
  | none => 0

/-- `HighestQCOverQC(b)`; `SelectLastInSubSeq(b, 1, k, _)` is evaluated on
`b.take k` (elements of `SubSeq` beyond `Len(b)` are unspecified upstream). -/
def highestQCOverQC {τ κ ν : Type} [TSet Nat ν] (b : List (Batch τ κ ν)) : Nat :=
  let bb := b.take (highestAuditQC b)
  match at1 bb (selectLastIdx (fun x => !TSet.isEmpty x.auditQC) bb) with
  | some x => qsMax x.auditQC
  | none => 0

/-- `RUnanimity[i][S]` of `UnanimityScan(b, idx, r)`. `V(S, i) = R` is tested
as `R \subseteq V(S, i)`, equivalent because `V(S, i) \subseteq R`. -/
def unanimityAux {τ ρ κ ν : Type} [TSet ρ κ] [TSet Nat ν]
    (allR : κ) (b : List (Batch τ κ ν)) (idx : Nat) (r : ρ) : Nat → κ → ν
  | 0, _ => TSet.insert 0 (TSet.empty : ν)
  | i + 1, S =>
    match b[i]? with
    | none => TSet.insert 0 (TSet.empty : ν)
    | some bi =>
      let V : κ := TSet.union (TSet.union S bi.auditQCVotes)
        (if i + 1 ≤ idx then TSet.insert r (TSet.empty : κ) else (TSet.empty : κ))
      if TSet.isSubset allR V then bi.auditQC
      else unanimityAux allR b idx r i V

/-- `HighestUnanimity(b, idx, r) == UnanimityScan(b, idx, r)[Len(b)][{}]`. -/
def highestUnanimity {τ ρ κ ν : Type} [TSet ρ κ] [TSet Nat ν]
    (allR : κ) (b : List (Batch τ κ ν)) (idx : Nat) (r : ρ) : ν :=
  unanimityAux allR b idx r b.length (TSet.empty : κ)

/-- `\E q \in {q \in SUBSET R : Cardinality(q) >= k} : \A n \in q : m[n] >= i`. -/
def quorumOK {ρ κ : Type} [TSet ρ κ] (allR : κ) (k : Nat) (m : ρ → Nat) (i : Nat) : Bool :=
  (TSet.subsets allR).any (fun q =>
    decide (TSet.count q ≥ k) && (TSet.toList q).all (fun n => decide (m n ≥ i)))

/-- `RMaxQuorum[i]` of `QuorumScan`, for `default <= i` (the function's domain
`default..Len(b)`). The `i + 1 ≤ dflt` branch is reached only at
`i + 1 = default`, where it is `RMaxQuorum[default] = default`. Outside the
domain (`Len(b) < default`) the value is unspecified upstream; the one caller
that can be there, `ReceiveVote`, picks an arbitrary value instead. -/
def maxQuorumScan (ok : Nat → Bool) (dflt : Nat) : Nat → Nat
  | 0 => dflt
  | i + 1 =>
    if i + 1 ≤ dflt then dflt
    else if ok (i + 1) then i + 1 else maxQuorumScan ok dflt i

/-- `WellFormedBranch(b)`, with `b0` standing for `b[0].view`. `b[q]` with
`q = 0` is outside `DOMAIN b` (unspecified upstream); `q > Len(b)` never
reaches the `match`, since `q < i` is conjoined. Actions pass an arbitrary
`some v`; the property passes `none`, which reads the test as false. -/
def wellFormedBranchAt {τ κ ν : Type} [TSet Nat ν] (b0 : Option Nat)
    (b : List (Batch τ κ ν)) : Bool :=
  (List.range b.length).all fun i0 =>
    match b[i0]? with
    | none => true
    | some bi =>
      let i := i0 + 1
      (i0 == 0 || (match b[i0 - 1]? with
                   | some bp => decide (bp.bview ≤ bi.bview)
                   | none => true)) &&
      (TSet.toList bi.auditQC).all (fun q =>
        decide (q < i) &&
        (match at1 b q with
         | some bq => decide (bq.bview = bi.bview)
         | none => decide (b0 = some bi.bview)) &&
        (List.range i0).all (fun j0 =>
          match b[j0]? with
          | some bj => (TSet.toList bj.auditQC).all (fun qj => decide (qj < q))
          | none => true)) &&
      (TSet.toList bi.commitQC).all (fun q =>
        decide (q < i) &&
        (List.range i0).all (fun j0 =>
          match b[j0]? with
          | some bj => (TSet.toList bj.commitQC).all (fun qj => decide (qj < q))
          | none => true))

/-- `WellFormedBranch(b)` as the property reads it (`b[0].view = b[i].view`
false). -/
def wellFormedBranch {τ κ ν : Type} [TSet Nat ν] (b : List (Batch τ κ ν)) : Bool :=
  wellFormedBranchAt none b

/-- `Last(b).view`; `none` for the empty sequence (unspecified upstream). -/
def lastView {τ κ ν : Type} (b : List (Batch τ κ ν)) : Option Nat :=
  b.getLast?.map (·.bview)

/-- `HighestQCView(b)` where `b[HighestAuditQC(b)]` is inside `DOMAIN b`; the
`-1` for an index past `Len(b)` is never read, since `BecomeLeader` (the only
caller) picks an arbitrary value there. -/
def highestQCView {τ κ ν : Type} [TSet Nat ν] (b : List (Batch τ κ ν)) : Int :=
  let idx := highestAuditQC b
  if idx = 0 then -1 else
    match at1 b idx with
    | some x => (x.bview : Int)
    | none => -1

/-- `BranchChoiceRule(b, bs)`, with `bs` given as a list of its members and
`hqv` standing for `HighestQCView`. -/
def branchChoiceRule {τ ρ κ ν : Type} [DecidableEq τ] [TSet ρ κ] [TSet Nat ν]
    (hqv : List (Batch τ κ ν) → Int)
    (b : List (Batch τ κ ν)) (bs : List (List (Batch τ κ ν))) : Bool :=
  bs.all (fun b2 => b2.isEmpty) ||
  (!b.isEmpty &&
   bs.all (fun b2 =>
     !(!branchEq b b2 && !b2.isEmpty) ||
     (let v1 := hqv b
      let v2 := hqv b2
      decide (v1 > v2) ||
      (decide (v1 = v2) &&
       (decide ((lastView b).getD 0 > (lastView b2).getD 0) ||
        (decide ((lastView b).getD 0 = (lastView b2).getD 0) &&
         decide (b.length ≥ b2.length)))))))

/-- `IsPrefixWithoutEmpty(p, b)`. -/
def isPrefixWithoutEmpty {τ ρ κ ν : Type} [DecidableEq τ] [TSet ρ κ] [TSet Nat ν]
    (p b : List (Batch τ κ ν)) : Bool :=
  decide (p.length ≤ b.length) &&
  (p.zip b).all (fun x => batchEq x.1 x.2 || x.1.tx.isEmpty)

/-- `IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(s,1,Len(s)) = SubSeq(t,1,Len(s))`. -/
def isPrefixB {τ ρ κ ν : Type} [DecidableEq τ] [TSet ρ κ] [TSet Nat ν]
    (s t : List (Batch τ κ ν)) : Bool :=
  decide (s.length ≤ t.length) && branchEq s (t.take s.length)

/-! ### Constants -/

immutable individual allR : replicaSet
immutable individual brSet : replicaSet
immutable individual uFaults : Nat
immutable individual fSafe : Nat
immutable individual maxByzActions : Nat
immutable individual txOne : txn
immutable function replicaSeq : Nat → replica

/-! ### Variables -/

function network : replica → replica → List (Msg txn replicaSet qcSet)
function view : replica → Nat
function branch : replica → List (Batch txn replicaSet qcSet)
relation leader : replica → Bool
function prepareQC : replica → replica → Nat
function commitIndex : replica → Nat
function auditIndex : replica → Nat
individual byzActions : Nat
relation viewStable : replica → Bool

#gen_state

-- `TSet` lawfulness. The class axiomatises `count` only on `empty`/`insert`/
-- `remove` and says nothing about the members of a `filter` result, so these
-- are stated here. Every concrete Veil instance (`ExtTreeSet`, `OrdList`,
-- `OrdArray`) satisfies them. With `toList_contains_iff`, `count s` is the
-- number of members of `s`, i.e. `Cardinality`, for every set value.
assumption [rSet_count_lawful] ∀ s : replicaSet, rSet.count s = (rSet.toList s).eraseDups.length
assumption [rSet_filter_lawful] ∀ (s : replicaSet) (p : replica → Bool) (r : replica),
  rSet.contains r (rSet.filter s p) = (rSet.contains r s && p r)
-- Only `isEmpty` reads `qSet`'s `count`; this makes `isEmpty` mean "no members".
assumption [qSet_count_lawful] ∀ s : qcSet, qSet.count s = (qSet.toList s).eraseDups.length

-- `R` is the whole sort; `N == Cardinality(R)` is `rSet.count allR`, which
-- `rSet_count_lawful` makes the number of replicas.
assumption [all_replicas_total] ∀ r, rSet.contains r allR
-- `u \in Nat /\ u < Cardinality(R)`
assumption [u_lt_n] uFaults < rSet.count allR
-- `BR \subseteq R /\ Cardinality(BR) <= fsafe` (the subset part is the sort).
-- By `rSet_count_lawful` this bounds the number of members of `brSet`.
assumption [br_card] rSet.count brSet ≤ fSafe
-- `Cardinality(R) >= 2*u + fsafe + 1`
assumption [n_bound] rSet.count allR ≥ 2 * uFaults + fSafe + 1
-- `ReplicaSeq == CHOOSE s \in [1..N -> R] : Range(s) = R` (0-based here)
assumption [replica_seq_onto]
  ∀ r, ∃ i, i < rSet.count allR ∧ replicaSeq i = r

-- `CR == IF byzActions = 0 THEN R ELSE HR`
ghost relation inCR (r : replica) :=
  byzActions = 0 ∨ ¬ rSet.contains r brSet

after_init {
  view R := 0
  network R S := []
  branch R := []
  -- `leader \in {f \in [R -> BOOLEAN] : Cardinality({r \in R : f[r]}) = 1}`
  let ld : replica :| True
  leader R := decide (R = ld)
  prepareQC R S := 0
  commitIndex R := 0
  auditIndex R := 0
  byzActions := 0
  viewStable R := decide (R = ld)
}

/-! ### Honest actions -/

action ReceiveEntries (r : replica) (p : replica) {
  require network r p ≠ []
  let hd := (network r p).head!
  require hd.mtype = .AppendEntries
  require view r = hd.mview
  -- `Last(<<>>)` is `<<>>[0]`, unspecified upstream: `lv` is then arbitrary.
  let lv : Nat :| hd.mbranch ≠ [] → lastView hd.mbranch = some lv
  require lv = view r
  require branchEq (branch r) hd.mbranch.dropLast
  -- `b[0].view` in `WellFormedBranch(b)` is unspecified upstream: arbitrary.
  let v0 : Nat :| True
  require wellFormedBranchAt (some v0) hd.mbranch
  let nb := hd.mbranch
  let vr := view r
  branch r := nb
  network r p := (network r p).tail
  network p r := network p r ++ [{ mtype := .Vote, mview := vr, mbranch := nb }]
  commitIndex r := Nat.max (commitIndex r) (highestCommitQC nb)
  auditIndex r := (auditIndex r :: highestQCOverQC nb ::
    TSet.toList (highestUnanimity allR nb 0 r)).foldl Nat.max 0
}

action ReceiveNewView (r : replica) (p : replica) {
  require network r p ≠ []
  let hd := (network r p).head!
  require hd.mtype = .NewView
  require p = replicaSeq (hd.mview % rSet.count allR)
  require view r ≤ hd.mview
  -- `b[0].view` in `WellFormedBranch(b)` is unspecified upstream: arbitrary.
  let v0 : Nat :| True
  require wellFormedBranchAt (some v0) hd.mbranch
  let nb := hd.mbranch
  let oldView := view r
  view r := hd.mview
  leader r := false
  viewStable r := false
  prepareQC r S := 0
  branch r := nb
  network r p := (network r p).tail
  -- the vote carries `view[r]`, i.e. the pre-state view
  network p r := network p r ++ [{ mtype := .Vote, mview := oldView, mbranch := nb }]
  commitIndex r := Nat.min (commitIndex r) nb.length
}

action ReceiveVote (p : replica) (r : replica) {
  require leader p
  require network p r ≠ []
  let hd := (network p r).head!
  require hd.mtype = .Vote
  require view p = hd.mview
  let oldStable := viewStable p
  prepareQC p r := if prepareQC p r ≤ hd.mbranch.length
                   then hd.mbranch.length else prepareQC p r
  network p r := (network p r).tail
  -- `CheckViewStability(p)`, over the updated `prepareQC'[p]`
  let n := rSet.count allR
  let firstInView := selectFirstIdx (fun x => decide (x.bview = view p)) (branch p)
  let stableNow := oldStable ||
    quorumOK allR (n - uFaults) (fun q => prepareQC p q) firstInView
  viewStable p := stableNow
  let bp := branch p
  -- `MaxQuorum(CQ, branch[p], prepareQC'[p], commitIndex[p])` is
  -- `RMaxQuorum[Len(b)]` with domain `commitIndex[p]..Len(b)`: unspecified
  -- upstream when `commitIndex[p] > Len(b)`, so an arbitrary `ci` then.
  let ci : Nat :| commitIndex p ≤ bp.length →
    ci = maxQuorumScan (quorumOK allR (n - (n - 1) / 2) (fun q => prepareQC p q))
           (commitIndex p) bp.length
  if stableNow then
    commitIndex p := ci
    let aIdx := highestAuditQC (bp.take
      (maxQuorumScan (quorumOK allR (n - uFaults) (fun q => prepareQC p q)) 0 bp.length))
    let fast := highestUnanimity allR bp (prepareQC p r) r
    auditIndex p := (auditIndex p :: aIdx :: TSet.toList fast).foldl Nat.max 0
}

action SendEntries (p : replica) (t : txn) {
  require leader p
  require viewStable p
  let bp := branch p
  prepareQC p p := bp.length + 1
  -- `MaxAuditQC(branch[p], prepareQC'[p])`
  let idx := maxQuorumScan
    (quorumOK allR (rSet.count allR - uFaults) (fun q => prepareQC p q)) 0 bp.length
  let qcN : qcSet := if idx > highestAuditQC bp
    then TSet.insert idx (TSet.empty : qcSet) else (TSet.empty : qcSet)
  let qcV : replicaSet := if idx > highestAuditQC bp
    then rSet.filter allR (fun x => decide (prepareQC p x ≥ idx))
    else (TSet.empty : replicaSet)
  -- `MaxCommitQC(branch[p], p)`
  let cqc : qcSet := if commitIndex p > highestCommitQC bp
    then TSet.insert (commitIndex p) (TSet.empty : qcSet) else (TSet.empty : qcSet)
  let nb := bp ++ [{ bview := view p, tx := [t], commitQC := cqc,
                     auditQC := qcN, auditQCVotes := qcV }]
  branch p := nb
  network R S := if S ≠ p ∨ R = p then network R S
    else network R S ++ [{ mtype := .AppendEntries, mview := view p, mbranch := nb }]
}

action Timeout (r : replica) {
  let nv := view r + 1
  let ld := replicaSeq (nv % rSet.count allR)
  let br := branch r
  view r := nv
  network ld r := network ld r ++ [{ mtype := .ViewChange, mview := nv, mbranch := br }]
  leader r := false
  viewStable r := false
  prepareQC r S := 0
}

-- `\E q \in AQ : ... /\ \E b1 \in {Head(network[r][n]).branch : n \in q} : ...`;
-- `b1` is picked through a witness `n1 \in q` with that head branch.
action BecomeLeader (r : replica) {
  require r = replicaSeq (view r % rSet.count allR)
  -- `HighestQCView(b)` reads `b[HighestAuditQC(b)].view`, outside `DOMAIN b`
  -- (unspecified upstream) when `HighestAuditQC(b) > Len(b)`: an arbitrary
  -- value per branch then.
  let hqv : (List (Batch txn replicaSet qcSet) → Int) :|
    ∀ b, highestAuditQC b ≤ b.length → hqv b = highestQCView b
  require ∃ (q : replicaSet) (n1 : replica),
    rSet.count q ≥ rSet.count allR - uFaults ∧
    (∀ n, rSet.contains n q →
      network r n ≠ [] ∧ (network r n).head!.mtype = .ViewChange ∧
      view r = (network r n).head!.mview) ∧
    rSet.contains n1 q ∧
    branchChoiceRule hqv (network r n1).head!.mbranch
      ((rSet.toList q).map (fun n => (network r n).head!.mbranch))
  let q :| ∃ n1 : replica,
    rSet.count q ≥ rSet.count allR - uFaults ∧
    (∀ n, rSet.contains n q →
      network r n ≠ [] ∧ (network r n).head!.mtype = .ViewChange ∧
      view r = (network r n).head!.mview) ∧
    rSet.contains n1 q ∧
    branchChoiceRule hqv (network r n1).head!.mbranch
      ((rSet.toList q).map (fun n => (network r n).head!.mbranch))
  let n1 :| rSet.contains n1 q ∧
    branchChoiceRule hqv (network r n1).head!.mbranch
      ((rSet.toList q).map (fun n => (network r n).head!.mbranch))
  let nb := (network r n1).head!.mbranch ++
    [{ bview := view r, tx := [], commitQC := (TSet.empty : qcSet),
       auditQC := (TSet.empty : qcSet), auditQCVotes := (TSet.empty : replicaSet) }]
  branch r := nb
  prepareQC r r := nb.length
  network R1 R2 := if R1 = r ∧ rSet.contains R2 q then (network R1 R2).tail
    else if R1 ≠ r ∧ R2 = r
      then network R1 R2 ++ [{ mtype := .NewView, mview := view r, mbranch := nb }]
      else network R1 R2
  leader r := true
  commitIndex r := Nat.max (Nat.min (commitIndex r) nb.length) (highestCommitQC nb)
}

action DiscardMessages (s : replica) (r : replica) {
  network r s := (network r s).filter (fun m =>
    !(decide (m.mview < view r) ||
      (decide (m.mview = view r) && decide (m.mtype = .ViewChange) && leader r)))
}

/-! ### Byzantine actions -/

action ByzOmitEntries (r : replica) (p : replica) {
  require rSet.contains r brSet
  require byzActions < maxByzActions
  require network r p ≠ []
  let hd := (network r p).head!
  require hd.mtype = .AppendEntries
  require view r = hd.mview
  require branchEq (branch r) hd.mbranch.dropLast
  let vr := view r
  byzActions := byzActions + 1
  network r p := (network r p).tail
  network p r := network p r ++ [{ mtype := .Vote, mview := vr, mbranch := hd.mbranch }]
}

-- `ModifyAppendEntries(m)`: last batch's `tx` replaced by `<<1>>`.
action ByzLeaderEquivocate (p : replica) (r : replica) {
  require rSet.contains p brSet
  require byzActions < maxByzActions
  require network r p ≠ []
  let hd := (network r p).head!
  require hd.mtype = .AppendEntries
  require hd.mbranch ≠ []
  let lb := hd.mbranch.getLast!
  let m2 : Msg txn replicaSet qcSet :=
    { mtype := .AppendEntries, mview := hd.mview,
      mbranch := hd.mbranch.dropLast ++ [{ lb with tx := [txOne] }] }
  byzActions := byzActions + 1
  network r p := m2 :: (network r p).tail
}

/-! ### Targets of `PirateShipProof.tla` -/

-- `TypeOK`, restricted to the conjuncts the sorts do not enforce: every batch
-- in every branch and every message has `auditQCVotes \in AQ \cup {{}}`, and
-- branch batches satisfy `auditQC = {} <=> auditQCVotes = {}`.
safety [TypeOK]
  (∀ r (bt : Batch txn replicaSet qcSet), bt ∈ branch r →
      (rSet.isEmpty bt.auditQCVotes ∨
       rSet.count bt.auditQCVotes ≥ rSet.count allR - uFaults) ∧
      (qSet.isEmpty bt.auditQC ↔ rSet.isEmpty bt.auditQCVotes)) ∧
  (∀ r s (m : Msg txn replicaSet qcSet) (bt : Batch txn replicaSet qcSet),
      m ∈ network r s → bt ∈ m.mbranch →
      (rSet.isEmpty bt.auditQCVotes ∨
       rSet.count bt.auditQCVotes ≥ rSet.count allR - uFaults))

safety [IndexBoundsInv]
  ∀ r, inCR r → commitIndex r ≤ (branch r).length ∧ auditIndex r ≤ commitIndex r

-- `Committed(r) == SubSeq(branch[r], 1, commitIndex[r])`
safety [BranchInv]
  byzActions = 0 →
    ∀ i j,
      isPrefixWithoutEmpty ((branch i).take (commitIndex i)) ((branch j).take (commitIndex j)) ∨
      isPrefixWithoutEmpty ((branch j).take (commitIndex j)) ((branch i).take (commitIndex i))

-- `Audited(r) == SubSeq(branch[r], 1, auditIndex[r])`
safety [AuditBranchInv]
  ∀ i j, inCR i → inCR j →
    isPrefixB ((branch i).take (auditIndex i)) ((branch j).take (auditIndex j)) ∨
    isPrefixB ((branch j).take (auditIndex j)) ((branch i).take (auditIndex i))

-- `v \in 0..Max(Range(view))` is `\E r' : v <= view[r']` (R finite, nonempty).
safety [OneLeaderPerViewInv]
  ∀ (v : Nat) r, (∃ r', v ≤ view r') → inCR r →
    (view r = v ∧ leader r) → ∀ s, s ≠ r → view s = v → ¬ leader s

safety [WellFormedBranchInv]
  ∀ r, inCR r → wellFormedBranch (branch r)

safety [ViewMonotonicInv]
  ∀ r (i : Nat) (a b : Batch txn replicaSet qcSet),
    (branch r)[i]? = some a → (branch r)[i + 1]? = some b → b.bview ≥ a.bview

safety [ViewStabilizationInv]
  (∀ r (a : Batch txn replicaSet qcSet), a ∈ branch r → a.tx = [] → a.bview ≠ 0) ∧
  (∀ r (i : Nat) (a b : Batch txn replicaSet qcSet),
    (branch r)[i]? = some a → (branch r)[i + 1]? = some b →
    b.bview > a.bview → b.tx = [])

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PirateShipConcrete
