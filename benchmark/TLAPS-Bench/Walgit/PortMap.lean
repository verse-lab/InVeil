/-! The port's vocabulary on this counterpart's states (α). The port's sorts
are the counterpart's abbreviations (`replica` and `value` are `Fin 2`, `valueSet`
is `Bool × Bool`, sequences are lists, `segmentSet` an ordered set of
`SegmentRef`, `entryMap` and `checkpointMap` ordered maps), and
`manifestReading` is the structure `ManifestReading`. The theory symbols the counterpart defines under the
port's names and types are passed through at the end. -/

set_option autoImplicit false

-- The port's sorts that the counterpart keeps as abbreviations of the same name.
abbrev port_replica := replica
abbrev port_value := value
abbrev port_burnedSeq := burnedSeq
abbrev port_segmentSet := segmentSet
abbrev port_entryMap := entryMap
abbrev port_checkpointMap := checkpointMap
abbrev port_valueSet := valueSet
abbrev port_pendingSeq := pendingSeq

instance : TLA.FinMap Int value entryMap where
  empty := entriesEmpty
  has i m := m.contains i
  lookup m i := m[i]?.getD dVal
  put m i v := m.insert i v
  erase m i := m.erase i

instance : TLA.TSeq value pendingSeq := { TLA.listSeq with nth := pendingAt }

instance : TLA.FinSet SegmentRef segmentSet := TLA.FinSet.ofLawfulTSet

instance : TLA.FinSet value valueSet where
  mem v s := valuesHas s v
  empty := (false, false)
  insert v s := if v = 0 then (true, s.2) else (s.1, true)
  remove v s := if v = 0 then (false, s.2) else (s.1, false)
  inter s t := (s.1 && t.1, s.2 && t.2)
  union s t := (s.1 || t.1, s.2 || t.2)
  diff s t := (s.1 && !t.1, s.2 && !t.2)
  card s := (if s.1 then 1 else 0) + (if s.2 then 1 else 0)

-- `manifestReading`: the counterpart's manifest reading record.
abbrev port_manifestReading := ManifestReading

-- `segDef`: the counterpart keeps the defined segment ids as an ordered set
-- over all of `Int`, so no window applies.
def port_segDef (segDef : OrdList Int) : Int → Bool :=
  fun i => TSet.contains i segDef

-- Segment ids are `Int`s: quantifiers over the defined ids are decided over
-- the set.
instance (segDef : OrdList Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ x, port_segDef segDef x = true ∧ P x) :=
  decidable_of_iff (∃ x ∈ TSet.toList segDef, P x) (by simp [port_segDef, TSet.toList_contains_iff])
instance (segDef : OrdList Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ x, port_segDef segDef x = true → P x) :=
  decidable_of_iff (∀ x ∈ TSet.toList segDef, P x) (by simp [port_segDef, TSet.toList_contains_iff])

-- `segmentEntries`: a segment's entries; an id without a row reads
-- `entriesEmpty`, the port's initial value and the value it writes back when
-- it deletes a segment (where the counterpart erases the row).
def port_segmentEntries (segmentEntries : segmentEntryMap) : Int → entryMap :=
  fun i => segmentEntries[i]?.getD entriesEmpty

-- `segAk`: a segment's attempt key; an id without a row reads `dIx`, as
-- initially and after a deletion in the port.
def port_segAk (segAk : segmentKeyMap) : Int → Int :=
  fun i => segmentKeyAt segAk i

-- `numReplicas`, `replicaIdx`, `numValues`, `valueIdx`: the instance's sizes
-- and index bijections.
def port_numReplicas : Int := 2
def port_replicaIdx : replica → Int := fun r => (r.val : Int)
def port_numValues : Int := 2
def port_valueIdx : value → Int := fun v => (v.val : Int)

-- `caseNoArm`: the CASE's unspecified no-arm value, which this instance fixes
-- to `false` (`CheckSlot` drops the disjunct).
def port_caseNoArm : Bool := false

-- `noneAfterPublish`, `noneAfterCheckpoint` and the `manifest*` readers: the
-- manifest reading record and its fields.
def port_noneAfterPublish : Int → segmentSet → Int → port_manifestReading := noneAfterPublish
def port_noneAfterCheckpoint : segmentSet → Bool → Int → Int → Int → Int → port_manifestReading :=
  noneAfterCheckpoint
def port_manifestHead : port_manifestReading → Int := ManifestReading.head
def port_manifestRefs : port_manifestReading → segmentSet := ManifestReading.refs
def port_manifestCheckpointNone : port_manifestReading → Bool := ManifestReading.cpNone
def port_manifestCheckpointId : port_manifestReading → Int := ManifestReading.cpId
def port_manifestCheckpointKey : port_manifestReading → Int := ManifestReading.cpKey
def port_manifestCheckpointSeq : port_manifestReading → Int := ManifestReading.cpSeq
def port_manifestVersion : port_manifestReading → Int := ManifestReading.version

-- `emptySegmentRef`: what `segmentChoice` returns on an empty set.
def port_emptySegmentRef : SegmentRef := ⟨0, 0, 0⟩

-- Theory symbols the counterpart provides as definitions of the same name
-- and type (not as theory symbols), passed through.
def port_isValue : port_value → Bool := isValue
def port_dIx : Int := dIx
def port_dVal : port_value := dVal
def port_burnedEmpty : port_burnedSeq := burnedEmpty
def port_burnedLen : port_burnedSeq → Int := burnedLen
def port_burnedId : port_burnedSeq → Int → Int := burnedId
def port_burnedKey : port_burnedSeq → Int → Int := burnedKey
def port_burnedAppend : port_burnedSeq → Int → Int → port_burnedSeq := burnedAppend
def port_burnedTail : port_burnedSeq → port_burnedSeq := burnedTail
def port_nmHead : Int := nmHead
def port_noneSegmentRefs : port_segmentSet := noneSegmentRefs
def port_nmCpNone : Bool := nmCpNone
def port_nmCpIdSeq : Int := nmCpIdSeq
def port_nmCpIdAk : Int := nmCpIdAk
def port_nmCpSeq : Int := nmCpSeq
def port_nmVersion : Int := nmVersion
def port_ncIdSeq : Int := ncIdSeq
def port_ncIdAk : Int := ncIdAk
def port_ncSeq : Int := ncSeq
def port_nonePending : port_pendingSeq := nonePending
def port_nonePendingAt : Int → port_value := nonePendingAt
def port_noneEntries : port_entryMap := noneEntries
def port_emptyChooseInt : Int := emptyChooseInt
def port_refsAfter : port_segmentSet → Int → port_segmentSet := refsAfter
def port_earliestRefs : port_segmentSet → Int → port_segmentSet := earliestRefs
def port_segmentChoice : port_segmentSet → SegmentRef := segmentChoice
def port_checkpointsEmpty : port_checkpointMap := checkpointsEmpty
def port_checkpointHas : port_checkpointMap → Int → Int → Bool := checkpointHas
def port_checkpointSeq : port_checkpointMap → Int → Int → Int := checkpointSeq
def port_checkpointAt : port_checkpointMap → Int → Int → port_entryMap := checkpointAt
def port_checkpointPut : port_checkpointMap → Int → Int → Int → port_entryMap → port_checkpointMap := checkpointPut
def port_checkpointOutside : port_checkpointMap → Int → Int → port_entryMap := checkpointOutside
def port_npsId : Int := npsId
def port_npsFirst : Int := npsFirst
def port_npsLast : Int := npsLast
def port_nonePendingEntries : port_entryMap := nonePendingEntries
def port_npsAk : Int := npsAk
def port_setSeq : port_valueSet → port_pendingSeq := setSeq
def port_entriesTake : port_entryMap → Int → port_entryMap := entriesTake
def port_entriesConcat : port_entryMap → port_entryMap → port_entryMap := entriesConcat
def port_entriesFromSeq : port_pendingSeq → Int → Int → port_entryMap := entriesFromSeq
def port_entriesFromNone : Int → Int → port_entryMap := entriesFromNone
