/- Executable interpretations of the CCF protocol's abstract sorts and operations. -/

@[veil_decl] structure ExecutableEntry (serverSet : Type) where
  term : Int
  kind : ContentType
  config : serverSet
  retired : serverSet

@[veil_decl] structure ExecutableMessage (server serverSet : Type) where
  kind : MsgKind
  term : Int
  lastCommittableTerm : Int
  lastCommittableIndex : Int
  isPreVote : Bool
  voteGranted : Bool
  prevLogIndex : Int
  prevLogTerm : Int
  entries : List (ExecutableEntry serverSet)
  commitIndex : Int
  success : Bool
  lastLogIndex : Int
  source : server
  dest : server

/-- Recover the length of an acknowledgement row from the configured server sort. -/
class ServerCount (servers : Type) where
  count : Nat

instance (n : Nat) : ServerCount (Fin n) := ⟨n⟩

abbrev configuredSorts (servers : Type) [Ord servers] [Std.TransOrd servers]
    [Std.LawfulEqOrd servers] [ServerCount servers] : Instantiation :=
  { server := servers
    serverSet := OrdList servers
    entry := ExecutableEntry (OrdList servers)
    entrySeq := List (ExecutableEntry (OrdList servers))
    message := ExecutableMessage servers (OrdList servers)
    messageSeq := List (ExecutableMessage servers (OrdList servers))
    configurationMap := Std.ExtTreeMap Int (OrdList servers) compare
    acknowledgements := Vector Int (ServerCount.count servers) }

namespace Executable

abbrev ServerSet (n : Nat) := OrdList (Fin n)
abbrev Acknowledgements (n : Nat) := Vector Int n
abbrev ConfigurationMap (n : Nat) := Std.ExtTreeMap Int (ServerSet n) compare
abbrev Entry (n : Nat) := ExecutableEntry (ServerSet n)
abbrev EntrySeq (n : Nat) := List (Entry n)
abbrev Message (n : Nat) := ExecutableMessage (Fin n) (ServerSet n)
abbrev MessageSeq (n : Nat) := List (Message n)

end Executable

open Executable

instance (n : Nat) : Hashable (Acknowledgements n) where
  hash row := hash row.toArray

instance concreteServers (n : Nat) : TLA.FinSet (Fin n) (ServerSet n) := TLA.FinSet.ofLawfulTSet
instance concreteConfigs (n : Nat) : TLA.FinMap Int (ServerSet n) (ConfigurationMap n) where
  empty := {}
  has := fun k c => c.contains k
  lookup := fun c k => c.getD k TSet.empty
  put := fun c k v => c.insert k v
  erase := fun c k => c.erase k

namespace Executable

variable {n : Nat} [NeZero n]

/-- Integer interval `lo < i ∧ i ≤ hi`, in increasing order. -/
def range (lo hi : Int) : List Int :=
  (List.range (hi - lo).toNat).map fun (k : Nat) => lo + 1 + (k : Int)

theorem mem_range (lo hi i : Int) : i ∈ range lo hi ↔ lo < i ∧ i ≤ hi := by
  simp only [range, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨(i - lo - 1).toNat, by omega, by omega⟩

def each (lo hi : Int) (p : Int → Bool) : Bool := (range lo hi).all p

theorem each_iff (lo hi : Int) (p : Int → Bool) :
    each lo hi p ↔ ∀ i, lo < i → i ≤ hi → p i := by
  simp only [each, List.all_eq_true, mem_range]
  exact ⟨fun h i hlo hhi => h i ⟨hlo, hhi⟩, fun h i hi' => h i hi'.1 hi'.2⟩

def someWhere (lo hi : Int) (p : Int → Bool) : Bool := (range lo hi).any p

theorem someWhere_iff (lo hi : Int) (p : Int → Bool) :
    someWhere lo hi p ↔ ∃ i, lo < i ∧ i ≤ hi ∧ p i := by
  simp only [someWhere, List.any_eq_true, mem_range, and_assoc]

/-- Find the greatest satisfying index in the interval above the fallback. -/
def lastWhere (p : Int → Bool) (lo : Int) : Nat → Int
  | 0 => lo
  | count + 1 =>
    let i := lo + (count : Int) + 1
    if p i then i else lastWhere p lo count

theorem lastWhere_result (p : Int → Bool) (lo : Int) (count : Nat) :
    lastWhere p lo count = lo ∨
      (lo < lastWhere p lo count ∧ lastWhere p lo count ≤ lo + (count : Int) ∧ p (lastWhere p lo count)) := by
  induction count with
  | zero => exact Or.inl rfl
  | succ count ih =>
    rw [lastWhere]
    split
    · exact Or.inr ⟨by omega, by omega, by assumption⟩
    · rcases ih with h | ⟨hlo, hhi, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨hlo, by omega, hp⟩

theorem lastWhere_greatest (p : Int → Bool) (lo : Int) (count : Nat) (i : Int)
    (hlo : lo < i) (hhi : i ≤ lo + (count : Int)) (hp : p i) : i ≤ lastWhere p lo count := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [lastWhere]
    split
    · omega
    · apply ih
      by_contra hn
      have he : i = lo + (count : Int) + 1 := by omega
      exact ‹¬ p (lo + (count : Int) + 1) = true› (he ▸ hp)

def firstWhere (p : Int → Bool) (count : Nat) : Int :=
  let lo := -(count : Int) - 1
  let i := lastWhere (fun k => p (-k)) lo count
  if i = lo then 0 else -i

theorem firstWhere_result (p : Int → Bool) (count : Nat) :
    firstWhere p count = 0 ∨
      (1 ≤ firstWhere p count ∧ firstWhere p count ≤ (count : Int) ∧ p (firstWhere p count)) := by
  dsimp [firstWhere]
  split
  · exact Or.inl rfl
  · rename_i hn
    rcases lastWhere_result (fun i => p (-i)) (-(count : Int) - 1) count with h | ⟨hlo, hhi, hp⟩
    · exact False.elim (hn h)
    · exact Or.inr ⟨by omega, by omega, hp⟩

theorem firstWhere_least (p : Int → Bool) (count : Nat) (i : Int) (hlo : 1 ≤ i)
    (hhi : i ≤ (count : Int)) (hp : p i) : 1 ≤ firstWhere p count ∧ firstWhere p count ≤ i := by
  have hb := lastWhere_greatest (fun k => p (-k))
    (-(count : Int) - 1) count (-i) (by omega) (by omega) (by simpa using hp)
  have hn : firstWhere p count ≠ 0 := by
    dsimp [firstWhere]
    split
    · omega
    · rcases lastWhere_result (fun k => p (-k)) (-(count : Int) - 1) count with h | ⟨_, hhi, _⟩ <;> omega
  rcases firstWhere_result p count with h | ⟨h0, _, _⟩
  · exact False.elim (hn h)
  · refine ⟨h0, ?_⟩
    dsimp [firstWhere]
    split <;> omega

def ack (m : Acknowledgements n) (r : Fin n) : Int := m[r.val]
def putAck (m : Acknowledgements n) (r : Fin n) (i : Int) : Acknowledgements n := m.set r.val i

def allServers : ServerSet n := OrdList.ofList (List.finRange n)
def matching (m : Acknowledgements n) (i : Int) : ServerSet n :=
  TSet.filter allServers fun r => decide (i ≤ ack m r)

def setIndex (s : ServerSet n) (node : Fin n) : Int := (TSet.toList s).idxOf node
def setAt (s : ServerSet n) (k : Int) : Fin n := (TSet.toList s).getD k.toNat 0

def maxCommittableIndex (s : EntrySeq n) : Int :=
  lastWhere (fun i => decide ((TLA.listNth s i).kind = .TypeSignature)) 0 s.length
def lastTermAtMost (s : EntrySeq n) (t : Int) : Int :=
  lastWhere (fun i => decide ((TLA.listNth s i).term ≤ t)) 0 s.length

def maxConfigIndex (c : ConfigurationMap n) : Int := c.keys.max?.getD 0
def multipleConfigs (c : ConfigurationMap n) : Bool := decide (1 < c.size)

def nextConfigIndex (c : ConfigurationMap n) : Int :=
  match c.keys with
  | _ :: k :: _ => k
  | _ => 0

def lastConfigToIndex (c : ConfigurationMap n) (i : Int) : Int :=
  ((c.keys.filter fun k => decide (k ≤ i)).max?).getD 0

def restrictConfigLower (c : ConfigurationMap n) (i : Int) : ConfigurationMap n :=
  c.filter fun k _ => decide (i ≤ k)
def restrictConfigUpper (c : ConfigurationMap n) (i : Int) : ConfigurationMap n :=
  c.filter fun k _ => decide (k ≤ i)

def configUnion (c : ConfigurationMap n) : ServerSet n :=
  TSet.filter allServers fun s => c.toList.any fun (_, v) => FinSet.mem s v

def highestConfigWithNode (c : ConfigurationMap n) (node : Fin n) : Int :=
  let withNode := c.toList.filter fun (item : Int × (ServerSet n)) => FinSet.mem node item.2
  ((0 :: withNode.map Prod.fst).max?).getD 0

def addReconfig (prev : Int) (es : EntrySeq n) (c : ConfigurationMap n) (i : Int) : ConfigurationMap n :=
  let e := TLA.listNth es (i - prev)
  if e.kind = .TypeReconfiguration ∧ ¬ c.contains i then c.insert i e.config else c

def mergeReconfigs (c : ConfigurationMap n) (prev : Int) (es : EntrySeq n) : ConfigurationMap n :=
  (range prev (prev + es.length)).foldl (addReconfig prev es) c

def retirementPosition (l : EntrySeq n) (node : Fin n) (k : Int) : Bool :=
  let ek := TLA.listNth l k
  let isMember (i : Int) :=
    let e := TLA.listNth l i
    decide (e.kind = .TypeReconfiguration ∧ FinSet.mem node e.config)
  decide (ek.kind = .TypeReconfiguration ∧ ¬ FinSet.mem node ek.config) &&
    someWhere 0 l.length isMember &&
    each (k - 1) l.length fun i => !isMember i

def retirementIndexLog (l : EntrySeq n) (node : Fin n) : Int :=
  firstWhere (retirementPosition l node) l.length

def allRetired (l : EntrySeq n) : ServerSet n :=
  TSet.filter allServers fun node => decide (retirementIndexLog l node ≠ 0)

def isRetiredEntry (node : Fin n) (e : Entry n) : Bool :=
  decide (e.kind = .TypeRetired ∧ FinSet.mem node e.retired)

def allRetiredCommittedTxns (l : EntrySeq n) : ServerSet n :=
  TSet.filter allServers fun node => someWhere 0 l.length fun i => isRetiredEntry node (TLA.listNth l i)

def isRetiredCommittedLog (l : EntrySeq n) (ci : Int) (node : Fin n) : Bool :=
  someWhere 0 ci fun i => isRetiredEntry node (TLA.listNth l i)

def calcMembershipState (l : EntrySeq n) (ci : Int) (node : Fin n) : MState :=
  let ri := retirementIndexLog l node
  if ri = 0 then .Active
  else if ri ≤ ci then if isRetiredCommittedLog l ci node then .RetiredCommitted else .RetirementCompleted
  else if ri < maxCommittableIndex l then .RetirementSigned else .RetirementOrdered

def finishRetirements (rc : ServerSet n) (l : EntrySeq n) (ci : Int) : ServerSet n :=
  TSet.filter rc fun node =>
    let r := retirementIndexLog l node
    decide (r ≠ 0 ∧ r ≤ ci) && isRetiredCommittedLog l ci node

def majoritarian (v s : ServerSet n) : Bool := decide (2 * FinSet.card (FinSet.inter v s) > FinSet.card s)

def hasConsensusWatermark (c : ConfigurationMap n) (m : Acknowledgements n) (s : Fin n) (i : Int) : Bool :=
  let votes := FinSet.insert s (matching m i)
  c.toList.all fun (k, v) => decide (i < k) || majoritarian votes v

def highestCommittableIndex (l : EntrySeq n) (ci term : Int) (c : ConfigurationMap n)
    (m : Acknowledgements n) (s : Fin n) : Int :=
  lastWhere (fun i =>
    let e := TLA.listNth l i
    decide (ci < i ∧ e.term = term ∧ e.kind = .TypeSignature) && hasConsensusWatermark c m s i)
    0 l.length

def firstFrom (q : MessageSeq n) (s : Fin n) : Int :=
  firstWhere (fun i => decide ((TLA.listNth q i).source = s)) q.length

def hasMessage (q : MessageSeq n) (m : Message n) : Bool :=
  someWhere 0 q.length fun i => decide (TLA.listNth q i = m)
def eraseFirst (q : MessageSeq n) (m : Message n) : MessageSeq n :=
  let i := firstWhere (fun i => decide (TLA.listNth q i = m)) q.length
  if i = 0 then q else TSeq.concat (TSeq.subSeq q 1 (i - 1)) (TSeq.subSeq q (i + 1) (TSeq.len q))

def isPrefixSeq (a b : EntrySeq n) : Bool :=
  decide (a.length ≤ b.length) && each 0 a.length fun i => decide (TLA.listNth a i = TLA.listNth b i)

def canBecomeCandidate (c : ConfigurationMap n) (i : Int) (node : Fin n) : Bool :=
  c.toList.any fun (k, v) => decide (k ≤ i ∧ FinSet.mem node v)
def hasVotes (c : ConfigurationMap n) (v : ServerSet n) : Bool :=
  c.toList.all fun (_, s) => majoritarian v s
def termsAgree (l : EntrySeq n) (i : Int) (es : EntrySeq n) : Bool :=
  each 0 es.length fun k => decide ((TLA.listNth l (i + k - 1)).term = (TLA.listNth es k).term)
def hasConflict (l : EntrySeq n) (i : Int) (es : EntrySeq n) : Bool :=
  someWhere 0 es.length fun k =>
    decide (1 ≤ i + k - 1 ∧ i + k - 1 ≤ (l.length : Int) ∧
      (TLA.listNth l (i + k - 1)).term ≠ (TLA.listNth es k).term)
def entriesAgree (l : EntrySeq n) (p : Int) (es : EntrySeq n) : Bool :=
  each 0 ((l.length : Int) - p) fun k => decide (TLA.listNth l (p + k) = TLA.listNth es k)

end Executable

abbrev ConfiguredTheory (n : Nat) :=
  Theory (Fin n) (ServerSet n) (Entry n) (EntrySeq n) (Message n) (MessageSeq n)
    (ConfigurationMap n) (Acknowledgements n) lstateT_IndT prevoteT_IndT rvRespT_IndT
    aeReqT_IndT aeRespT_IndT

def configuredTheory {n : Nat} [NeZero n] : ConfiguredTheory n := {
  makeEntry := ExecutableEntry.mk, entryTerm := ExecutableEntry.term, entryKind := ExecutableEntry.kind,
  entryConfig := ExecutableEntry.config, entryRetired := ExecutableEntry.retired,
  makeMsg := ExecutableMessage.mk, mtype := ExecutableMessage.kind, mterm := ExecutableMessage.term,
  mlastCommittableTerm := ExecutableMessage.lastCommittableTerm, mlastCommittableIndex := ExecutableMessage.lastCommittableIndex,
  misPreVote := ExecutableMessage.isPreVote, mvoteGranted := ExecutableMessage.voteGranted, mprevLogIndex := ExecutableMessage.prevLogIndex,
  mprevLogTerm := ExecutableMessage.prevLogTerm, mentries := ExecutableMessage.entries, mcommitIndex := ExecutableMessage.commitIndex,
  msuccess := ExecutableMessage.success, mlastLogIndex := ExecutableMessage.lastLogIndex, msource := ExecutableMessage.source, mdest := ExecutableMessage.dest,
  allServers := Executable.allServers (n := n), nilServer := 0, setUnion := TSet.union, setDifference := TSet.diff,
  setIndex := Executable.setIndex, setAt := Executable.setAt,
  ack := Executable.ack, putAck := Executable.putAck, zeroAcks := Vector.replicate n 0, matching := Executable.matching,
  maxCommittableIndex := Executable.maxCommittableIndex, lastTermAtMost := Executable.lastTermAtMost,
  maxConfigIndex := Executable.maxConfigIndex, multipleConfigs := Executable.multipleConfigs,
  nextConfigIndex := Executable.nextConfigIndex, lastConfigToIndex := Executable.lastConfigToIndex,
  restrictConfigLower := Executable.restrictConfigLower, restrictConfigUpper := Executable.restrictConfigUpper,
  configUnion := Executable.configUnion, highestConfigWithNode := Executable.highestConfigWithNode,
  mergeReconfigs := Executable.mergeReconfigs, retirementIndexLog := Executable.retirementIndexLog,
  allRetired := Executable.allRetired, allRetiredCommittedTxns := Executable.allRetiredCommittedTxns,
  isRetiredCommittedLog := Executable.isRetiredCommittedLog, calcMembershipState := Executable.calcMembershipState,
  finishRetirements := Executable.finishRetirements,
  hasConsensusWatermark := Executable.hasConsensusWatermark, highestCommittableIndex := Executable.highestCommittableIndex,
  firstFrom := Executable.firstFrom, hasMessage := Executable.hasMessage, eraseFirst := Executable.eraseFirst,
  isPrefixSeq := Executable.isPrefixSeq, canBecomeCandidate := Executable.canBecomeCandidate, hasVotes := Executable.hasVotes,
  termsAgree := Executable.termsAgree, hasConflict := Executable.hasConflict, entriesAgree := Executable.entriesAgree
}

instance concreteServersLawful (n : Nat) : TLA.LawfulFinSet (Fin n) (ServerSet n) := TLA.FinSet.ofLawfulTSet_lawful

namespace Executable

variable {n : Nat} [NeZero n]

omit [NeZero n] in
theorem mem_iff (s : ServerSet n) (x : Fin n) : FinSet.mem x s ↔ x ∈ TSet.toList s :=
  TSet.toList_contains_iff x s

omit [NeZero n] in
theorem card_eq (s : ServerSet n) : FinSet.card s = ((TSet.toList s).length : Int) := by
  change (TSet.count s : Int) = _
  rw [TLA.LawfulTSet.count_eq_length]

theorem allMem (r : Fin n) : FinSet.mem r allServers := by
  rw [mem_iff]
  change r ∈ OrdList.ofList.inner (List.finRange n)
  exact ((OrdList.ofList.inner_spec _).2 r).mpr (List.mem_finRange r)

theorem mem_filter (s : ServerSet n) (node : Fin n) (p : Fin n → Bool) :
    FinSet.mem node (TSet.filter s p) ↔ FinSet.mem node s ∧ p node := by
  rw [mem_iff, mem_iff]
  exact List.mem_filter

theorem matching_members (m : Acknowledgements n) (i : Int) (r : Fin n) :
    FinSet.mem r (matching m i) ↔ i ≤ ack m r := by
  simp [matching, mem_filter, allMem]

theorem set_index_range (s : ServerSet n) (x : Fin n) (h : FinSet.mem x s) :
    0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s := by
  have := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  rw [card_eq]; unfold setIndex; omega

theorem set_index_inverse (s : ServerSet n) (x : Fin n) (h : FinSet.mem x s) :
    setAt s (setIndex s x) = x := by
  have hlt := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  simp only [setAt, setIndex, Int.toNat_natCast, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_idxOf hlt

theorem set_index_onto (s : ServerSet n) (k : Int) (h0 : 0 ≤ k) (hk : k < FinSet.card s) :
    FinSet.mem (setAt s k) s ∧ setIndex s (setAt s k) = k := by
  rw [card_eq] at hk
  have hlt : k.toNat < (TSet.toList s).length := by omega
  have hat : setAt s k = (TSet.toList s)[k.toNat] := by
    simp only [setAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hat, mem_iff]
  refine ⟨List.getElem_mem hlt, ?_⟩
  simp only [setIndex]
  rw [List.Nodup.idxOf_getElem (TLA.LawfulTSet.toList_nodup s)]
  omega

omit [NeZero n] in
theorem configMem (c : ConfigurationMap n) (k : Int) : FinMap.has k c ↔ k ∈ c := Iff.rfl
omit [NeZero n] in
theorem keyMem (c : ConfigurationMap n) (k : Int) : k ∈ c.keys ↔ FinMap.has k c :=
  Std.ExtTreeMap.mem_keys
theorem entryMem (c : ConfigurationMap n) (k : Int) (s : ServerSet n) :
    (k, s) ∈ c.toList ↔ FinMap.has k c ∧ FinMap.lookup c k = s := by
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  cases h : c[k]? with
  | none =>
    have hm : ¬ FinMap.has k c := by
      rw [configMem, Std.ExtTreeMap.mem_iff_isSome_getElem?, h]
      simp
    simp [hm]
  | some v =>
    have hm : FinMap.has k c := by
      rw [configMem, Std.ExtTreeMap.mem_iff_isSome_getElem?, h]
      simp
    change some v = some s ↔ FinMap.has k c ∧ c.getD k TSet.empty = s
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, h]
    simp [hm]

theorem restrict_has (c : ConfigurationMap n) (k : Int) (p : Int → Bool) :
    FinMap.has k (c.filter fun i _ => p i) ↔ FinMap.has k c ∧ p k := by
  rw [configMem, configMem, Std.ExtTreeMap.mem_filter]
  simp [Std.ExtTreeMap.getKey_eq]

theorem restrict_lookup (c : ConfigurationMap n) (k : Int) (p : Int → Bool)
    (h : FinMap.has k (c.filter fun i _ => p i)) :
    FinMap.lookup (c.filter fun i _ => p i) k = FinMap.lookup c k := by
  have hp := ((restrict_has c k p).mp h).2
  change (c.filter fun i _ => p i).getD k TSet.empty = c.getD k TSet.empty
  rw [Std.ExtTreeMap.getD_filter', Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases c[k]? <;> simp [hp, Option.filter_some]

theorem largestConfig_result (c : ConfigurationMap n) (i : Int) (h : FinMap.has i c) :
    FinMap.has (maxConfigIndex c) c ∧ i ≤ maxConfigIndex c := by
  have hm := (keyMem c i).mpr h
  cases he : c.keys.max? with
  | none => simp [List.max?_eq_none_iff.mp he] at hm
  | some k =>
    have hmax := List.max?_eq_some_iff.mp he
    exact ⟨by simpa [maxConfigIndex, he, ← keyMem] using hmax.1,
      by simpa [maxConfigIndex, he] using hmax.2 i hm⟩

theorem lastConfig_result (c : ConfigurationMap n) (i : Int) :
    (lastConfigToIndex c i = 0 ∧ ¬ ∃ j, FinMap.has j c ∧ j ≤ i) ∨
    (FinMap.has (lastConfigToIndex c i) c ∧ lastConfigToIndex c i ≤ i) := by
  cases he : (c.keys.filter fun k => decide (k ≤ i)).max? with
  | none =>
    left
    refine ⟨by simp [lastConfigToIndex, he], ?_⟩
    rintro ⟨j, hj, hji⟩
    have hm : j ∈ c.keys.filter (fun k => decide (k ≤ i)) :=
      List.mem_filter.mpr ⟨(keyMem c j).mpr hj, decide_eq_true hji⟩
    simp [List.max?_eq_none_iff.mp he] at hm
  | some k =>
    right
    have hm := List.mem_filter.mp (List.max?_mem he)
    exact ⟨by simpa [lastConfigToIndex, he] using (keyMem c k).mp hm.1,
      by simpa [lastConfigToIndex, he] using of_decide_eq_true hm.2⟩

theorem lastConfig_greatest (c : ConfigurationMap n) (i j : Int) (hj : FinMap.has j c) (hji : j ≤ i) :
    j ≤ lastConfigToIndex c i := by
  have hm : j ∈ c.keys.filter (fun k => decide (k ≤ i)) :=
    List.mem_filter.mpr ⟨(keyMem c j).mpr hj, decide_eq_true hji⟩
  cases he : (c.keys.filter fun k => decide (k ≤ i)).max? with
  | none => simp [List.max?_eq_none_iff.mp he] at hm
  | some k => simpa [lastConfigToIndex, he] using (List.max?_eq_some_iff.mp he).2 j hm

theorem firstFrom_result (q : MessageSeq n) (s : Fin n) :
    firstFrom q s = 0 ∨
    (1 ≤ firstFrom q s ∧ firstFrom q s ≤ (q.length : Int) ∧ (TLA.listNth q (firstFrom q s)).source = s) := by
  unfold firstFrom
  exact (firstWhere_result _ q.length).imp id (fun ⟨h1,h2,h3⟩ => ⟨h1,h2,of_decide_eq_true h3⟩)

end Executable

namespace Executable

variable {n : Nat} [NeZero n]

theorem configAny (c : ConfigurationMap n) (p : Int → (ServerSet n) → Bool) :
    (c.toList.any fun (k, v) => p k v) ↔ ∃ k, FinMap.has k c ∧ p k (FinMap.lookup c k) := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨k,v⟩, h, hp⟩
    obtain ⟨hk, hv⟩ := (entryMem c k v).mp h
    exact ⟨k, hk, hv ▸ hp⟩
  · rintro ⟨k, hk, hp⟩
    exact ⟨(k, FinMap.lookup c k), (entryMem c _ _).mpr ⟨hk, rfl⟩, hp⟩

theorem configAll (c : ConfigurationMap n) (p : Int → (ServerSet n) → Bool) :
    (c.toList.all fun (k, v) => p k v) ↔ ∀ k, FinMap.has k c → p k (FinMap.lookup c k) := by
  simp only [List.all_eq_true]
  constructor
  · exact fun h k hk => h (k, FinMap.lookup c k) ((entryMem c _ _).mpr ⟨hk, rfl⟩)
  · rintro h ⟨k,v⟩ he
    obtain ⟨hk, rfl⟩ := (entryMem c k v).mp he
    exact h k hk

theorem multiple_spec (c : ConfigurationMap n) :
    multipleConfigs c ↔ ∃ i j, FinMap.has i c ∧ FinMap.has j c ∧ i ≠ j := by
  simp only [multipleConfigs, decide_eq_true_eq]
  rw [← Std.ExtTreeMap.length_keys]
  have nd := c.nodup_keys
  simp only [← keyMem]
  cases h : c.keys with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have hab : a ≠ b := by
        intro he
        obtain ⟨hn, _⟩ := List.nodup_cons.mp (h ▸ nd)
        exact hn (by simp [he])
      exact ⟨fun _ => ⟨a,b,by simp,by simp,hab⟩, fun _ => by simp⟩

theorem next_spec (c : ConfigurationMap n) (h : multipleConfigs c) :
    FinMap.has (nextConfigIndex c) c ∧
    (∃ k, FinMap.has k c ∧ k < nextConfigIndex c) ∧
    ∀ i j : Int, FinMap.has i c → FinMap.has j c → i < j → nextConfigIndex c ≤ j := by
  have hlen : 1 < c.keys.length := by
    have : 1 < c.size := of_decide_eq_true h
    simpa using this
  have hsorted : c.keys.Pairwise (fun a b : Int => a < b) :=
    c.ordered_keys.imp fun h => Int.compare_eq_lt.mp h
  cases he : c.keys with
  | nil => simp [he] at hlen
  | cons a xs =>
    cases xs with
    | nil => simp [he] at hlen
    | cons b xs =>
      have ⟨ha, hbTail⟩ := (List.pairwise_cons.mp (show (a :: b :: xs).Pairwise (fun a b : Int => a < b) from he ▸ hsorted))
      have hb := (List.pairwise_cons.mp hbTail).1
      have hab := ha b (by simp)
      unfold nextConfigIndex
      simp only [he]
      refine ⟨(keyMem c b).mp (by simp [he]), ⟨a, (keyMem c a).mp (by simp [he]), hab⟩, ?_⟩
      intro i j hi hj hij
      have him : i ∈ a :: b :: xs := by simpa [he] using (keyMem c i).mpr hi
      have hjm : j ∈ a :: b :: xs := by simpa [he] using (keyMem c j).mpr hj
      rcases List.mem_cons.mp hjm with rfl | hjm
      · rcases List.mem_cons.mp him with rfl | him
        · omega
        · have := ha i him
          omega
      · rcases List.mem_cons.mp hjm with rfl | hjm
        · exact Int.le_refl _
        · exact Int.le_of_lt (hb j hjm)

theorem configContaining (c : ConfigurationMap n) (node : Fin n) (i : Int) :
    i ∈ ((c.toList.filter fun (item : Int × (ServerSet n)) => FinSet.mem node item.2).map Prod.fst) ↔
    FinMap.has i c ∧ FinSet.mem node (FinMap.lookup c i) := by
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨k,v⟩, ⟨he, hv⟩, rfl⟩
    obtain ⟨hk, rfl⟩ := (entryMem c k v).mp he
    exact ⟨hk, hv⟩
  · rintro ⟨hi, hn⟩
    exact ⟨(i, FinMap.lookup c i), ⟨(entryMem c _ _).mpr ⟨hi,rfl⟩, hn⟩, rfl⟩

theorem highestConfig_spec (c : ConfigurationMap n) (node : Fin n) :
    let k := highestConfigWithNode c node
    (k = 0 ∨ (FinMap.has k c ∧ FinSet.mem node (FinMap.lookup c k))) ∧
      0 ≤ k ∧ ∀ i, FinMap.has i c → FinSet.mem node (FinMap.lookup c i) → i ≤ k := by
  let xs := (c.toList.filter fun (item : Int × (ServerSet n)) => FinSet.mem node item.2).map Prod.fst
  have nonempty : (0 : Int) :: xs ≠ [] := by simp
  let k := (0 :: xs).max nonempty
  have hmax := List.max?_eq_some_max nonempty
  have hres := List.max?_eq_some_iff.mp hmax
  change (((0 :: xs).max?).getD 0 = 0 ∨ _) ∧ 0 ≤ ((0 :: xs).max?).getD 0 ∧
    (∀ i, FinMap.has i c → FinSet.mem node (FinMap.lookup c i) → i ≤ ((0 :: xs).max?).getD 0)
  rw [hmax]
  simp only [Option.getD_some]
  refine ⟨?_, hres.2 0 (by simp), ?_⟩
  · rcases List.mem_cons.mp hres.1 with h0 | hm
    · exact Or.inl h0
    · exact Or.inr ((configContaining c node k).mp hm)
  · intro i hi hn
    exact hres.2 i (List.mem_cons_of_mem 0 ((configContaining c node i).mpr ⟨hi,hn⟩))

theorem addReconfig_domain (prev : Int) (es : EntrySeq n) (c : ConfigurationMap n) (i k : Int) :
    FinMap.has i (addReconfig prev es c k) ↔ FinMap.has i c ∨
      (i = k ∧ (TLA.listNth es (i - prev)).kind = .TypeReconfiguration) := by
  dsimp [addReconfig]
  split
  · rename_i h
    simp only [configMem, Std.ExtTreeMap.mem_insert]
    constructor
    · rintro (he | hm)
      · have hk : k = i := Std.LawfulEqCmp.eq_of_compare he
        subst k
        exact Or.inr ⟨rfl, h.1⟩
      · exact Or.inl hm
    · rintro (hm | ⟨he, _⟩)
      · exact Or.inr hm
      · subst k; exact Or.inl (Std.ReflCmp.compare_self)
  · rename_i hn
    constructor
    · exact Or.inl
    · rintro (hm | ⟨rfl, ht⟩)
      · exact hm
      · by_contra hc
        exact hn ⟨ht, hc⟩

theorem addReconfig_lookup (prev : Int) (es : EntrySeq n) (c : ConfigurationMap n) (i k : Int)
    (h : FinMap.has i (addReconfig prev es c k)) :
    FinMap.lookup (addReconfig prev es c k) i =
      if FinMap.has i c then FinMap.lookup c i else (TLA.listNth es (i - prev)).config := by
  have hm := (addReconfig_domain prev es c i k).mp h
  dsimp [addReconfig] at h ⊢
  split
  · rename_i hguard
    change (c.insert k (TLA.listNth es (k - prev)).config).getD i TSet.empty = _
    by_cases he : i = k
    · subst k
      have hno : ¬ FinMap.has i c := hguard.2
      rw [Std.ExtTreeMap.getD_insert, ite_eq_right hno]
      simp
    · rw [Std.ExtTreeMap.getD_insert]
      have hmem := hm.resolve_right fun h => he h.1
      have hd : compare k i ≠ .eq := fun h => he (Std.LawfulEqCmp.eq_of_compare h).symm
      simp [hd, hmem, FinMap.lookup]
  · rename_i hfalse
    rw [ite_eq_right hfalse] at h
    rw [ite_eq_left h]

theorem foldReconfigs_domain (prev : Int) (es : EntrySeq n) (c : ConfigurationMap n) (ks : List Int) (i : Int) :
    FinMap.has i (ks.foldl (addReconfig prev es) c) ↔ FinMap.has i c ∨
      (i ∈ ks ∧ (TLA.listNth es (i - prev)).kind = .TypeReconfiguration) := by
  induction ks generalizing c with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, addReconfig_domain, List.mem_cons]
    constructor
    · rintro ((hc | ⟨he, ht⟩) | ⟨hk, ht⟩)
      · exact Or.inl hc
      · exact Or.inr ⟨Or.inl he, ht⟩
      · exact Or.inr ⟨Or.inr hk, ht⟩
    · rintro (hc | ⟨he | hk, ht⟩)
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr ⟨he, ht⟩)
      · exact Or.inr ⟨hk, ht⟩

theorem foldReconfigs_lookup (prev : Int) (es : EntrySeq n) (c : ConfigurationMap n) (ks : List Int) (i : Int)
    (h : FinMap.has i (ks.foldl (addReconfig prev es) c)) :
    FinMap.lookup (ks.foldl (addReconfig prev es) c) i =
      if FinMap.has i c then FinMap.lookup c i else (TLA.listNth es (i - prev)).config := by
  induction ks generalizing c with
  | nil =>
    change FinMap.has i c at h
    simp only [List.foldl_nil, ite_eq_left h]
  | cons k ks ih =>
    simp only [List.foldl_cons] at h ⊢
    rw [ih _ h]
    by_cases hk : FinMap.has i (addReconfig prev es c k)
    · rw [ite_eq_left hk, addReconfig_lookup prev es c i k hk]
    · have hc : ¬ FinMap.has i c := fun hm => hk ((addReconfig_domain prev es c i k).mpr (Or.inl hm))
      rw [ite_eq_right hk, ite_eq_right hc]

end Executable

namespace Executable

variable {n : Nat} [NeZero n]

def logConfig (l : EntrySeq n) (i : Int) : Prop :=
  1 ≤ i ∧ i ≤ (l.length : Int) ∧ (TLA.listNth l i).kind = .TypeReconfiguration

omit [NeZero n] in
theorem retirement_position_spec (l : EntrySeq n) (node : Fin n) (k : Int) :
    (1 ≤ k ∧ k ≤ (l.length : Int) ∧ retirementPosition l node k) ↔
    (logConfig l k ∧ ¬ FinSet.mem node (TLA.listNth l k).config ∧
      (∃ i, logConfig l i ∧ FinSet.mem node (TLA.listNth l i).config) ∧
      ∀ i, logConfig l i → FinSet.mem node (TLA.listNth l i).config → i < k) := by
  simp only [retirementPosition, Bool.and_eq_true, decide_eq_true_eq, each_iff, someWhere_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, logConfig]
  constructor
  · rintro ⟨hlo, hhi, ⟨⟨ht, hn⟩, ⟨i, hi, hlen, his, hm⟩⟩, ha⟩
    refine ⟨⟨hlo, hhi, ht⟩, hn, ⟨i, ⟨by omega, hlen, his⟩, hm⟩, ?_⟩
    intro i hi hm
    by_contra h
    exact ha i (by omega) hi.2.1 ⟨hi.2.2, hm⟩
  · rintro ⟨⟨hlo, hhi, ht⟩, hn, ⟨i, ⟨hi, hlen, his⟩, hm⟩, ha⟩
    refine ⟨hlo, hhi, ⟨⟨ht, hn⟩, ⟨i, by omega, hlen, his, hm⟩⟩, ?_⟩
    intro j hj hjlen h
    have := ha j ⟨by omega, hjlen, h.1⟩ h.2
    omega

omit [NeZero n] in
theorem highest_commit_spec (l : EntrySeq n) (ci term : Int) (c : ConfigurationMap n)
    (m : Acknowledgements n) (s : Fin n) :
    let canCommit := fun i => 1 ≤ i ∧ ci < i ∧ i ≤ (l.length : Int) ∧
      (TLA.listNth l i).term = term ∧ (TLA.listNth l i).kind = .TypeSignature ∧ hasConsensusWatermark c m s i
    let k := highestCommittableIndex l ci term c m s
    (k = 0 ∨ canCommit k) ∧ 0 ≤ k ∧ ∀ i, canCommit i → i ≤ k := by
  let p := fun i => decide (ci < i ∧ (TLA.listNth l i).term = term ∧ (TLA.listNth l i).kind = .TypeSignature) &&
    hasConsensusWatermark c m s i
  let canCommit := fun i => 1 ≤ i ∧ ci < i ∧ i ≤ (l.length : Int) ∧
    (TLA.listNth l i).term = term ∧ (TLA.listNth l i).kind = .TypeSignature ∧ hasConsensusWatermark c m s i
  change (lastWhere p 0 l.length = 0 ∨ canCommit (lastWhere p 0 l.length)) ∧
    0 ≤ lastWhere p 0 l.length ∧ ∀ i, canCommit i → i ≤ lastWhere p 0 l.length
  have hres := lastWhere_result p 0 l.length
  refine ⟨?_, ?_, ?_⟩
  · rcases hres with h | ⟨hlo,hhi,hp⟩
    · exact Or.inl h
    · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact Or.inr ⟨by omega, hp.1.1, by simpa only [Int.zero_add] using hhi, hp.1.2.1, hp.1.2.2, hp.2⟩
  · rcases hres with h | ⟨hlo,_,_⟩ <;> omega
  · rintro i ⟨hlo, hci, hhi, ht, hsig, hw⟩
    apply lastWhere_greatest p 0 l.length i (by omega) (by omega)
    simp only [p, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hci, ht, hsig⟩, hw⟩

end Executable

abbrev InstanceAssumptions (n : Nat) [NeZero n] : Prop :=
  Assumptions (ρ := ConfiguredTheory n)
    (Fin n) (ServerSet n) (Entry n) (EntrySeq n) (Message n) (MessageSeq n)
    (ConfigurationMap n) (Acknowledgements n) lstateT_IndT prevoteT_IndT rvRespT_IndT
    aeReqT_IndT aeRespT_IndT (configuredTheory (n := n))

theorem configuredAssumptions (n : Nat) [NeZero n] : InstanceAssumptions n := by
  dsimp only [InstanceAssumptions, Assumptions]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- entry_reads
  · exact fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  -- entry_eta
  · exact fun x => by cases x; rfl
  -- message_reads
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- message_eta
  · exact fun x => by cases x; rfl
  -- entry_seq_length_nonneg
  · exact TLA.LawfulTSeq.len_nonneg
  -- entry_seq_empty_length
  · exact TLA.LawfulTSeq.len_empty
  -- entry_seq_ext
  · exact TLA.LawfulTSeq.ext
  -- entry_seq_append_length
  · exact TLA.LawfulTSeq.len_append
  -- entry_seq_append_before
  · exact TLA.LawfulTSeq.nth_append_lt
  -- entry_seq_append_last
  · exact TLA.LawfulTSeq.nth_append_last
  -- entry_seq_concat_length
  · exact TLA.LawfulTSeq.len_concat
  -- entry_seq_concat_left
  · exact TLA.LawfulTSeq.nth_concat_left
  -- entry_seq_concat_right
  · exact TLA.LawfulTSeq.nth_concat_right
  -- entry_seq_head
  · exact TLA.LawfulTSeq.head_eq
  -- entry_seq_tail_length
  · exact TLA.LawfulTSeq.len_tail
  -- entry_seq_tail_nth
  · exact TLA.LawfulTSeq.nth_tail
  -- entry_seq_subseq_length
  · exact TLA.LawfulTSeq.len_subSeq
  -- entry_seq_subseq_empty
  · exact TLA.LawfulTSeq.len_subSeq_empty
  -- entry_seq_subseq_nth
  · exact TLA.LawfulTSeq.nth_subSeq
  -- message_seq_length_nonneg
  · exact TLA.LawfulTSeq.len_nonneg
  -- message_seq_empty_length
  · exact TLA.LawfulTSeq.len_empty
  -- message_seq_ext
  · exact TLA.LawfulTSeq.ext
  -- message_seq_append_length
  · exact TLA.LawfulTSeq.len_append
  -- message_seq_append_before
  · exact TLA.LawfulTSeq.nth_append_lt
  -- message_seq_append_last
  · exact TLA.LawfulTSeq.nth_append_last
  -- message_seq_concat_length
  · exact TLA.LawfulTSeq.len_concat
  -- message_seq_concat_left
  · exact TLA.LawfulTSeq.nth_concat_left
  -- message_seq_concat_right
  · exact TLA.LawfulTSeq.nth_concat_right
  -- message_seq_head
  · exact TLA.LawfulTSeq.head_eq
  -- message_seq_tail_length
  · exact TLA.LawfulTSeq.len_tail
  -- message_seq_tail_nth
  · exact TLA.LawfulTSeq.nth_tail
  -- message_seq_subseq_length
  · exact TLA.LawfulTSeq.len_subSeq
  -- message_seq_subseq_empty
  · exact TLA.LawfulTSeq.len_subSeq_empty
  -- message_seq_subseq_nth
  · exact TLA.LawfulTSeq.nth_subSeq
  -- all_servers_total
  · exact Executable.allMem
  -- set_ext
  · exact TLA.LawfulFinSet.ext
  -- set_empty
  · exact TLA.LawfulFinSet.mem_empty
  -- set_insert
  · exact TLA.LawfulFinSet.mem_insert
  -- set_remove
  · exact TLA.LawfulFinSet.mem_remove
  -- set_inter
  · exact TLA.LawfulFinSet.mem_inter
  -- set_union
  · intro r a b
    change TSet.contains r (TSet.union a b) = true ↔ _
    rw [TSet.contains_union, Bool.or_eq_true]
    rfl
  -- set_difference
  · intro r a b
    change TSet.contains r (TSet.diff a b) = true ↔ _
    rw [TSet.contains_diff, Bool.and_eq_true, Bool.not_eq_true']
    exact and_congr_right fun _ => Bool.eq_false_iff
  -- set_card_nonneg
  · exact TLA.LawfulFinSet.card_nonneg
  -- set_card_empty
  · exact TLA.LawfulFinSet.card_empty
  -- set_card_insert
  · exact TLA.LawfulFinSet.card_insert
  -- set_card_remove
  · exact TLA.LawfulFinSet.card_remove
  -- set_index_range
  · exact Executable.set_index_range
  -- set_index_inverse
  · exact Executable.set_index_inverse
  -- set_index_onto
  · exact Executable.set_index_onto
  -- ack_zero
  · intro r
    change (Vector.replicate n (0 : Int))[r.val] = 0
    simp
  -- ack_put_self
  · intro m r i
    change (m.set r.val i)[r.val] = i
    simp
  -- ack_put_other
  · intro m r s i h
    change (m.set r.val i)[s.val] = m[s.val]
    exact Vector.getElem_set_ne r.isLt s.isLt (fun e => h (Fin.ext e.symm))
  -- ack_ext
  · intro a b h
    apply Vector.ext
    intro i hi
    exact h ⟨i, hi⟩
  -- matching_members
  · exact Executable.matching_members
  -- config_ext
  · intro a b hd hv
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    have he := hd k
    change a.contains k = b.contains k at he
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?] at he
    cases ha : a[k]? with
    | none =>
      cases hb : b[k]? with
      | none => rfl
      | some v => simp [ha, hb] at he
    | some v =>
      cases hb : b[k]? with
      | none => simp [ha, hb] at he
      | some w =>
        have hm : FinMap.has k a := by
          change a.contains k = true
          simp [Std.ExtTreeMap.contains_eq_isSome_getElem?, ha]
        have h := hv k hm
        change a.getD k TSet.empty = b.getD k TSet.empty at h
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, ha, hb] at h
        exact congrArg some h
  -- config_empty
  · intro k
    change ¬ (∅ : ConfigurationMap n).contains k
    simp
  -- config_put_has
  · intro c k j s
    simp only [Executable.configMem]
    change k ∈ c.insert j s ↔ k = j ∨ k ∈ c
    rw [Std.ExtTreeMap.mem_insert]
    constructor <;> intro h
    · exact h.imp (fun he => (Std.LawfulEqCmp.eq_of_compare he).symm) id
    · exact h.imp (fun he => by subst k; simp) id
  -- config_put_same
  · intro c k s
    change (c.insert k s).getD k TSet.empty = s
    simp
  -- config_put_other
  · intro c k j s h
    change (c.insert j s).getD k TSet.empty = c.getD k TSet.empty
    rw [Std.ExtTreeMap.getD_insert]
    have hc : compare j k ≠ .eq := fun he => h (Std.LawfulEqCmp.eq_of_compare he).symm
    simp [hc]
  -- config_lower
  · intro c k i
    simp only [Executable.restrictConfigLower, Executable.restrict_has, decide_eq_true_eq]
  -- config_upper
  · intro c k i
    simp only [Executable.restrictConfigUpper, Executable.restrict_has, decide_eq_true_eq]
  -- config_lower_lookup
  · exact fun c k i => Executable.restrict_lookup c k (fun j => decide (i ≤ j))
  -- config_upper_lookup
  · exact fun c k i => Executable.restrict_lookup c k (fun j => decide (j ≤ i))
  -- max_signature_member
  · intro s
    show Executable.maxCommittableIndex s = 0 ∨ (1 ≤ Executable.maxCommittableIndex s ∧
      Executable.maxCommittableIndex s ≤ (s.length : Int) ∧ (TLA.listNth s (Executable.maxCommittableIndex s)).kind = .TypeSignature)
    unfold Executable.maxCommittableIndex
    exact (Executable.lastWhere_result _ 0 s.length).imp id fun ⟨h1,h2,h3⟩ =>
      ⟨by omega, by simpa using h2, of_decide_eq_true h3⟩
  -- max_signature_greatest
  · intro s i hi hlen he
    exact Executable.lastWhere_greatest _ 0 s.length i (by omega) (by simpa using hlen) (by simpa using he)
  -- last_term_match_member
  · intro s t
    show Executable.lastTermAtMost s t = 0 ∨ (1 ≤ Executable.lastTermAtMost s t ∧
      Executable.lastTermAtMost s t ≤ (s.length : Int) ∧ (TLA.listNth s (Executable.lastTermAtMost s t)).term ≤ t)
    unfold Executable.lastTermAtMost
    exact (Executable.lastWhere_result _ 0 s.length).imp id fun ⟨h1,h2,h3⟩ =>
      ⟨by omega, by simpa using h2, of_decide_eq_true h3⟩
  -- last_term_match_greatest
  · intro s t i hi hlen he
    exact Executable.lastWhere_greatest _ 0 s.length i (by omega) (by simpa using hlen)
      (show decide ((TLA.listNth s i).term ≤ t) = true from decide_eq_true he)
  -- max_config_member
  · exact fun c i h => (Executable.largestConfig_result c i h).1
  -- max_config_greatest
  · exact fun c i h => (Executable.largestConfig_result c i h).2
  -- multiple_configs
  · exact Executable.multiple_spec
  -- next_config
  · exact Executable.next_spec
  -- last_config_member
  · exact Executable.lastConfig_result
  -- last_config_greatest
  · exact Executable.lastConfig_greatest
  -- config_union_members
  · intro c n
    rw [Executable.configUnion, Executable.mem_filter]
    exact (and_iff_right (Executable.allMem n)).trans (Executable.configAny c fun _ v => FinSet.mem n v)
  -- highest_config_member
  · exact fun c s => (Executable.highestConfig_spec c s).1
  -- highest_config_greatest
  · exact fun c s i => ⟨(Executable.highestConfig_spec c s).2.1, (Executable.highestConfig_spec c s).2.2 i⟩
  -- merge_config_domain
  · intro c prev i s
    change FinMap.has i (Executable.mergeReconfigs c prev s) ↔
      FinMap.has i c ∨ (prev < i ∧ i ≤ prev + (s.length : Int) ∧ (TLA.listNth s (i - prev)).kind = .TypeReconfiguration)
    simp only [Executable.mergeReconfigs, Executable.foldReconfigs_domain, Executable.mem_range, and_assoc]
  -- merge_config_lookup
  · intro c prev i s h
    exact Executable.foldReconfigs_lookup prev s c (Executable.range prev (prev + s.length)) i h
  -- retirement_index_result
  · intro l n
    have hr := Executable.firstWhere_result (Executable.retirementPosition l n) l.length
    change (Executable.retirementIndexLog l n = 0 ∧ _) ∨ _
    rcases hr with h | ⟨hlo,hhi,hk⟩
    · left
      refine ⟨h, ?_⟩
      rintro ⟨k, hk⟩
      obtain ⟨h1,h2,h3⟩ := (Executable.retirement_position_spec l n k).mpr hk
      have hp := (Executable.firstWhere_least _ l.length k h1 h2 h3).1
      omega
    · exact Or.inr ((Executable.retirement_position_spec l n _).mp ⟨hlo,hhi,hk⟩)
  -- retirement_index_least
  · intro l n k hk
    obtain ⟨hlo,hhi,hp⟩ := (Executable.retirement_position_spec l n k).mpr hk
    exact (Executable.firstWhere_least _ l.length k hlo hhi hp).2
  -- all_retired_members
  · intro l n
    simp only [Executable.allRetired, Executable.mem_filter, Executable.allMem n, true_and, decide_eq_true_eq]
  -- retirement_txn_members
  · intro l n
    simp only [Executable.allRetiredCommittedTxns, Executable.mem_filter, Executable.allMem n, true_and,
      Executable.someWhere_iff, Executable.isRetiredEntry, decide_eq_true_eq]
    constructor <;> rintro ⟨i, hi, hlen, he⟩ <;> exact ⟨i, by omega, hlen, he⟩
  -- is_retired_committed
  · intro l ci n
    simp only [Executable.isRetiredCommittedLog, Executable.someWhere_iff,
      Executable.isRetiredEntry, decide_eq_true_eq]
    constructor <;> rintro ⟨i, hi, hk, he⟩ <;> exact ⟨i, by omega, hk, he⟩
  -- membership_from_log
  · exact fun _ _ _ => rfl
  -- finished_retirement_members
  · intro rc l ci n
    simp only [Executable.finishRetirements, Executable.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    apply and_congr_right
    intro _
    by_cases hr : Executable.retirementIndexLog l n = 0 <;>
      by_cases hc : Executable.retirementIndexLog l n ≤ ci <;>
      by_cases hret : Executable.isRetiredCommittedLog l ci n = true <;>
      simp [Executable.calcMembershipState, hr, hc, hret] <;>
      split <;> simp
  -- watermark
  · intro c m s i
    change (c.toList.all fun (k, v) => decide (i < k) || Executable.majoritarian (FinSet.insert s (Executable.matching m i)) v) = true ↔
      ∀ k, FinMap.has k c → k ≤ i → 2 * FinSet.card (FinSet.inter (FinSet.insert s (Executable.matching m i)) (FinMap.lookup c k)) > FinSet.card (FinMap.lookup c k)
    refine (Executable.configAll c (fun k v => decide (i < k) || Executable.majoritarian (FinSet.insert s (Executable.matching m i)) v)).trans ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq, Executable.majoritarian]
    constructor
    · intro h k hk hki
      exact (h k hk).resolve_left (by omega)
    · intro h k hk
      by_cases hki : k ≤ i
      · exact Or.inr (h k hk hki)
      · exact Or.inl (by omega)
  -- candidate_config
  · intro c i s
    change (c.toList.any fun (k, v) => decide (k ≤ i ∧ FinSet.mem s v = true)) = true ↔ _
    exact (Executable.configAny c (fun k v => decide (k ≤ i ∧ FinSet.mem s v = true))).trans (by simp only [decide_eq_true_eq])
  -- votes_by_configuration
  · intro c v
    change (c.toList.all fun (_, s) => Executable.majoritarian v s) = true ↔
      ∀ k, FinMap.has k c → 2 * FinSet.card (FinSet.inter v (FinMap.lookup c k)) > FinSet.card (FinMap.lookup c k)
    exact (Executable.configAll c (fun _ s => Executable.majoritarian v s)).trans (by simp only [Executable.majoritarian, decide_eq_true_eq])
  -- highest_commit_member
  · intro l ci term c m s
    exact (Executable.highest_commit_spec l ci term c m s).1
  -- highest_commit_greatest
  · intro l ci term c m s i hi
    exact (Executable.highest_commit_spec l ci term c m s).2.2 i hi
  -- highest_commit_nonneg
  · intro l ci term c m s
    exact (Executable.highest_commit_spec l ci term c m s).2.1
  -- first_from_member
  · exact Executable.firstFrom_result
  -- first_from_least
  · intro q s i hi hlen he
    exact Executable.firstWhere_least _ q.length i hi hlen (decide_eq_true he)
  -- message_membership
  · intro q m
    simp only [Executable.hasMessage, Executable.someWhere_iff, decide_eq_true_eq]
    constructor <;> rintro ⟨i, hi, hlen, he⟩ <;> exact ⟨i, by omega, hlen, he⟩
  -- erase_missing
  · intro q m hm
    dsimp [Executable.eraseFirst]
    rcases Executable.firstWhere_result (fun i => decide (TLA.listNth q i = m)) q.length with h | ⟨hlo,hhi,he⟩
    · simp [h]
    · have hh : Executable.hasMessage q m := by
        simp only [Executable.hasMessage, Executable.someWhere_iff, decide_eq_true_eq]
        exact ⟨_, by omega, hhi, of_decide_eq_true he⟩
      exact False.elim (hm hh)
  -- erase_first
  · intro q m i hlo hhi he first
    let p := fun k => decide (TLA.listNth q k = m)
    have hle := Executable.firstWhere_least p q.length i hlo hhi (decide_eq_true he)
    have hp : Executable.firstWhere p q.length = i := by
      rcases Executable.firstWhere_result p q.length with h | ⟨hl,hr,hh⟩
      · omega
      · by_contra hn
        exact first _ hl (by omega) (of_decide_eq_true hh)
    dsimp [Executable.eraseFirst]
    change (if Executable.firstWhere p q.length = 0 then q else _) = _
    rw [hp, ite_eq_right (by omega : i ≠ 0)]
  -- log_prefix
  · intro a b
    simp only [Executable.isPrefixSeq, Bool.and_eq_true, Executable.each_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h,hs⟩
      refine ⟨?_, fun i hi hlen => hs i (by omega) hlen⟩
      change (a.length : Int) ≤ (b.length : Int)
      exact_mod_cast h
    · rintro ⟨h,hs⟩
      change (a.length : Int) ≤ (b.length : Int) at h
      exact ⟨by exact_mod_cast h, fun i hi hlen => hs i (by omega) hlen⟩
  -- agree_term
  · intro l i es
    simp only [Executable.termsAgree, Executable.each_iff, decide_eq_true_eq]
    constructor <;> intro h k hk hlen <;> exact h k (by omega) hlen
  -- conflict_term
  · intro l i es
    simp only [Executable.hasConflict, Executable.someWhere_iff, decide_eq_true_eq]
    constructor <;> rintro ⟨k, hk, hlen, h⟩ <;> exact ⟨k, by omega, hlen, h⟩
  -- agree_entry
  · intro l p es
    simp only [Executable.entriesAgree, Executable.each_iff, decide_eq_true_eq]
    constructor <;> intro h k hk hlen <;> exact h k (by omega) hlen

instance (n : Nat) [NeZero n] :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions (InstanceAssumptions n) :=
  ⟨configuredAssumptions n⟩
