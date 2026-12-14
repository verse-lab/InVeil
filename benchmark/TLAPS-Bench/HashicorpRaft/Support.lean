-- Concrete records for the constructor/projection theory of the shared model.
@[veil_decl] structure ExecutableEntry (configType value : Type) where
  term : Int
  kind : EntryKind
  config : configType
  val : value
-- TLA+ sequences of log entries: `TLA.TSeq` (`lq`) below, `TLA.listSeq` on `List`.
@[veil_decl] structure ExecutableMessage (server configType value : Type) where
  mtype : MsgKind
  msubtype : SubKind
  mterm : Int
  mlastLogTerm : Int
  mlastLogIndex : Int
  mvoteGranted : Bool
  mprevLogIndex : Int
  mprevLogTerm : Int
  mentries : List (ExecutableEntry configType value)
  mcommitIndex : Int
  msuccess : Bool
  mmatchIndex : Int
  msource : server
  mdest : server
@[veil_decl] structure ExecutableElection (server configType value : Type) where
  eserver : server
  eterm : Int
  eentries : List (ExecutableEntry configType value)
@[veil_decl] structure ExecutableCommit (server configType value : Type) where
  cserver : server
  cterm : Int
  centries : List (ExecutableEntry configType value)

abbrev configuredSorts (servers values : Type) [Ord servers] [Ord values] [Std.TransOrd servers] [Std.LawfulEqOrd servers] : Instantiation :=
  { server := servers
    value := Option values
    serverSet := OrdList servers
    logEntry := ExecutableEntry (OrdList servers) (Option values)
    logSeq := List (ExecutableEntry (OrdList servers) (Option values))
    message := ExecutableMessage servers (OrdList servers) (Option values)
    electionRec := ExecutableElection servers (OrdList servers) (Option values)
    commitRec := ExecutableCommit servers (OrdList servers) (Option values)
    commitSet := OrdList (ExecutableCommit servers (OrdList servers) (Option values))
    electionSet := OrdList (ExecutableElection servers (OrdList servers) (Option values))
    messageBag := TMapMultiset (ExecutableMessage servers (OrdList servers) (Option values)) }

instance configuredServerSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet


instance configuredCommitSets (n m : Nat) :
    TLA.FinSet (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (OrdList (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))) := TLA.FinSet.ofLawfulTSet
instance configuredElectionSets (n m : Nat) :
    TLA.FinSet (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (OrdList (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))) := TLA.FinSet.ofLawfulTSet


instance configuredServerLaws (n : Nat) :
    @TLA.LawfulFinSet (Fin n) (OrdList (Fin n)) (configuredServerSets n) :=
  TLA.FinSet.ofLawfulTSet_lawful

instance configuredCommitLaws (n m : Nat) :
    @TLA.LawfulFinSet (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m))) (OrdList (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))) (configuredCommitSets n m) :=
  TLA.FinSet.ofLawfulTSet_lawful

instance configuredElectionLaws (n m : Nat) :
    @TLA.LawfulFinSet (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m))) (OrdList (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))) (configuredElectionSets n m) :=
  TLA.FinSet.ofLawfulTSet_lawful

namespace Executable

def setIndex (s : OrdList (Fin n)) (x : Fin n) : Int :=
  ((TSet.toList s).idxOf x : Int)

def setAt [NeZero n] (s : OrdList (Fin n)) (k : Int) : Fin n :=
  (TSet.toList s).getD k.toNat 0

/-- The least index less than the bound satisfying a predicate, or the bound. -/
def firstWhere (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p 0 then 0 else 1 + firstWhere (fun k => p (k + 1)) n

/-- The greatest positive index at most the bound satisfying a predicate, or zero. -/
def lastWhere (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else lastWhere p n

def mismatch [Inhabited σ] [Inhabited ν]
    (old entries : List (ExecutableEntry σ ν)) (prev : Int) (j : Nat) : Bool :=
  decide ((old.length : Int) < prev + (j : Int) + 1 ∨
    (TLA.listNth old (prev + (j : Int) + 1)).term ≠ (TLA.listNth entries ((j : Int) + 1)).term)

def firstNew [Inhabited σ] [Inhabited ν]
    (old entries : List (ExecutableEntry σ ν)) (prev : Int) : Int :=
  (firstWhere (mismatch old entries prev) entries.length : Int) + 1

def isConfigIndex [Inhabited σ] [Inhabited ν]
    (s : List (ExecutableEntry σ ν)) (k : Int) : Bool :=
  decide (1 ≤ k ∧ k ≤ (s.length : Int) ∧ (TLA.listNth s k).kind = EntryKind.ConfigEntry)

def latestConfigIdxIn [Inhabited σ] [Inhabited ν]
    (s : List (ExecutableEntry σ ν)) (bound : Int) : Int :=
  lastWhere (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound)) s.length


abbrev Message (n m : Nat) := ExecutableMessage (Fin n) (OrdList (Fin n)) (Option (Fin m))
abbrev Bag (n m : Nat) := TMapMultiset (Message n m)

def voteRequest (sender : Fin n) (term lastTerm lastIndex : Int) (receiver : Fin n) : Message n m :=
  ⟨.RequestVoteRequest, .NoSub, term, lastTerm, lastIndex, false, 0, 0, [], 0, false, 0,
    sender, receiver⟩

def sendVoteRequests (bag : Bag n m) (targets : OrdList (Fin n)) (sender : Fin n)
    (term lastTerm lastIndex : Int) : Bag n m :=
  let receivers := targets.val.filter fun receiver => decide (receiver ≠ sender)
  TLA.addMessages bag (receivers.map (voteRequest sender term lastTerm lastIndex))

theorem count_voteRequests (b : Bag n m) (targets : OrdList (Fin n)) (sender : Fin n)
    (term lastTerm lastIndex : Int) (q : Message n m) :
    (TMultiset.count q (sendVoteRequests b targets sender term lastTerm lastIndex) : Int) =
      TMultiset.count q b +
      if q.mdest ≠ sender ∧ TLA.FinSet.mem q.mdest targets ∧
        q = voteRequest sender term lastTerm lastIndex q.mdest then 1 else 0 := by
  let make : Fin n → Message n m := voteRequest sender term lastTerm lastIndex
  let receivers := targets.val.filter fun receiver => decide (receiver ≠ sender)
  have hinj : Function.Injective make :=
    fun _ _ h => congrArg ExecutableMessage.mdest h
  have hnodup : (receivers.map make).Nodup :=
    (TLA.LawfulTSet.toList_nodup targets |>.filter _).map hinj
  have hmem : q ∈ receivers.map make ↔ q.mdest ≠ sender ∧ TLA.FinSet.mem q.mdest targets ∧
      q = make q.mdest := by
    rw [List.mem_map]
    constructor
    · rintro ⟨receiver, hr, rfl⟩
      have h := List.mem_filter.mp hr
      exact ⟨of_decide_eq_true h.2, (TSet.toList_contains_iff _ _).mpr h.1, rfl⟩
    · rintro ⟨hne, hcontains, heq⟩
      exact ⟨q.mdest, List.mem_filter.mpr ⟨(TSet.toList_contains_iff _ _).mp hcontains,
        decide_eq_true hne⟩, heq.symm⟩
  change (TMultiset.count q (TLA.addMessages b (receivers.map make)) : Int) = _
  rw [TLA.count_addMessages]
  by_cases hm : q ∈ receivers.map make
  · rw [List.count_eq_one_of_mem hnodup hm, if_pos (hmem.mp hm)]
    exact Int.natCast_add _ _
  · have hnone : ¬ (q.mdest ≠ sender ∧ TLA.FinSet.mem q.mdest targets ∧ q = make q.mdest) :=
      fun h => hm (hmem.mpr h)
    rw [List.count_eq_zero.mpr hm, if_neg hnone]
    exact Int.natCast_add _ _

end Executable

abbrev ConfiguredTheory (n m : Nat) : Type :=
  Theory (Fin n) (Option (Fin m)) (OrdList (Fin n)) role_IndT
    (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))) (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))
    (ExecutableMessage (Fin n) (OrdList (Fin n)) (Option (Fin m))) (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))
    (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))
    (Executable.Bag n m)
    (OrdList (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m))))
    (OrdList (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m))))

abbrev configuredTheory {n m : Nat} [NeZero n] : ConfiguredTheory n m :=
  { makeEntry := ExecutableEntry.mk, entryTerm := ExecutableEntry.term
    entryKind := ExecutableEntry.kind, entryConfig := ExecutableEntry.config
    entryValue := ExecutableEntry.val
    makeMessage := ExecutableMessage.mk, mtype := ExecutableMessage.mtype
    msubtype := ExecutableMessage.msubtype, mterm := ExecutableMessage.mterm
    mlastLogTerm := ExecutableMessage.mlastLogTerm, mlastLogIndex := ExecutableMessage.mlastLogIndex
    mvoteGranted := ExecutableMessage.mvoteGranted, mprevLogIndex := ExecutableMessage.mprevLogIndex
    mprevLogTerm := ExecutableMessage.mprevLogTerm, mentries := ExecutableMessage.mentries
    mcommitIndex := ExecutableMessage.mcommitIndex, msuccess := ExecutableMessage.msuccess
    mmatchIndex := ExecutableMessage.mmatchIndex, msource := ExecutableMessage.msource
    mdest := ExecutableMessage.mdest
    makeElection := ExecutableElection.mk, eserver := ExecutableElection.eserver
    eterm := ExecutableElection.eterm, eentries := ExecutableElection.eentries
    makeCommit := ExecutableCommit.mk, cserver := ExecutableCommit.cserver
    cterm := ExecutableCommit.cterm, centries := ExecutableCommit.centries
    setIndex := Executable.setIndex, setAt := Executable.setAt
    firstNew := Executable.firstNew, latestConfigIdxIn := Executable.latestConfigIdxIn
    allServers := OrdList.ofList (List.finRange n)
    isValue := Option.isSome
    NilValue := none
    nilServer := 0
    emptyBag := TMultiset.empty
    insertMessage := TMultiset.insert, removeMessage := TMultiset.remove
    multiplicity := fun b m => TMultiset.count m b
    sendVoteRequests := Executable.sendVoteRequests }

namespace Executable
open TLA

variable {n m : Nat} [NeZero n]

theorem mem_iff (s : (OrdList (Fin n))) (x : (Fin n)) : FinSet.mem x s = true ↔ x ∈ TSet.toList s :=
  TSet.toList_contains_iff x s
theorem card_eq (s : (OrdList (Fin n))) : FinSet.card s = ((TSet.toList s).length : Int) := by
  show ((TSet.count s : Nat) : Int) = _
  rw [LawfulTSet.count_eq_length]

theorem set_index_range (s : (OrdList (Fin n))) (x : (Fin n)) (h : FinSet.mem x s = true) :
    0 ≤ setIndex s x ∧ setIndex s x < FinSet.card s := by
  have := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  rw [card_eq]; unfold setIndex; omega

theorem set_index_inverse (s : (OrdList (Fin n))) (x : (Fin n)) (h : FinSet.mem x s = true) :
    setAt s (setIndex s x) = x := by
  have hlt := List.idxOf_lt_length_of_mem ((mem_iff s x).mp h)
  simp only [setAt, setIndex, Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]
  exact List.getElem_idxOf hlt

theorem set_index_onto (s : (OrdList (Fin n))) (k : Int) (h0 : 0 ≤ k) (hk : k < FinSet.card s) :
    FinSet.mem (setAt s k) s = true ∧ setIndex s (setAt s k) = k := by
  rw [card_eq] at hk
  have hlt : k.toNat < (TSet.toList s).length := by omega
  have hat : setAt s k = (TSet.toList s)[k.toNat] := by
    simp only [setAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hat, mem_iff]
  refine ⟨List.getElem_mem hlt, ?_⟩
  simp only [setIndex]
  rw [List.Nodup.idxOf_getElem (LawfulTSet.toList_nodup s)]
  omega

/-- The configured set contains every server in the selected carrier. -/
theorem all_servers_total (s : Fin n) :
    FinSet.mem s (OrdList.ofList (List.finRange n) : OrdList (Fin n)) = true := by
  rw [mem_iff]
  show s ∈ OrdList.ofList.inner (List.finRange n)
  rw [(OrdList.ofList.inner_spec (List.finRange n)).2]
  exact List.mem_finRange s

/-- `SubSeq`'s length, `Max(0, hi - lo + 1)`, from `TLA.listLawful`'s two laws. -/
theorem subseq_length (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (lo hi : Int) : TSeq.len (TSeq.subSeq s lo hi) = maxI 0 (hi - lo + 1) := by
  by_cases h : 0 ≤ hi - lo + 1
  · rw [TLA.LawfulTSeq.len_subSeq s lo hi h]; unfold maxI; split <;> omega
  · rw [TLA.LawfulTSeq.len_subSeq_empty s lo hi (by omega)]; unfold maxI; split <;> omega

theorem firstWhere_le (p : Nat → Bool) (n : Nat) : firstWhere p n ≤ n := by
  induction n generalizing p with
  | zero => simp [firstWhere]
  | succ n ih =>
    simp only [firstWhere]
    split
    · omega
    · have := ih (fun k => p (k + 1)); omega

theorem firstWhere_before (p : Nat → Bool) (n j : Nat) (h : j < firstWhere p n) : p j = false := by
  induction n generalizing p j with
  | zero => simp [firstWhere] at h
  | succ n ih =>
    simp only [firstWhere] at h
    split at h
    · omega
    · rename_i hp
      cases j with
      | zero => simpa using hp
      | succ j => exact ih (fun k => p (k + 1)) j (by omega)

theorem firstWhere_hit (p : Nat → Bool) (n : Nat) (h : firstWhere p n < n) : p (firstWhere p n) = true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    simp only [firstWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp
      simpa [hp, Nat.add_comm] using ih (fun k => p (k + 1)) (by omega)

theorem lastWhere_le (p : Nat → Bool) (n : Nat) : lastWhere p n ≤ n := by
  induction n with
  | zero => simp [lastWhere]
  | succ n ih => simp only [lastWhere]; split <;> omega

theorem lastWhere_member (p : Nat → Bool) (n : Nat) (h : lastWhere p n ≠ 0) : p (lastWhere p n) = true := by
  induction n with
  | zero => simp [lastWhere] at h
  | succ n ih =>
    simp only [lastWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp; simpa [hp] using ih h

theorem lastWhere_greatest (p : Nat → Bool) (n k : Nat) (hk0 : 1 ≤ k) (hkn : k ≤ n) (hpk : p k = true) :
    k ≤ lastWhere p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [lastWhere]
    split
    · omega
    · rename_i hp
      have : k ≤ n := by
        by_cases h : k ≤ n
        · exact h
        · have heq : k = n + 1 := by omega
          exact False.elim (hp (heq ▸ hpk))
      exact ih this

theorem len_eq (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) : TSeq.len s = (s.length : Int) := rfl
theorem nth_eq (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (k : Int) : TSeq.nth s k = TLA.listNth s k := rfl

theorem first_new_range (old entries : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (prev : Int) (_ : 0 ≤ prev) :
    1 ≤ firstNew old entries prev ∧ firstNew old entries prev ≤ TSeq.len entries + 1 := by
  have h := firstWhere_le (mismatch old entries prev) entries.length
  simp only [firstNew, len_eq]
  omega

theorem first_new_before (old entries : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (prev j : Int) (_ : 0 ≤ prev)
    (hj : 1 ≤ j) (hlt : j < firstNew old entries prev) :
    prev + j ≤ TSeq.len old ∧ (TSeq.nth old (prev + j)).term = (TSeq.nth entries j).term := by
  have hjcast : ((j - 1).toNat : Int) + 1 = j := by omega
  have h := firstWhere_before (mismatch old entries prev) entries.length (j - 1).toNat
    (by unfold firstNew at hlt; omega)
  simp only [mismatch, Int.add_assoc, hjcast, decide_eq_false_iff_not, not_or, Decidable.not_not] at h
  exact ⟨by rw [len_eq]; omega, h.2⟩

theorem first_new_mismatch (old entries : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (prev : Int) (_ : 0 ≤ prev)
    (hlt : firstNew old entries prev ≤ TSeq.len entries) :
    TSeq.len old < prev + firstNew old entries prev ∨
      (TSeq.nth old (prev + firstNew old entries prev)).term ≠
        (TSeq.nth entries (firstNew old entries prev)).term := by
  have h := firstWhere_hit (mismatch old entries prev) entries.length
    (by unfold firstNew at hlt; rw [len_eq] at hlt; omega)
  simpa only [mismatch, firstNew, Int.add_assoc, decide_eq_true_eq, len_eq, nth_eq] using h

def configIndexProp (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (k : Int) : Prop :=
  1 ≤ k ∧ k ≤ TSeq.len s ∧ (TSeq.nth s k).kind = EntryKind.ConfigEntry

theorem isConfigIndex_iff (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (k : Int) : isConfigIndex s k = true ↔ configIndexProp s k := by
  simp only [isConfigIndex, configIndexProp, decide_eq_true_eq, len_eq, nth_eq]

theorem latest_config_member (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (bound : Int) (hn : latestConfigIdxIn s bound ≠ 0) :
    configIndexProp s (latestConfigIdxIn s bound) ∧ latestConfigIdxIn s bound ≤ bound := by
  have h := lastWhere_member (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound)) s.length
    (fun h => hn (by simp only [latestConfigIdxIn, h, Int.natCast_zero]))
  simp only [Bool.and_eq_true, decide_eq_true_eq, isConfigIndex_iff] at h
  exact h

theorem latest_config_greatest (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (bound k : Int)
    (hk : configIndexProp s k) (hb : k ≤ bound) : k ≤ latestConfigIdxIn s bound := by
  have hk0 : 1 ≤ k := hk.1
  have hcast : (k.toNat : Int) = k := by omega
  have h := lastWhere_greatest (fun k => isConfigIndex s (k : Int) && decide ((k : Int) ≤ bound))
    s.length k.toNat (by omega)
    (by have h1 := hk.2.1; rw [len_eq] at h1; omega)
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, isConfigIndex_iff, hcast]; exact ⟨hk, hb⟩)
  unfold latestConfigIdxIn
  omega

theorem latest_config_empty (s : (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))) (bound : Int) :
    latestConfigIdxIn s bound = 0 ↔ ¬ ∃ k : Int, configIndexProp s k ∧ k ≤ bound := by
  constructor
  · intro he ⟨k, hk, hb⟩
    have h := latest_config_greatest s bound k hk hb
    have h0 : 1 ≤ k := hk.1
    omega
  · intro hn
    by_cases he : latestConfigIdxIn s bound = 0
    · exact he
    · exact False.elim (hn ⟨_, latest_config_member s bound he⟩)
end Executable

theorem configuredAssumptions (n m : Nat) [NeZero n] [NeZero m] :
    Assumptions (ρ := ConfiguredTheory n m)
      (Fin n) (Option (Fin m)) (OrdList (Fin n)) role_IndT
      (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))) (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))
      (ExecutableMessage (Fin n) (OrdList (Fin n)) (Option (Fin m))) (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (Executable.Bag n m)
      (OrdList (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m))))
      (OrdList (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m))))
      (configuredTheory (n := n) (m := m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rfl
  · exact fun _ _ => Int.natCast_nonneg _
  · intro b m
    change (TMultiset.contains m b = true) ↔ 0 < (TMultiset.count m b : Int)
    simpa using (TLA.LawfulTMultiset.contains_count m b)
  · intro b m q
    by_cases h : q = m
    · subst q
      simp [configuredTheory, TLA.LawfulTMultiset.count_insert_self]
    · simp [configuredTheory, h, TLA.LawfulTMultiset.count_insert_other _ _ _ h]
  · intro b m q hp
    by_cases h : q = m
    · subst q
      change 0 < (TMultiset.count m b : Int) at hp
      change (TMultiset.count m (TMultiset.remove m b) : Int) =
        (TMultiset.count m b : Int) - (if m = m then 1 else 0)
      have enough : 1 ≤ TMultiset.count m b := by exact_mod_cast hp
      rw [TLA.LawfulTMultiset.count_remove_self, Int.ofNat_sub enough]
      simp
    · simp [configuredTheory, h, TLA.LawfulTMultiset.count_remove_other _ _ _ h]
  · exact Executable.count_voteRequests

  · exact TLA.LawfulFinSet.mem_empty
  · intro h c d
    exact TLA.LawfulFinSet.mem_insert d c h
  · exact TLA.LawfulFinSet.mem_empty
  · intro h c d
    exact TLA.LawfulFinSet.mem_insert d c h

  -- The records: constructors and projections.
  · exact fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ => rfl
  -- The server sets.
  · exact TLA.LawfulFinSet.ext
  · exact TLA.LawfulFinSet.mem_empty
  · exact TLA.LawfulFinSet.mem_insert
  · exact TLA.LawfulFinSet.mem_remove
  · exact TLA.LawfulFinSet.mem_inter
  · exact TLA.LawfulFinSet.card_nonneg
  · exact TLA.LawfulFinSet.card_empty
  · exact TLA.LawfulFinSet.card_insert
  · exact TLA.LawfulFinSet.card_remove
  · exact Executable.set_index_range
  · exact Executable.set_index_inverse
  · exact Executable.set_index_onto
  -- The logs: `TLA.listLawful`.
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact TLA.LawfulTSeq.len_concat
  · exact TLA.LawfulTSeq.nth_concat_left
  · exact TLA.LawfulTSeq.nth_concat_right
  · exact Executable.subseq_length
  · exact fun s lo hi k h1 h2 _ _ => TLA.LawfulTSeq.nth_subSeq s lo hi k h1 h2
  -- The log functions.
  · exact Executable.first_new_range
  · exact Executable.first_new_before
  · exact Executable.first_new_mismatch
  · exact Executable.latest_config_empty
  · exact Executable.latest_config_member
  · exact Executable.latest_config_greatest
  -- The constants.
  · exact Executable.all_servers_total
  · exact ⟨some 0, rfl⟩
  · change ¬ (false = true)
    decide

instance {n m : Nat} [NeZero n] [NeZero m] :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions (Assumptions (ρ := ConfiguredTheory n m)
      (Fin n) (Option (Fin m)) (OrdList (Fin n)) role_IndT
      (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))) (List (ExecutableEntry (OrdList (Fin n)) (Option (Fin m))))
      (ExecutableMessage (Fin n) (OrdList (Fin n)) (Option (Fin m))) (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m)))
      (Executable.Bag n m)
      (OrdList (ExecutableCommit (Fin n) (OrdList (Fin n)) (Option (Fin m))))
      (OrdList (ExecutableElection (Fin n) (OrdList (Fin n)) (Option (Fin m))))
      (configuredTheory (n := n) (m := m))) :=
  ⟨configuredAssumptions n m⟩

-- Resolve index quantifiers over exactly the bounded integer interval.
namespace Executable

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

end Executable

instance (priority := high) boundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo ≤ k → k ≤ hi → p k) :=
  decidable_of_iff (∀ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_imp])

instance (priority := high) boundedIntExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ k : Int, lo ≤ k ∧ k ≤ hi ∧ p k) :=
  decidable_of_iff (∃ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_assoc])

instance (priority := high) boundedIntCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi ∧ p k) where
  find _ := (Executable.indices lo hi).filter fun k => decide (p k)
  find_iff k := by simp [Executable.mem_indices, and_assoc]


instance (priority := high) intIntervalCandidates (lo hi : Int) :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi) where
  find _ := Executable.indices lo hi
  find_iff := Executable.mem_indices lo hi

instance (priority := high) strictBoundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo < k → k ≤ hi → p k) :=
  decidable_of_iff ((Executable.indices (lo + 1) hi).all fun k => decide (p k)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, Executable.mem_indices, and_imp]
    constructor
    · intro h k hk
      exact h k (by omega)
    · intro h k hk
      exact h k (by omega))

instance (priority := high) strictBoundedIntCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo < k ∧ k ≤ hi ∧ p k) where
  find _ := (Executable.indices (lo + 1) hi).filter fun k => decide (p k)
  find_iff k := by
    simp only [List.mem_filter, Executable.mem_indices, decide_eq_true_eq, and_assoc]
    constructor
    · intro h; exact ⟨by omega, h.2⟩
    · intro h; exact ⟨by omega, h.2⟩

/-- `ConfigurationSafety`'s two configuration indices, each in `1 .. Len(log)` by `configIndex`. -/
instance (priority := high) decIntBallTwoIndices (H : Prop) [Decidable H] (n : Int) (R : Int → Prop)
    [DecidablePred R] (P : Int → Int → Prop) [∀ a b, Decidable (P a b)] :
    Decidable (∀ a b : Int, H → (1 ≤ a ∧ a ≤ n ∧ R a) → (1 ≤ b ∧ b ≤ n ∧ R b) → P a b) :=
  decidable_of_iff (H → (Executable.indices 1 n).all fun a => (Executable.indices 1 n).all fun b =>
      decide (R a → R b → P a b)) (by
    simp only [List.all_eq_true, Executable.mem_indices, decide_eq_true_eq]
    constructor
    · intro h a b hH ha hb; exact h hH a (by omega) b (by omega) ha.2.2 hb.2.2
    · intro h hH a ha b hb hRa hRb; exact h a b hH ⟨by omega, ha.2, hRa⟩ ⟨by omega, hb.2, hRb⟩)


instance (priority := high) storedSetForall {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    (s : OrdList α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ x, @TLA.FinSet.mem α (OrdList α) TLA.FinSet.ofLawfulTSet x s = true → p x) :=
  decidable_of_iff (∀ x ∈ s.val, p x) (by
    constructor
    · intro h x hx
      exact h x ((TSet.toList_contains_iff x s).mp hx)
    · intro h x hx
      exact h x ((TSet.toList_contains_iff x s).mpr hx))

instance (priority := high) storedBagForall {α κ : Type} [TLA.BagMembership α κ]
    (bag : κ) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ m, TLA.BagMembership.contains m bag = true → p m) :=
  let members := TLA.BagMembership.enumerate bag
  decidable_of_iff (∀ m ∈ members.allValues, p m.val)
    ⟨fun h m hm => h ⟨m, hm⟩ (members.complete ⟨m, hm⟩), fun h m _ => h m.val m.property⟩
