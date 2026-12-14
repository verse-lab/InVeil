/-! The two-server ZooKeeper instance uses unbounded list histories and queues.
The proposal log is an ordered finite set of proposal records. -/

namespace ZooKeeperExecution

open Zab TLA
open scoped ZooKeeper
set_option maxRecDepth 100000

abbrev server := Fin 2
abbrev serverSet := Bool × Bool
abbrev epoch := Fin 3

@[veil_decl] structure Txn where
  zxid : Zxid
  value : Int
  ackSid : serverSet
  epoch : Int

abbrev txn := Txn
abbrev txnSeq := List txn

@[veil_decl] structure Msg where
  mtype : MsgType
  mepoch : Int
  mzxid : Zxid
  mdata : Int
  mhistory : txnSeq

abbrev message := Msg
abbrev msgSeq := List message

@[veil_decl] structure Proposal where
  source : server
  epoch : Int
  zxid : Zxid
  data : Int

abbrev proposal := Proposal
abbrev proposalSet := OrdList proposal

abbrev makeTxn := Txn.mk
abbrev txnZxid := Txn.zxid
abbrev txnValue := Txn.value
abbrev txnAckSid := Txn.ackSid
abbrev txnEpoch := Txn.epoch

abbrev makeMessage := Msg.mk
abbrev messageType := Msg.mtype
abbrev messageEpoch := Msg.mepoch
abbrev messageZxid := Msg.mzxid
abbrev messageData := Msg.mdata
abbrev messageHistory := Msg.mhistory

abbrev makeProposal := Proposal.mk
abbrev proposalSource := Proposal.source
abbrev proposalEpoch := Proposal.epoch
abbrev proposalZxid := Proposal.zxid
abbrev proposalData := Proposal.data

abbrev MAXEPOCH : Int := 3
def nullServer : server := 0
def epochIdx (e : epoch) : Int := (e.val : Int) + 1


def emptySet : serverSet := (false, false)
def allServers : serverSet := (true, true)

def inSet (n : server) (s : serverSet) : Bool :=
  if n = 0 then s.1 else s.2

def setAdd (s : serverSet) (n : server) : serverSet :=
  if n = 0 then (true, s.2) else (s.1, true)

def setRemove (s : serverSet) (n : server) : serverSet :=
  if n = 0 then (false, s.2) else (s.1, false)

def cardSet (s : serverSet) : Int :=
  (if s.1 then 1 else 0) + (if s.2 then 1 else 0)

instance : TLA.FinSet server serverSet where
  mem := inSet
  empty := emptySet
  insert x s := setAdd s x
  remove x s := setRemove s x
  inter a b := (a.1 && b.1, a.2 && b.2)
  union a b := (a.1 || b.1, a.2 || b.2)
  diff a b := (a.1 && !b.1, a.2 && !b.2)
  card := cardSet

-- They satisfy `TLA.LawfulFinSet`, so the port's set assumptions hold here;
-- every law is decided over the two servers and four sets.
instance : TLA.LawfulFinSet server serverSet where
  ext := by decide
  mem_empty := by decide
  mem_insert := by decide
  mem_remove := by decide
  mem_inter := by decide
  mem_union := by decide
  mem_diff := by decide
  card_nonneg := by decide
  card_empty := by decide
  card_insert := by decide
  card_remove := by decide
  card_union := by decide
  card_diff := by decide
  card_le_of_subset := by decide



-- Zero-based, bounded search with a distinguished one-past-the-end result.
def firstWhere (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | n + 1 => if p 0 then 0 else 1 + firstWhere (fun k => p (k + 1)) n

theorem firstWhere_le (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    firstWhere p n ≤ n := by
  induction n generalizing p with
  | zero => simp [firstWhere]
  | succ n ih =>
    simp only [firstWhere]
    split
    · omega
    · have := ih (fun k => p (k + 1)); omega

theorem firstWhere_before (p : Nat → Prop) [DecidablePred p] (n j : Nat)
    (h : j < firstWhere p n) : ¬ p j := by
  induction n generalizing p j with
  | zero => simp [firstWhere] at h
  | succ n ih =>
    simp only [firstWhere] at h
    split at h
    · omega
    · rename_i hp
      cases j with
      | zero => exact hp
      | succ j => exact ih (fun k => p (k + 1)) j (by omega)

theorem firstWhere_hit (p : Nat → Prop) [DecidablePred p] (n : Nat)
    (h : firstWhere p n < n) : p (firstWhere p n) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    simp only [firstWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp
      simpa [hp, Nat.add_comm] using ih (fun k => p (k + 1)) (by omega)

-- Greatest positive matching index, or zero if none exists.
def lastWhere (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else lastWhere p n

theorem lastWhere_le (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    lastWhere p n ≤ n := by
  induction n with
  | zero => simp [lastWhere]
  | succ n ih => simp only [lastWhere]; split <;> omega

theorem lastWhere_member (p : Nat → Prop) [DecidablePred p] (n : Nat)
    (h : lastWhere p n ≠ 0) : p (lastWhere p n) := by
  induction n with
  | zero => simp [lastWhere] at h
  | succ n ih =>
    simp only [lastWhere] at *
    split at h
    · rename_i hp; simp [hp]
    · rename_i hp; simpa [hp] using ih h

theorem lastWhere_greatest (p : Nat → Prop) [DecidablePred p] (n k : Nat)
    (hk0 : 1 ≤ k) (hkn : k ≤ n) (hpk : p k) : k ≤ lastWhere p n := by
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

theorem seq_length_nonneg : ∀ (s : txnSeq), 0 ≤ TSeq.len s := LawfulTSeq.len_nonneg
theorem seq_empty_length : TSeq.len (TSeq.empty : txnSeq) = 0 := LawfulTSeq.len_empty
theorem seq_extensional : ∀ (s t : txnSeq), TSeq.len s = TSeq.len t →
    (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t := LawfulTSeq.ext
theorem seq_append_length : ∀ (s : txnSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1 :=
  LawfulTSeq.len_append
theorem seq_append_before : ∀ (s : txnSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
    TSeq.nth (TSeq.append s x) i = TSeq.nth s i := LawfulTSeq.nth_append_lt
theorem seq_append_last : ∀ (s : txnSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x :=
  LawfulTSeq.nth_append_last
theorem msg_length_nonneg : ∀ (s : msgSeq), 0 ≤ TSeq.len s := LawfulTSeq.len_nonneg
theorem msg_empty_length : TSeq.len (TSeq.empty : msgSeq) = 0 := LawfulTSeq.len_empty
theorem msg_extensional : ∀ (s t : msgSeq), TSeq.len s = TSeq.len t →
    (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t := LawfulTSeq.ext
theorem msg_append_length : ∀ (s : msgSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1 :=
  LawfulTSeq.len_append
theorem msg_append_before : ∀ (s : msgSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
    TSeq.nth (TSeq.append s x) i = TSeq.nth s i := LawfulTSeq.nth_append_lt
theorem msg_append_last : ∀ (s : msgSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x :=
  LawfulTSeq.nth_append_last
theorem msg_tail_length : ∀ (s : msgSeq), 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1 :=
  LawfulTSeq.len_tail
theorem msg_tail_entry : ∀ (s : msgSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
    TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1) :=
  fun s i h1 h2 => LawfulTSeq.nth_tail s i (by omega) h1 (by omega)
abbrev seqLen (s : txnSeq) : Int := TSeq.len s
abbrev seqAt (s : txnSeq) (i : Int) : txn := TSeq.nth s i

theorem len_eq (s : txnSeq) : seqLen s = (s.length : Int) := rfl

theorem seqAt_get (s : txnSeq) (i : Int) (h₁ : 1 ≤ i) (h₂ : i ≤ seqLen s) :
    TSeq.nth s i = s[(i - 1).toNat]'(by rw [len_eq] at h₂; omega) := by
  show listNth s i = _
  rw [listNth_of_pos _ h₁, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [len_eq] at h₂; omega), Option.getD_some]

def lastZxidOfHistory (s : txnSeq) : Zxid :=
  if seqLen s = 0 then noZxid else (seqAt s (seqLen s)).zxid

theorem last_zxid_of_history (s : txnSeq) :
    lastZxidOfHistory s = if seqLen s = 0 then noZxid else (seqAt s (seqLen s)).zxid := rfl

def seqUpdate (s : txnSeq) (i : Int) (x : txn) : txnSeq :=
  s.mapIdx (fun j old => if (j : Int) + 1 = i then x else old)
def seqInitAck (s : txnSeq) (n : server) : txnSeq :=
  s.map (fun old => { old with ackSid := FinSet.insert n FinSet.empty })
def seqAddAck (s : txnSeq) (b : Int) (n : server) : txnSeq :=
  s.mapIdx (fun j old => if (j : Int) + 1 ≤ b then { old with ackSid := FinSet.insert n old.ackSid } else old)

def seqContainsTxn (s : txnSeq) (z : Zxid) (v : Int) : Bool :=
  s.any fun t => decide (t.zxid = z ∧ t.value = v)

theorem seq_contains_txn (s : txnSeq) (z : Zxid) (v : Int) : seqContainsTxn s z v ↔
    ∃ i : Int, 1 ≤ i ∧ i ≤ seqLen s ∧ (seqAt s i).zxid = z ∧ (seqAt s i).value = v := by
  simp only [seqContainsTxn, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hz, hv⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    refine ⟨(j : Int) + 1, by omega, by simpa only [len_eq] using (show (j : Int) + 1 ≤ s.length by omega), ?_⟩
    simp only [seqAt]
    rw [seqAt_get s ((j : Int) + 1) (by omega) (by simpa only [len_eq] using (show (j : Int) + 1 ≤ s.length by omega))]
    have h : ((j : Int) + 1 - 1).toNat = j := by omega
    simpa only [h] using And.intro hz hv
  · rintro ⟨i, hi, hlen, hz, hv⟩
    simp only [seqAt] at hz hv
    rw [seqAt_get _ _ hi hlen] at hz hv
    exact ⟨_, List.getElem_mem _, hz, hv⟩

theorem seq_update_length (s : txnSeq) (i : Int) (x : txn) :
    seqLen (seqUpdate s i x) = seqLen s := by simp [seqUpdate]
theorem seq_update_entry (s : txnSeq) (i : Int) (x : txn) (j : Int)
    (h₁ : 1 ≤ j) (h₂ : j ≤ seqLen s) :
    seqAt (seqUpdate s i x) j = if i = j then x else seqAt s j := by
  have hj : (j - 1).toNat < s.length := by simp at h₂; omega
  have he : ((j - 1).toNat : Int) + 1 = j := by omega
  simp only [seqAt]
  rw [seqAt_get _ j h₁ (by simpa only [← seq_update_length s i x] using h₂)]
  rw [seqAt_get s j h₁ h₂]
  simp only [seqUpdate, List.getElem_mapIdx, he]
  by_cases h : i = j
  · subst i; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [ite_eq_right h, ite_eq_right h']

theorem seq_init_ack_length (s : txnSeq) (n : server) :
    seqLen (seqInitAck s n) = seqLen s := by simp [seqInitAck]
theorem seq_init_ack_entry (s : txnSeq) (n : server) (i : Int)
    (h₁ : 1 ≤ i) (h₂ : i ≤ seqLen s) :
    seqAt (seqInitAck s n) i = { seqAt s i with ackSid := FinSet.insert n FinSet.empty } := by
  simp only [seqAt]
  rw [seqAt_get _ i h₁ (by simpa only [← seq_init_ack_length s n] using h₂)]
  rw [seqAt_get s i h₁ h₂]
  simp [seqInitAck]

theorem seq_add_ack_length (s : txnSeq) (b : Int) (n : server) :
    seqLen (seqAddAck s b n) = seqLen s := by simp [seqAddAck]
theorem seq_add_ack_entry (s : txnSeq) (b : Int) (n : server) (i : Int)
    (h₁ : 1 ≤ i) (h₂ : i ≤ seqLen s) :
    seqAt (seqAddAck s b n) i =
      if i ≤ b then { seqAt s i with ackSid := FinSet.insert n (seqAt s i).ackSid } else seqAt s i := by
  have he : ((i.toNat - 1 : Nat) : Int) + 1 = i := by omega
  simp only [seqAt]
  rw [seqAt_get _ i h₁ (by simpa only [← seq_add_ack_length s b n] using h₂)]
  rw [seqAt_get s i h₁ h₂]
  simp [seqAddAck, he]

private def matchingIndices (s : txnSeq) (z : Zxid) : List Int :=
  ((List.range s.length).map (fun i : Nat => (i : Int) + 1)).filter
    (fun i => zxidEqual (seqAt s i).zxid z)

private theorem matchingIndices_mem (s : txnSeq) (z : Zxid) (i : Int) :
    i ∈ matchingIndices s z ↔ 1 ≤ i ∧ i ≤ seqLen s ∧ zxidEqual (seqAt s i).zxid z := by
  simp only [matchingIndices, List.mem_filter, List.mem_map, List.mem_range, len_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hz⟩
    exact ⟨by omega, by omega, hz⟩
  · rintro ⟨lo, hi, hz⟩
    exact ⟨⟨(i - 1).toNat, by omega, by omega⟩, hz⟩

private theorem matchingIndices_nodup (s : txnSeq) (z : Zxid) : (matchingIndices s z).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map
  · intro a b h
    change (a : Int) + 1 = (b : Int) + 1 at h
    omega
  · exact List.nodup_range

def zxidToIndex (s : txnSeq) (z : Zxid) : Int :=
  if zxidEqual z noZxid then 0
  else match matchingIndices s z with
    | [] => seqLen s + 1
    | [i] => i
    | _ => -1

theorem zxid_index_zero (s : txnSeq) (z : Zxid) (h : zxidEqual z noZxid) :
    zxidToIndex s z = 0 := by simp [zxidToIndex, h]
theorem zxid_index_absent (s : txnSeq) (z : Zxid) (h : ¬ zxidEqual z noZxid)
    (none : ∀ i : Int, 1 ≤ i → i ≤ seqLen s → ¬ zxidEqual (seqAt s i).zxid z) :
    zxidToIndex s z = seqLen s + 1 := by
  have empty : matchingIndices s z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨lo, le, eq⟩ := (matchingIndices_mem s z i).1 hi
    exact none i lo le eq
  simp [zxidToIndex, h, empty]
theorem zxid_index_unique (s : txnSeq) (z : Zxid) (i : Int) (h : ¬ zxidEqual z noZxid)
    (lo : 1 ≤ i) (hi : i ≤ seqLen s) (same : zxidEqual (seqAt s i).zxid z)
    (unique : ∀ j : Int, 1 ≤ j → j ≤ seqLen s → zxidEqual (seqAt s j).zxid z → j = i) :
    zxidToIndex s z = i := by
  have mem := (matchingIndices_mem s z i).2 ⟨lo, hi, same⟩
  have all (j : Int) (hj : j ∈ matchingIndices s z) : j = i := by
    obtain ⟨a, b, c⟩ := (matchingIndices_mem s z j).1 hj
    exact unique j a b c
  have single : matchingIndices s z = [i] := by
    have nd := matchingIndices_nodup s z
    cases eq : matchingIndices s z with
    | nil => simp [eq] at mem
    | cons a rest =>
      have ea := all a (by simp [eq])
      subst a
      cases rest with
      | nil => rfl
      | cons b bs =>
        have eb := all b (by simp [eq])
        subst b
        simp [eq] at nd
  simp [zxidToIndex, h, single]
theorem zxid_index_multiple (s : txnSeq) (z : Zxid) (i j : Int) (h : ¬ zxidEqual z noZxid)
    (lo : 1 ≤ i) (hi : i ≤ seqLen s) (lo' : 1 ≤ j) (hi' : j ≤ seqLen s) (ne : i ≠ j)
    (same : zxidEqual (seqAt s i).zxid z) (same' : zxidEqual (seqAt s j).zxid z) :
    zxidToIndex s z = -1 := by
  have mem := (matchingIndices_mem s z i).2 ⟨lo, hi, same⟩
  have mem' := (matchingIndices_mem s z j).2 ⟨lo', hi', same'⟩
  cases eq : matchingIndices s z with
  | nil => simp [eq] at mem
  | cons a rest =>
    cases rest with
    | nil => simp [eq] at mem mem'; exact (ne (mem.trans mem'.symm)).elim
    | cons b bs => simp [zxidToIndex, h, eq]

def afterBoundary (s : txnSeq) (z : Zxid) (k : Nat) : Prop :=
  zxidCompare (seqAt s ((k : Int) + 1)).zxid z
instance (s : txnSeq) (z : Zxid) : DecidablePred (afterBoundary s z) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
def acksidBoundary (s : txnSeq) (z : Zxid) : Int := firstWhere (afterBoundary s z) s.length

theorem acksid_boundary_range (s : txnSeq) (z : Zxid) :
    0 ≤ acksidBoundary s z ∧ acksidBoundary s z ≤ seqLen s := by
  have h := firstWhere_le (afterBoundary s z) s.length
  simp only [acksidBoundary, len_eq]; omega

theorem acksid_boundary_before (s : txnSeq) (z : Zxid) (i : Int)
    (h1 : 1 ≤ i) (h2 : i ≤ acksidBoundary s z) : ¬ zxidCompare (seqAt s i).zxid z := by
  have hc : ((i - 1).toNat : Int) + 1 = i := by omega
  have h := firstWhere_before (afterBoundary s z) s.length (i - 1).toNat
    (by unfold acksidBoundary at h2; omega)
  simpa only [afterBoundary, hc] using h

theorem acksid_boundary_after (s : txnSeq) (z : Zxid) (h : acksidBoundary s z < seqLen s) :
    zxidCompare (seqAt s (acksidBoundary s z + 1)).zxid z := by
  have hf := firstWhere_hit (afterBoundary s z) s.length
    (by unfold acksidBoundary at h; rw [len_eq] at h; omega)
  exact hf

def ackAt (s : txnSeq) (n : server) (k : Nat) : Prop := FinSet.mem n (seqAt s k).ackSid
instance (s : txnSeq) (n : server) : DecidablePred (ackAt s n) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
def lastAckIndexFromFollower (s : txnSeq) (n : server) : Int :=
  let k := lastWhere (ackAt s n) s.length
  if k = 0 then -1 else k

theorem last_ack_member (s : txnSeq) (n : server) (h : lastAckIndexFromFollower s n ≠ -1) :
    1 ≤ lastAckIndexFromFollower s n ∧ lastAckIndexFromFollower s n ≤ seqLen s ∧
      FinSet.mem n (seqAt s (lastAckIndexFromFollower s n)).ackSid := by
  have hn : lastWhere (ackAt s n) s.length ≠ 0 := by
    intro hz; exact h (by simp [lastAckIndexFromFollower, hz])
  have hr := lastWhere_le (ackAt s n) s.length
  have hm := lastWhere_member (ackAt s n) s.length hn
  simp only [lastAckIndexFromFollower, ite_eq_right hn, len_eq]
  exact ⟨by omega, by omega, hm⟩

theorem last_ack_greatest (s : txnSeq) (n : server) (i : Int) (h1 : 1 ≤ i)
    (h2 : i ≤ seqLen s) (hm : FinSet.mem n (seqAt s i).ackSid) : i ≤ lastAckIndexFromFollower s n := by
  have hc : (i.toNat : Int) = i := by omega
  have hi := lastWhere_greatest (ackAt s n) s.length i.toNat (by omega)
    (by rw [len_eq] at h2; omega)
    (by simpa only [ackAt, hc] using hm)
  have hn : lastWhere (ackAt s n) s.length ≠ 0 := by omega
  simp only [lastAckIndexFromFollower, ite_eq_right hn]
  omega

theorem last_ack_absent (s : txnSeq) (n : server) :
    lastAckIndexFromFollower s n = -1 ↔
      ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ seqLen s ∧ FinSet.mem n (seqAt s i).ackSid := by
  constructor
  · intro h ⟨i,h1,h2,hm⟩
    have hg := last_ack_greatest s n i h1 h2 hm; omega
  · intro h
    by_cases hn : lastAckIndexFromFollower s n = -1
    · exact hn
    · exact False.elim (h ⟨_,last_ack_member s n hn⟩)

-- Integer-boundary regressions: empty input keeps ZxidToIndex's special
-- zero sentinel, while a nonzero zxid returns Len + 1.

def countIndex (s : serverSet) (n : server) : Int := if n = 1 ∧ inSet 0 s then 1 else 0
def countAt (s : serverSet) (i : Int) : server := if inSet 0 s ∧ i = 0 then 0 else 1

theorem maxEpochNat : MAXEPOCH ≥ 1 := by decide
theorem emptySetDef : ∀ n : server, ¬ FinSet.mem n (FinSet.empty : serverSet) := LawfulFinSet.mem_empty
theorem allServersDef : ∀ n : server, FinSet.mem n allServers := by decide
theorem setAddDef : ∀ (s : serverSet) (n x : server), FinSet.mem x (FinSet.insert n s) ↔ x = n ∨ FinSet.mem x s :=
  fun s n x => LawfulFinSet.mem_insert x n s
theorem setRemoveDef : ∀ (s : serverSet) (n x : server), FinSet.mem x (FinSet.remove n s) ↔ x ≠ n ∧ FinSet.mem x s :=
  fun s n x => LawfulFinSet.mem_remove x n s
theorem epochIdxRange : ∀ e : epoch, 1 ≤ epochIdx e ∧ epochIdx e ≤ MAXEPOCH := by decide
theorem epochIdxInjective (e f : epoch) (h : epochIdx e = epochIdx f) : e = f := by
  apply Fin.ext
  unfold epochIdx at h
  omega
theorem epochIdxOnto (i : Int) (lo : 1 ≤ i) (hi : i ≤ MAXEPOCH) : ∃ e : epoch, epochIdx e = i := by
  exact ⟨⟨(i - 1).toNat, by change i ≤ 3 at hi; omega⟩, by simp [epochIdx]; omega⟩
theorem set_extensional : ∀ (a b : serverSet), (∀ x : server, FinSet.mem x a = FinSet.mem x b) → a = b :=
  LawfulFinSet.ext
theorem card_empty : FinSet.card (FinSet.empty : serverSet) = 0 := LawfulFinSet.card_empty (α := server)
theorem card_nonneg : ∀ s : serverSet, 0 ≤ FinSet.card s := LawfulFinSet.card_nonneg (α := server)

theorem count_index_range : ∀ (s : serverSet) (n : server), FinSet.mem n s →
    0 ≤ countIndex s n ∧ countIndex s n < FinSet.card s := by decide
theorem count_index_inverse : ∀ (s : serverSet) (n : server), FinSet.mem n s →
    countAt s (countIndex s n) = n := by decide
theorem count_index_onto (s : serverSet) (i : Int) (lo : 0 ≤ i) (hi : i < FinSet.card s) :
    FinSet.mem (countAt s i) s ∧ countIndex s (countAt s i) = i := by
  have bound : FinSet.card s ≤ 2 := (by decide : ∀ s : serverSet, FinSet.card s ≤ 2) s
  have casesI : i = 0 ∨ i = 1 := by omega
  rcases casesI with rfl | rfl
  · exact (by decide : ∀ s : serverSet, 0 < FinSet.card s →
      FinSet.mem (countAt s 0) s ∧ countIndex s (countAt s 0) = 0) s hi
  · exact (by decide : ∀ s : serverSet, 1 < FinSet.card s →
      FinSet.mem (countAt s 1) s ∧ countIndex s (countAt s 1) = 1) s hi

abbrev summarySet := Finset (server × Int × Zxid)

-- The row's individual values are already hashed as part of the acknowledgement state.
instance : Hashable summarySet where
  hash s := hash s.card

def summaryMem (s : summarySet) (n : server) (e : Int) (z : Zxid) : Bool :=
  decide ((n, e, z) ∈ s)
def summaryEmpty : summarySet := ∅
def summaryInsert (s : summarySet) (n : server) (e : Int) (z : Zxid) : summarySet :=
  insert (n, e, z) s
def summaryUpsert (s : summarySet) (n : server) (e : Int) (z : Zxid) : summarySet :=
  insert (n, e, z) (s.filter fun r => r.1 ≠ n)

def summaryMaxima (s : summarySet) : summarySet :=
  s.filter fun r => ∀ other ∈ s, other.1 ≠ r.1 →
    moreRecentOrEqual r.2.1 r.2.2 other.2.1 other.2.2

theorem summary_upsert (s : summarySet) (n : server) (e : Int) (z : Zxid)
    (n' : server) (e' : Int) (z' : Zxid) :
    summaryMem (summaryUpsert s n e z) n' e' z' ↔
      (n' = n ∧ e' = e ∧ z' = z) ∨ (n' ≠ n ∧ summaryMem s n' e' z') := by
  simp [summaryMem, summaryUpsert, and_comm]

theorem summary_maxima (s : summarySet) (n : server) (e : Int) (z : Zxid) :
    summaryMem (summaryMaxima s) n e z ↔ summaryMem s n e z ∧
      (∀ n' e' z', summaryMem s n' e' z' → n' ≠ n → moreRecentOrEqual e z e' z') := by
  simp only [summaryMem, decide_eq_true_eq, summaryMaxima, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i j k hmem hne
    exact h (i, j, k) hmem hne
  · rintro h ⟨i, j, k⟩ hmem hne
    exact h i j k hmem hne

def hasSummarySid (s : summarySet) (n : server) : Bool :=
  decide ((s.filter (fun r => r.1 = n)).Nonempty)

def chooseSummarySid (s : summarySet) : server :=
  if hasSummarySid s 0 then 0 else 1

theorem hasSummarySid_iff (s : summarySet) (n : server) :
    hasSummarySid s n ↔ ∃ e z, summaryMem s n e z := by
  simp only [hasSummarySid, decide_eq_true_eq, Finset.Nonempty, Finset.mem_filter, summaryMem]
  constructor
  · rintro ⟨⟨i, e, z⟩, hmem, rfl⟩
    exact ⟨e, z, hmem⟩
  · rintro ⟨e, z, hmem⟩
    exact ⟨(n, e, z), hmem, rfl⟩

theorem summary_extensional (a b : summarySet)
    (h : ∀ n e z, summaryMem a n e z ↔ summaryMem b n e z) : a = b := by
  ext ⟨n, e, z⟩
  simpa [summaryMem] using h n e z
theorem summary_empty (n : server) (e : Int) (z : Zxid) : ¬ summaryMem summaryEmpty n e z := by
  simp [summaryMem, summaryEmpty]
theorem summary_insert (s : summarySet) (n : server) (e : Int) (z : Zxid) (n' : server)
    (e' : Int) (z' : Zxid) :
    summaryMem (summaryInsert s n e z) n' e' z' ↔ (n' = n ∧ e' = e ∧ z' = z) ∨ summaryMem s n' e' z' := by
  simp [summaryMem, summaryInsert]
private theorem server_cases (n : server) : n = 0 ∨ n = 1 := by
  have bound := n.isLt
  have value : n.val = 0 ∨ n.val = 1 := by omega
  rcases value with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem choose_summary (s : summarySet) (h : ∃ n e z, summaryMem s n e z) :
    ∃ e z, summaryMem s (chooseSummarySid s) e z := by
  by_cases hasZero : hasSummarySid s 0
  · simpa [chooseSummarySid, hasZero] using (hasSummarySid_iff s 0).1 hasZero
  · obtain ⟨n, e, z, hmem⟩ := h
    rcases server_cases n with rfl | rfl
    · exact (hasZero ((hasSummarySid_iff s 0).2 ⟨e, z, hmem⟩)).elim
    · exact ⟨e, z, by simpa only [chooseSummarySid, ite_eq_right hasZero] using hmem⟩

instance : TLA.FinSet proposal proposalSet := TLA.FinSet.ofLawfulTSet

theorem proposal_log_insert (s : proposalSet) (p q : proposal) :
    FinSet.mem p (FinSet.insert q s) ↔ p = q ∨ FinSet.mem p s :=
  TLA.FinSet.ofLawfulTSet_lawful.mem_insert _ _ _

private theorem mem_proposals (l : List proposal) (p : proposal) :
    FinSet.mem p (OrdList.ofList l) ↔ p ∈ l := by
  change TSet.contains p (OrdList.ofList l) = true ↔ p ∈ l
  exact (TSet.toList_contains_iff p (OrdList.ofList l)).trans ((OrdList.ofList.inner_spec l).2 p)

def bootstrapProposalLog : proposalSet :=
  OrdList.ofList ((List.finRange 2).map fun i => makeProposal i 0 bootstrapZxid 0)

theorem bootstrap_proposal_log (p : proposal) : FinSet.mem p bootstrapProposalLog ↔
    p.epoch = 0 ∧ p.zxid = bootstrapZxid ∧ p.data = 0 := by
  rw [bootstrapProposalLog, mem_proposals]
  rcases p with ⟨i, e, z, v⟩
  simp [eq_comm]

def appendTxnProposals (s : proposalSet) (i : server) (e : Int) (h : txnSeq) : proposalSet :=
  TSet.union s (OrdList.ofList (h.map fun t => makeProposal i e t.zxid t.value))

theorem append_txn_proposals (s : proposalSet) (i : server) (e : Int) (h : txnSeq) (p : proposal) :
    FinSet.mem p (appendTxnProposals s i e h) ↔
      FinSet.mem p s ∨ (p.source = i ∧ p.epoch = e ∧ seqContainsTxn h p.zxid p.data) := by
  change TSet.contains p (TSet.union s (OrdList.ofList (h.map fun t =>
      makeProposal i e t.zxid t.value))) = true ↔ _
  rw [TSet.contains_union, Bool.or_eq_true]
  change (FinSet.mem p s ∨ FinSet.mem p (OrdList.ofList (h.map fun t =>
      makeProposal i e t.zxid t.value))) ↔ _
  rw [mem_proposals]
  simp only [List.mem_map, seqContainsTxn, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, t, ht, rfl, rfl⟩
  · rintro (h | ⟨hs, he, t, ht, hz, hv⟩)
    · exact Or.inl h
    · refine Or.inr ⟨t, ht, ?_⟩
      cases p
      simp only [makeProposal, Proposal.mk.injEq]
      exact ⟨hs.symm, he.symm, hz, hv⟩

abbrev ConfiguredTheory := Theory server serverSet epoch txn message txnSeq msgSeq proposal proposalSet summarySet ServerState_IndT ZabState_IndT

abbrev configuredSorts : Instantiation where
  server := ZooKeeperExecution.server
  serverSet := ZooKeeperExecution.serverSet
  epoch := ZooKeeperExecution.epoch
  txn := ZooKeeperExecution.txn
  message := ZooKeeperExecution.message
  txnSeq := ZooKeeperExecution.txnSeq
  msgSeq := ZooKeeperExecution.msgSeq
  proposal := ZooKeeperExecution.proposal
  proposalSet := ZooKeeperExecution.proposalSet
  summarySet := ZooKeeperExecution.summarySet

def configuredTheory : ConfiguredTheory where
  makeTxn := ZooKeeperExecution.makeTxn
  txnZxid := ZooKeeperExecution.txnZxid
  txnValue := ZooKeeperExecution.txnValue
  txnAckSid := ZooKeeperExecution.txnAckSid
  txnEpoch := ZooKeeperExecution.txnEpoch
  makeMessage := ZooKeeperExecution.makeMessage
  messageType := ZooKeeperExecution.messageType
  messageEpoch := ZooKeeperExecution.messageEpoch
  messageZxid := ZooKeeperExecution.messageZxid
  messageData := ZooKeeperExecution.messageData
  messageHistory := ZooKeeperExecution.messageHistory
  makeProposal := ZooKeeperExecution.makeProposal
  proposalSource := ZooKeeperExecution.proposalSource
  proposalEpoch := ZooKeeperExecution.proposalEpoch
  proposalZxid := ZooKeeperExecution.proposalZxid
  proposalData := ZooKeeperExecution.proposalData
  bootstrapProposalLog := ZooKeeperExecution.bootstrapProposalLog
  appendTxnProposals := ZooKeeperExecution.appendTxnProposals
  MAXEPOCH := ZooKeeperExecution.MAXEPOCH
  RequestValue := 0
  allServers := ZooKeeperExecution.allServers
  nullServer := ZooKeeperExecution.nullServer
  epochIdx := ZooKeeperExecution.epochIdx
  lastZxidOfHistory := ZooKeeperExecution.lastZxidOfHistory
  seqUpdate := ZooKeeperExecution.seqUpdate
  seqInitAck := ZooKeeperExecution.seqInitAck
  seqAddAck := ZooKeeperExecution.seqAddAck
  seqContainsTxn := ZooKeeperExecution.seqContainsTxn
  zxidToIndex := ZooKeeperExecution.zxidToIndex
  acksidBoundary := ZooKeeperExecution.acksidBoundary
  lastAckIndexFromFollower := ZooKeeperExecution.lastAckIndexFromFollower
  countIndex := ZooKeeperExecution.countIndex
  countAt := ZooKeeperExecution.countAt
  summaryMem := ZooKeeperExecution.summaryMem
  summaryEmpty := ZooKeeperExecution.summaryEmpty
  summaryInsert := ZooKeeperExecution.summaryInsert
  summaryUpsert := ZooKeeperExecution.summaryUpsert
  summaryMaxima := ZooKeeperExecution.summaryMaxima
  chooseSummarySid := ZooKeeperExecution.chooseSummarySid

theorem configuredAssumptions (requestValue : Int) :
    ZooKeeper.Assumptions (ρ := ConfiguredTheory) server serverSet epoch txn message txnSeq msgSeq proposal proposalSet summarySet ServerState_IndT ZabState_IndT
      { configuredTheory with RequestValue := requestValue } :=
  ⟨(fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩),
   (by intro r; cases r; rfl),
   (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩),
   (by intro r; cases r; rfl),
   (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩),
   (by intro r; cases r; rfl),
   maxEpochNat,
   emptySetDef,
   allServersDef,
   setAddDef,
   setRemoveDef,
   epochIdxRange,
   epochIdxInjective,
   epochIdxOnto,
   set_extensional,
   seq_length_nonneg,
   seq_empty_length,
   seq_extensional,
   seq_append_length,
   seq_append_before,
   seq_append_last,
   seq_update_length,
   seq_update_entry,
   seq_init_ack_length,
   seq_init_ack_entry,
   seq_add_ack_length,
   seq_add_ack_entry,
   seq_contains_txn,
   zxid_index_zero,
   zxid_index_absent,
   zxid_index_unique,
   zxid_index_multiple,
   acksid_boundary_range,
   acksid_boundary_before,
   acksid_boundary_after,
   last_ack_absent,
   last_ack_member,
   last_ack_greatest,
   msg_length_nonneg,
   msg_empty_length,
   msg_extensional,
   msg_append_length,
   msg_append_before,
   msg_append_last,
   msg_tail_length,
   msg_tail_entry,
   card_empty,
   card_nonneg,
   count_index_range,
   count_index_inverse,
   count_index_onto,
   summary_extensional,
   summary_empty,
   summary_insert,
   summary_upsert,
   summary_maxima,
   choose_summary,
   bootstrap_proposal_log,
   proposal_log_insert,
   append_txn_proposals,
   last_zxid_of_history⟩

end ZooKeeperExecution

open scoped ZooKeeperExecution

instance (requestValue : Int) : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ZooKeeperExecution.ConfiguredTheory)
      ZooKeeperExecution.server ZooKeeperExecution.serverSet ZooKeeperExecution.epoch
      ZooKeeperExecution.txn ZooKeeperExecution.message ZooKeeperExecution.txnSeq ZooKeeperExecution.msgSeq
      ZooKeeperExecution.proposal ZooKeeperExecution.proposalSet ZooKeeperExecution.summarySet
      ServerState_IndT ZabState_IndT
      { ZooKeeperExecution.configuredTheory with RequestValue := requestValue }) :=
  ⟨ZooKeeperExecution.configuredAssumptions requestValue⟩

/-- `\A x \in 1..n : P(x)`. -/
instance (priority := high) zabDecIntRange (n : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ x : Int, (1 ≤ x ∧ x ≤ n) → P x) :=
  decidable_of_iff ((List.range n.toNat).all fun k => decide (P ((k : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x hx
      have := h (x - 1).toNat (by omega)
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega] at this
    · intro h k hk
      exact h _ ⟨by omega, by omega⟩)

/-- `PrefixConsistency`: `\A x \in 1..Minimum({a, b}) : P(x)`. -/
instance (priority := high) zabDecIntRangeMin (a b : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ x : Int, (1 ≤ x ∧ x ≤ a ∧ x ≤ b) → P x) :=
  decidable_of_iff ((List.range a.toNat).all fun k => decide ((k : Int) + 1 ≤ b → P ((k : Int) + 1)))
    (by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h x hx
        have := h (x - 1).toNat (by omega)
        rw [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega] at this
        exact this hx.2.2
      · intro h k hk hb
        exact h _ ⟨by omega, by omega, hb⟩)

/-- `\E x \in 1..n : P(x)`. -/
instance (priority := high) zabDecIntRangeExists (n : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ x : Int, 1 ≤ x ∧ x ≤ n ∧ P x) :=
  decidable_of_iff ((List.range n.toNat).any fun k => decide (P ((k : Int) + 1))) (by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hp⟩
      exact ⟨(k : Int) + 1, by omega, by omega, hp⟩
    · rintro ⟨x, h1, h2, hp⟩
      refine ⟨(x - 1).toNat, by omega, ?_⟩
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega])

/-- `Agreement`, `GlobalPrimaryOrder`: `\A x \in 1..a, y \in 1..b : P(x, y)`. -/
instance (priority := high) zabDecIntRange2 (a b : Int) (P : Int → Int → Prop)
    [∀ x y, Decidable (P x y)] :
    Decidable (∀ x y : Int, (1 ≤ x ∧ x ≤ a ∧ 1 ≤ y ∧ y ≤ b) → P x y) :=
  decidable_of_iff ((List.range a.toNat).all fun k => (List.range b.toNat).all fun l =>
      decide (P ((k : Int) + 1) ((l : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x y hxy
      have := h (x - 1).toNat (by omega) (y - 1).toNat (by omega)
      rwa [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega,
        show (((y - 1).toNat : Nat) : Int) + 1 = y by omega] at this
    · intro h k hk l hl
      exact h _ _ ⟨by omega, by omega, by omega, by omega⟩)

/-- `TotalOrder`: `\A x \in 1..m : \A y \in (x + 1)..n : P(x, y)`. -/
instance (priority := high) zabDecIntRangeTri (m n : Int) (P : Int → Int → Prop)
    [∀ x y, Decidable (P x y)] :
    Decidable (∀ x y : Int, (1 ≤ x ∧ x ≤ m ∧ x + 1 ≤ y ∧ y ≤ n) → P x y) :=
  decidable_of_iff ((List.range m.toNat).all fun k => (List.range n.toNat).all fun l =>
      decide ((k : Int) + 1 + 1 ≤ (l : Int) + 1 → P ((k : Int) + 1) ((l : Int) + 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h x y hxy
      have := h (x - 1).toNat (by omega) (y - 1).toNat (by omega)
      rw [show (((x - 1).toNat : Nat) : Int) + 1 = x by omega,
        show (((y - 1).toNat : Nat) : Int) + 1 = y by omega] at this
      exact this hxy.2.2.1
    · intro h k hk l hl hkl
      exact h _ _ ⟨by omega, by omega, hkl, by omega⟩)

instance (s : ZooKeeperExecution.proposalSet) (P : ZooKeeperExecution.proposal → Prop)
    [DecidablePred P] : Decidable (∃ p, TLA.FinSet.mem p s ∧ P p) :=
  decidable_of_iff (∃ p ∈ TSet.toList (α := ZooKeeperExecution.proposal) s, P p) (by
    change _ ↔ ∃ p, TSet.contains p s = true ∧ P p
    simp only [TSet.toList_contains_iff])

instance (s : ZooKeeperExecution.proposalSet) (P : ZooKeeperExecution.proposal → Prop)
    [DecidablePred P] : Decidable (∀ p, TLA.FinSet.mem p s → P p) :=
  decidable_of_iff (∀ p ∈ TSet.toList (α := ZooKeeperExecution.proposal) s, P p) (by
    change _ ↔ ∀ p, TSet.contains p s = true → P p
    simp only [TSet.toList_contains_iff])
