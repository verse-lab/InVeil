import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Original
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».V1
import VeilChain.Audit
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option linter.unusedVariables false
open Classical Veil

namespace Step_1

@[chain_leaf]
theorem «assumptions».quorum_mono
    (server : Type)
    [inst : Inhabited server]
    (serverSet : Type)
    [inst_1 : Inhabited serverSet]
    (epoch : Type)
    [inst_2 : Inhabited epoch]
    (txn : Type)
    [inst_3 : Inhabited txn]
    (message : Type)
    [inst_4 : Inhabited message]
    (txnSeq : Type)
    [inst_5 : Inhabited txnSeq]
    (msgSeq : Type)
    [inst_6 : Inhabited msgSeq]
    (proposal : Type)
    [inst_7 : Inhabited proposal]
    (proposalSet : Type)
    [inst_8 : Inhabited proposalSet]
    (summarySet : Type)
    [inst_9 : Inhabited summarySet]
    (ServerState : Type)
    [inst_10 : Inhabited ServerState]
    (ZabState : Type)
    [inst_11 : Inhabited ZabState]
    [ServerState_Enum : ZooKeeper_v0.ServerState_EnumClass ServerState]
    [ZabState_Enum : ZooKeeper_v0.ZabState_EnumClass ZabState]
    [ps : TLA.FinSet proposal proposalSet]
    [ss : TLA.FinSet server serverSet]
    [tq : TLA.TSeq txn txnSeq]
    [mq : TLA.TSeq message msgSeq]
    (makeTxn : Zab.Zxid → ℤ → serverSet → ℤ → txn)
    (txnZxid : txn → Zab.Zxid)
    (txnValue : txn → ℤ)
    (txnAckSid : txn → serverSet)
    (txnEpoch : txn → ℤ)
    (makeProposal : server → ℤ → Zab.Zxid → ℤ → proposal)
    (proposalSource : proposal → server)
    (proposalEpoch : proposal → ℤ)
    (proposalZxid : proposal → Zab.Zxid)
    (proposalData : proposal → ℤ)
    (bootstrapProposalLog : proposalSet)
    (appendTxnProposals : proposalSet → server → ℤ → txnSeq → proposalSet)
    (allServers : serverSet)
    (seqAddAck : txnSeq → ℤ → server → txnSeq)
    (seqContainsTxn : txnSeq → Zab.Zxid → ℤ → Bool)
    (lastAckIndexFromFollower : txnSeq → server → ℤ)
    (countIndex : serverSet → server → ℤ)
    (countAt : serverSet → ℤ → server)
    (hguard0 : ∀ (x0 : Zab.Zxid) (x1 : ℤ) (x2 : serverSet) (x3 : ℤ), txnZxid (makeTxn x0 x1 x2 x3) = x0 ∧
      txnValue (makeTxn x0 x1 x2 x3) = x1 ∧ txnAckSid (makeTxn x0 x1 x2 x3) = x2 ∧ txnEpoch (makeTxn x0 x1 x2
      x3) = x3)
    (hguard1 : ∀ (r : txn), makeTxn (txnZxid r) (txnValue r) (txnAckSid r) (txnEpoch r) = r)
    (hguard4 : ∀ (x0 : server) (x1 : ℤ) (x2 : Zab.Zxid) (x3 : ℤ), proposalSource (makeProposal x0 x1 x2 x3) =
      x0 ∧ proposalEpoch (makeProposal x0 x1 x2 x3) = x1 ∧ proposalZxid (makeProposal x0 x1 x2 x3) = x2 ∧
      proposalData (makeProposal x0 x1 x2 x3) = x3)
    (hguard5 : ∀ (r : proposal), makeProposal (proposalSource r) (proposalEpoch r) (proposalZxid r)
      (proposalData r) = r)
    (hguard7 : ∀ (N : server), ¬TLA.FinSet.mem (κ := serverSet) N TLA.FinSet.empty = Bool.true)
    (hguard8 : ∀ (N : server), TLA.FinSet.mem N allServers = Bool.true)
    (hguard9 : ∀ (S : serverSet) (X N : server), TLA.FinSet.mem N (TLA.FinSet.insert X S) = Bool.true ↔ N = X
      ∨ TLA.FinSet.mem N S = Bool.true)
    (hguard10 : ∀ (S : serverSet) (X N : server), TLA.FinSet.mem N (TLA.FinSet.remove X S) = Bool.true ↔ N ≠ X
      ∧ TLA.FinSet.mem N S = Bool.true)
    (hguard14 : ∀ (a b : serverSet), (∀ (x : server), TLA.FinSet.mem x a = TLA.FinSet.mem x b) → a = b)
    (hguard27 : ∀ (s : txnSeq) (z : Zab.Zxid) (v : ℤ), seqContainsTxn s z v = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤
      TLA.TSeq.len s ∧ txnZxid (TLA.TSeq.nth s i) = z ∧ txnValue (TLA.TSeq.nth s i) = v)
    (hguard35 : ∀ (s : txnSeq) (n : server), lastAckIndexFromFollower s n = -1 ↔ ¬∃ i, 1 ≤ i ∧ i ≤
      TLA.TSeq.len s ∧ TLA.FinSet.mem n (txnAckSid (TLA.TSeq.nth s i)) = Bool.true)
    (hguard36 : ∀ (s : txnSeq) (n : server), lastAckIndexFromFollower s n ≠ -1 → 1 ≤ lastAckIndexFromFollower
      s n ∧ lastAckIndexFromFollower s n ≤ TLA.TSeq.len s ∧ TLA.FinSet.mem n (txnAckSid (TLA.TSeq.nth s
      (lastAckIndexFromFollower s n))) = Bool.true)
    (hguard37 : ∀ (s : txnSeq) (n : server) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.FinSet.mem n (txnAckSid
      (TLA.TSeq.nth s i)) = Bool.true → i ≤ lastAckIndexFromFollower s n)
    (hguard46 : TLA.FinSet.card (κ := serverSet) TLA.FinSet.empty = 0)
    (hguard47 : ∀ (s : serverSet), 0 ≤ TLA.FinSet.card s)
    (hguard48 : ∀ (s : serverSet) (n : server), TLA.FinSet.mem n s = Bool.true → 0 ≤ countIndex s n ∧
      countIndex s n < TLA.FinSet.card s)
    (hguard49 : ∀ (s : serverSet) (n : server), TLA.FinSet.mem n s = Bool.true → countAt s (countIndex s n) =
      n)
    (hguard50 : ∀ (s : serverSet) (i : ℤ), 0 ≤ i → i < TLA.FinSet.card s → TLA.FinSet.mem (countAt s i) s =
      Bool.true ∧ countIndex s (countAt s i) = i)
    (hguard57 : ∀ (p : proposal), TLA.FinSet.mem p bootstrapProposalLog = Bool.true ↔ proposalEpoch p = 0 ∧
      proposalZxid p = Zab.bootstrapZxid ∧ proposalData p = 0)
    (hguard58 : ∀ (s : proposalSet) (p q : proposal), TLA.FinSet.mem p (TLA.FinSet.insert q s) = Bool.true ↔ p
      = q ∨ TLA.FinSet.mem p s = Bool.true)
    (hguard59 : ∀ (s : proposalSet) (i : server) (e : ℤ) (h : txnSeq) (p : proposal), TLA.FinSet.mem p
      (appendTxnProposals s i e h) = Bool.true ↔ TLA.FinSet.mem p s = Bool.true ∨ proposalSource p = i ∧
      proposalEpoch p = e ∧ seqContainsTxn h (proposalZxid p) (proposalData p) = Bool.true)
    (hguard26 : ∀ (s : txnSeq) (b : ℤ) (n : server) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (seqAddAck s b n) i = if i ≤ b then makeTxn (txnZxid (TLA.TSeq.nth s i)) (txnValue (TLA.TSeq.nth s i)) (TLA.FinSet.insert n (txnAckSid (TLA.TSeq.nth s i))) (txnEpoch (TLA.TSeq.nth s i)) else TLA.TSeq.nth s i) :
    ∀ (a b : serverSet), TLA.FinSet.card a * 2 > TLA.FinSet.card allServers → (∀ (x : server), TLA.FinSet.mem
      x a = Bool.true → TLA.FinSet.mem x b = Bool.true) → TLA.FinSet.card b * 2 > TLA.FinSet.card allServers := by
  have key : ∀ (n m : ℤ) (f : ℤ → ℤ), 0 ≤ n → 0 ≤ m → (∀ i, 0 ≤ i → i < n → 0 ≤ f i ∧ f i < m) → (∀ i j, 0 ≤ i → i < n → 0 ≤ j → j < n → f i = f j → i = j) → n ≤ m := by
    intro n m f hn hm hmap hinj
    by_contra hlt
    push_neg at hlt
    have hc := Finset.card_le_card_of_injOn (s := Finset.range n.toNat) (t := Finset.range m.toNat) (fun k : ℕ => (f k).toNat) ?_ ?_
    · simp at hc; omega
    · intro k hk
      simp at hk ⊢
      have := hmap k (by omega) (by omega)
      omega
    · intro x hx y hy hxy
      simp at hx hy hxy
      have h1 := hmap x (by omega) (by omega)
      have h2 := hmap y (by omega) (by omega)
      have := hinj x y (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  intro a b ha hsub
  have hle := key (TLA.FinSet.card a) (TLA.FinSet.card b) (fun i => countIndex b (countAt a i)) (hguard47 a) (hguard47 b) ?_ ?_
  · omega
  · intro i h0 h1
    obtain ⟨hm, _⟩ := hguard50 a i h0 h1
    exact hguard48 b _ (hsub _ hm)
  · intro i j hi0 hi1 hj0 hj1 heq
    obtain ⟨hmi, hci⟩ := hguard50 a i hi0 hi1
    obtain ⟨hmj, hcj⟩ := hguard50 a j hj0 hj1
    have e1 := hguard49 b _ (hsub _ hmi)
    have e2 := hguard49 b _ (hsub _ hmj)
    rw [heq] at e1
    rw [e1] at e2
    calc i = countIndex a (countAt a i) := hci.symm
      _ = countIndex a (countAt a j) := by rw [e2]
      _ = j := hcj

@[chain_leaf]
theorem «assumptions».quorum_intersect
    (server : Type)
    [inst : Inhabited server]
    (serverSet : Type)
    [inst_1 : Inhabited serverSet]
    (epoch : Type)
    [inst_2 : Inhabited epoch]
    (txn : Type)
    [inst_3 : Inhabited txn]
    (message : Type)
    [inst_4 : Inhabited message]
    (txnSeq : Type)
    [inst_5 : Inhabited txnSeq]
    (msgSeq : Type)
    [inst_6 : Inhabited msgSeq]
    (proposal : Type)
    [inst_7 : Inhabited proposal]
    (proposalSet : Type)
    [inst_8 : Inhabited proposalSet]
    (summarySet : Type)
    [inst_9 : Inhabited summarySet]
    (ServerState : Type)
    [inst_10 : Inhabited ServerState]
    (ZabState : Type)
    [inst_11 : Inhabited ZabState]
    [ServerState_Enum : ZooKeeper_v0.ServerState_EnumClass ServerState]
    [ZabState_Enum : ZooKeeper_v0.ZabState_EnumClass ZabState]
    [ps : TLA.FinSet proposal proposalSet]
    [ss : TLA.FinSet server serverSet]
    [tq : TLA.TSeq txn txnSeq]
    [mq : TLA.TSeq message msgSeq]
    (makeTxn : Zab.Zxid → ℤ → serverSet → ℤ → txn)
    (txnZxid : txn → Zab.Zxid)
    (txnValue : txn → ℤ)
    (txnAckSid : txn → serverSet)
    (txnEpoch : txn → ℤ)
    (makeProposal : server → ℤ → Zab.Zxid → ℤ → proposal)
    (proposalSource : proposal → server)
    (proposalEpoch : proposal → ℤ)
    (proposalZxid : proposal → Zab.Zxid)
    (proposalData : proposal → ℤ)
    (bootstrapProposalLog : proposalSet)
    (appendTxnProposals : proposalSet → server → ℤ → txnSeq → proposalSet)
    (allServers : serverSet)
    (seqAddAck : txnSeq → ℤ → server → txnSeq)
    (seqContainsTxn : txnSeq → Zab.Zxid → ℤ → Bool)
    (lastAckIndexFromFollower : txnSeq → server → ℤ)
    (countIndex : serverSet → server → ℤ)
    (countAt : serverSet → ℤ → server)
    (hguard0 : ∀ (x0 : Zab.Zxid) (x1 : ℤ) (x2 : serverSet) (x3 : ℤ), txnZxid (makeTxn x0 x1 x2 x3) = x0 ∧
      txnValue (makeTxn x0 x1 x2 x3) = x1 ∧ txnAckSid (makeTxn x0 x1 x2 x3) = x2 ∧ txnEpoch (makeTxn x0 x1 x2
      x3) = x3)
    (hguard1 : ∀ (r : txn), makeTxn (txnZxid r) (txnValue r) (txnAckSid r) (txnEpoch r) = r)
    (hguard4 : ∀ (x0 : server) (x1 : ℤ) (x2 : Zab.Zxid) (x3 : ℤ), proposalSource (makeProposal x0 x1 x2 x3) =
      x0 ∧ proposalEpoch (makeProposal x0 x1 x2 x3) = x1 ∧ proposalZxid (makeProposal x0 x1 x2 x3) = x2 ∧
      proposalData (makeProposal x0 x1 x2 x3) = x3)
    (hguard5 : ∀ (r : proposal), makeProposal (proposalSource r) (proposalEpoch r) (proposalZxid r)
      (proposalData r) = r)
    (hguard7 : ∀ (N : server), ¬TLA.FinSet.mem (κ := serverSet) N TLA.FinSet.empty = Bool.true)
    (hguard8 : ∀ (N : server), TLA.FinSet.mem N allServers = Bool.true)
    (hguard9 : ∀ (S : serverSet) (X N : server), TLA.FinSet.mem N (TLA.FinSet.insert X S) = Bool.true ↔ N = X
      ∨ TLA.FinSet.mem N S = Bool.true)
    (hguard10 : ∀ (S : serverSet) (X N : server), TLA.FinSet.mem N (TLA.FinSet.remove X S) = Bool.true ↔ N ≠ X
      ∧ TLA.FinSet.mem N S = Bool.true)
    (hguard14 : ∀ (a b : serverSet), (∀ (x : server), TLA.FinSet.mem x a = TLA.FinSet.mem x b) → a = b)
    (hguard27 : ∀ (s : txnSeq) (z : Zab.Zxid) (v : ℤ), seqContainsTxn s z v = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤
      TLA.TSeq.len s ∧ txnZxid (TLA.TSeq.nth s i) = z ∧ txnValue (TLA.TSeq.nth s i) = v)
    (hguard35 : ∀ (s : txnSeq) (n : server), lastAckIndexFromFollower s n = -1 ↔ ¬∃ i, 1 ≤ i ∧ i ≤
      TLA.TSeq.len s ∧ TLA.FinSet.mem n (txnAckSid (TLA.TSeq.nth s i)) = Bool.true)
    (hguard36 : ∀ (s : txnSeq) (n : server), lastAckIndexFromFollower s n ≠ -1 → 1 ≤ lastAckIndexFromFollower
      s n ∧ lastAckIndexFromFollower s n ≤ TLA.TSeq.len s ∧ TLA.FinSet.mem n (txnAckSid (TLA.TSeq.nth s
      (lastAckIndexFromFollower s n))) = Bool.true)
    (hguard37 : ∀ (s : txnSeq) (n : server) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.FinSet.mem n (txnAckSid
      (TLA.TSeq.nth s i)) = Bool.true → i ≤ lastAckIndexFromFollower s n)
    (hguard46 : TLA.FinSet.card (κ := serverSet) TLA.FinSet.empty = 0)
    (hguard47 : ∀ (s : serverSet), 0 ≤ TLA.FinSet.card s)
    (hguard48 : ∀ (s : serverSet) (n : server), TLA.FinSet.mem n s = Bool.true → 0 ≤ countIndex s n ∧
      countIndex s n < TLA.FinSet.card s)
    (hguard49 : ∀ (s : serverSet) (n : server), TLA.FinSet.mem n s = Bool.true → countAt s (countIndex s n) =
      n)
    (hguard50 : ∀ (s : serverSet) (i : ℤ), 0 ≤ i → i < TLA.FinSet.card s → TLA.FinSet.mem (countAt s i) s =
      Bool.true ∧ countIndex s (countAt s i) = i)
    (hguard57 : ∀ (p : proposal), TLA.FinSet.mem p bootstrapProposalLog = Bool.true ↔ proposalEpoch p = 0 ∧
      proposalZxid p = Zab.bootstrapZxid ∧ proposalData p = 0)
    (hguard58 : ∀ (s : proposalSet) (p q : proposal), TLA.FinSet.mem p (TLA.FinSet.insert q s) = Bool.true ↔ p
      = q ∨ TLA.FinSet.mem p s = Bool.true)
    (hguard59 : ∀ (s : proposalSet) (i : server) (e : ℤ) (h : txnSeq) (p : proposal), TLA.FinSet.mem p
      (appendTxnProposals s i e h) = Bool.true ↔ TLA.FinSet.mem p s = Bool.true ∨ proposalSource p = i ∧
      proposalEpoch p = e ∧ seqContainsTxn h (proposalZxid p) (proposalData p) = Bool.true)
    (hguard26 : ∀ (s : txnSeq) (b : ℤ) (n : server) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (seqAddAck s b n) i = if i ≤ b then makeTxn (txnZxid (TLA.TSeq.nth s i)) (txnValue (TLA.TSeq.nth s i)) (TLA.FinSet.insert n (txnAckSid (TLA.TSeq.nth s i))) (txnEpoch (TLA.TSeq.nth s i)) else TLA.TSeq.nth s i) :
    ∀ (a b : serverSet), TLA.FinSet.card a * 2 > TLA.FinSet.card allServers → TLA.FinSet.card b * 2 >
      TLA.FinSet.card allServers → ∃ x, TLA.FinSet.mem x a = Bool.true ∧ TLA.FinSet.mem x b = Bool.true := by
  have key : ∀ (n m : ℤ) (f : ℤ → ℤ), 0 ≤ n → 0 ≤ m → (∀ i, 0 ≤ i → i < n → 0 ≤ f i ∧ f i < m) → (∀ i j, 0 ≤ i → i < n → 0 ≤ j → j < n → f i = f j → i = j) → n ≤ m := by
    intro n m f hn hm hmap hinj
    by_contra hlt
    push_neg at hlt
    have hc := Finset.card_le_card_of_injOn (s := Finset.range n.toNat) (t := Finset.range m.toNat) (fun k : ℕ => (f k).toNat) ?_ ?_
    · simp at hc; omega
    · intro k hk
      simp at hk ⊢
      have := hmap k (by omega) (by omega)
      omega
    · intro x hx y hy hxy
      simp at hx hy hxy
      have h1 := hmap x (by omega) (by omega)
      have h2 := hmap y (by omega) (by omega)
      have := hinj x y (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  have hall : ∀ x y : server, countIndex allServers x = countIndex allServers y → x = y := by
    intro x y h
    calc x = countAt allServers (countIndex allServers x) := (hguard49 _ x (hguard8 x)).symm
      _ = countAt allServers (countIndex allServers y) := by rw [h]
      _ = y := hguard49 _ y (hguard8 y)
  intro a b ha hb
  by_contra hne
  push_neg at hne
  have hle := key (TLA.FinSet.card a + TLA.FinSet.card b) (TLA.FinSet.card allServers)
    (fun i => if i < TLA.FinSet.card a then countIndex allServers (countAt a i) else countIndex allServers (countAt b (i - TLA.FinSet.card a)))
    (by have := hguard47 a; have := hguard47 b; omega) (hguard47 _) ?_ ?_
  · omega
  · intro i h0 h1
    split
    · exact hguard48 _ _ (hguard8 _)
    · exact hguard48 _ _ (hguard8 _)
  · intro i j hi0 hi1 hj0 hj1 heq
    by_cases hi : i < TLA.FinSet.card a <;> by_cases hj : j < TLA.FinSet.card a
    · rw [if_pos hi, if_pos hj] at heq
      have e := hall _ _ heq
      obtain ⟨_, hci⟩ := hguard50 a i hi0 hi
      obtain ⟨_, hcj⟩ := hguard50 a j hj0 hj
      calc i = countIndex a (countAt a i) := hci.symm
        _ = countIndex a (countAt a j) := by rw [e]
        _ = j := hcj
    · rw [if_pos hi, if_neg hj] at heq
      have e := hall _ _ heq
      obtain ⟨hma, _⟩ := hguard50 a i hi0 hi
      obtain ⟨hmb, _⟩ := hguard50 b (j - TLA.FinSet.card a) (by omega) (by omega)
      rw [← e] at hmb
      exact absurd hmb (by simpa using hne _ hma)
    · rw [if_neg hi, if_pos hj] at heq
      have e := hall _ _ heq
      obtain ⟨hma, _⟩ := hguard50 a j hj0 hj
      obtain ⟨hmb, _⟩ := hguard50 b (i - TLA.FinSet.card a) (by omega) (by omega)
      rw [e] at hmb
      exact absurd hmb (by simpa using hne _ hma)
    · rw [if_neg hi, if_neg hj] at heq
      have e := hall _ _ heq
      obtain ⟨_, hci⟩ := hguard50 b (i - TLA.FinSet.card a) (by omega) (by omega)
      obtain ⟨_, hcj⟩ := hguard50 b (j - TLA.FinSet.card a) (by omega) (by omega)
      have : i - TLA.FinSet.card a = j - TLA.FinSet.card a := by
        calc i - TLA.FinSet.card a = countIndex b (countAt b (i - TLA.FinSet.card a)) := hci.symm
          _ = countIndex b (countAt b (j - TLA.FinSet.card a)) := by rw [e]
          _ = j - TLA.FinSet.card a := hcj
      omega
end Step_1
open Step_1

set_option chain.relativeProofNames true in
#chain_step QuorumLaws : ZooKeeper_v0 => ZooKeeper_v1
  preserve [Leadership1, Leadership2, PrefixConsistency, Integrity, Agreement, TotalOrder, LocalPrimaryOrder, GlobalPrimaryOrder, PrimaryIntegrity] from [Leadership1, Leadership2, PrefixConsistency, Integrity, Agreement, TotalOrder, LocalPrimaryOrder, GlobalPrimaryOrder, PrimaryIntegrity]
  kind abstract_type
  state_map s => {
      state := s.state,
      zabState := s.zabState,
      acceptedEpoch := s.acceptedEpoch,
      currentEpoch := s.currentEpoch,
      history := s.history,
      lastCommittedIndex := s.lastCommittedIndex,
      lastCommittedZxid := s.lastCommittedZxid,
      learnerSet := s.learnerSet,
      cepochRecvSet := s.cepochRecvSet,
      cepochRecvConnected := s.cepochRecvConnected,
      cepochRecvEpoch := s.cepochRecvEpoch,
      ackeRecvSet := s.ackeRecvSet,
      ackeRecvConnected := s.ackeRecvConnected,
      ackeRecvPeerLastEpoch := s.ackeRecvPeerLastEpoch,
      ackeRecvSummary := s.ackeRecvSummary,
      ackeRecvPeerHistory := s.ackeRecvPeerHistory,
      ackldRecvSet := s.ackldRecvSet,
      ackldRecvConnected := s.ackldRecvConnected,
      sendCounter := s.sendCounter,
      connectInfo := s.connectInfo,
      connectInfoValid := s.connectInfoValid,
      leaderOracle := s.leaderOracle,
      leaderOracleValid := s.leaderOracleValid,
      msgs := s.msgs,
      epochLeader := s.epochLeader,
      proposalMsgsLog := s.proposalMsgsLog }
  theory_map th => {
      makeTxn := th.makeTxn,
      txnZxid := th.txnZxid,
      txnValue := th.txnValue,
      txnAckSid := th.txnAckSid,
      txnEpoch := th.txnEpoch,
      makeMessage := th.makeMessage,
      messageType := th.messageType,
      messageEpoch := th.messageEpoch,
      messageZxid := th.messageZxid,
      messageData := th.messageData,
      messageHistory := th.messageHistory,
      makeProposal := th.makeProposal,
      proposalSource := th.proposalSource,
      proposalEpoch := th.proposalEpoch,
      proposalZxid := th.proposalZxid,
      proposalData := th.proposalData,
      bootstrapProposalLog := th.bootstrapProposalLog,
      appendTxnProposals := th.appendTxnProposals,
      MAXEPOCH := th.MAXEPOCH,
      RequestValue := th.RequestValue,
      allServers := th.allServers,
      nullServer := th.nullServer,
      epochIdx := th.epochIdx,
      lastZxidOfHistory := th.lastZxidOfHistory,
      seqUpdate := th.seqUpdate,
      seqInitAck := th.seqInitAck,
      seqAddAck := th.seqAddAck,
      seqContainsTxn := th.seqContainsTxn,
      zxidToIndex := th.zxidToIndex,
      acksidBoundary := th.acksidBoundary,
      lastAckIndexFromFollower := th.lastAckIndexFromFollower,
      countIndex := th.countIndex,
      countAt := th.countAt,
      summaryMem := th.summaryMem,
      summaryEmpty := th.summaryEmpty,
      summaryInsert := th.summaryInsert,
      summaryUpsert := th.summaryUpsert,
      summaryMaxima := th.summaryMaxima,
      chooseSummarySid := th.chooseSummarySid }
  action_map
    UpdateLeader i => UpdateLeader i
    FollowLeader i => FollowLeader i
    Timeout i j => Timeout i j
    Restart i => Restart i
    ConnectAndFollowerSendCEPOCH i j => ConnectAndFollowerSendCEPOCH i j
    LeaderProcessCEPOCH i j => LeaderProcessCEPOCH i j
    FollowerProcessNEWEPOCH i j => FollowerProcessNEWEPOCH i j
    LeaderProcessACKEPOCH i j => LeaderProcessACKEPOCH i j
    FollowerProcessNEWLEADER i j => FollowerProcessNEWLEADER i j
    LeaderProcessACKLD i j => LeaderProcessACKLD i j
    FollowerProcessCOMMITLD i j => FollowerProcessCOMMITLD i j
    LeaderProcessRequest i => LeaderProcessRequest i
    LeaderBroadcastPROPOSE i => LeaderBroadcastPROPOSE i
    FollowerProcessPROPOSE i j => FollowerProcessPROPOSE i j
    LeaderProcessACK i j => LeaderProcessACK i j
    FollowerProcessCOMMIT i j => FollowerProcessCOMMIT i j

end
