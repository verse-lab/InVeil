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
import VeilRefinement
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Revised translation of `KeyValueStore_proof.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/

veil module KeyValueStore

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANTS Key, Val, TxId
type key
type value
type txId
-- the value stored beside a set `…NoVal` flag
immutable individual noVal : value

-- store[k] \in Val \cup {NoVal}: `storeNoVal k` means store[k] = NoVal,
-- otherwise store[k] = storeVal k.
function storeVal : key → value
relation storeNoVal : key → Bool
-- tx \subseteq TxId
relation tx : txId → Bool
-- snapshotStore[t][k], same encoding as store
function snapVal : txId → key → value
relation snapNoVal : txId → key → Bool
-- written[t], missed[t] \subseteq Key
relation written : txId → key → Bool
relation missed : txId → key → Bool

#gen_state

after_init {
  storeVal K := noVal
  storeNoVal K := true
  tx T := false
  snapVal T K := noVal
  snapNoVal T K := true
  written T K := false
  missed T K := false
}

-- OpenTx(t): snapshotStore' = [snapshotStore EXCEPT ![t] = store]
action OpenTx (t : txId) {
  require ¬ tx t
  tx t := true
  snapVal t K := storeVal K
  snapNoVal t K := storeNoVal K
}

-- Add(t, k, v): snapshotStore[t][k] = NoVal
action Add (t : txId) (k : key) (v : value) {
  require tx t
  require snapNoVal t k
  snapVal t k := v
  snapNoVal t k := false
  written t k := true
}

-- Update(t, k, v): snapshotStore[t][k] \notin {NoVal, v}
action Update (t : txId) (k : key) (v : value) {
  require tx t
  require ¬ snapNoVal t k ∧ snapVal t k ≠ v
  snapVal t k := v
  snapNoVal t k := false
  written t k := true
}

-- Remove(t, k): snapshotStore[t][k] /= NoVal
action Remove (t : txId) (k : key) {
  require tx t
  require ¬ snapNoVal t k
  snapVal t k := noVal
  snapNoVal t k := true
  written t k := true
}

action RollbackTx (t : txId) {
  require tx t
  tx t := false
  snapVal t K := noVal
  snapNoVal t K := true
  written t K := false
  missed t K := false
}

-- CloseTx(t). `missed'` reads `tx' = tx \ {t}` and the pre-state `written[t]`,
-- so it is written before `tx` and `written`.
action CloseTx (t : txId) {
  require tx t
  require ∀ k, ¬ (missed t k ∧ written t k)
  storeVal K := if written t K then snapVal t K else storeVal K
  storeNoVal K := if written t K then snapNoVal t K else storeNoVal K
  missed T K := if (tx T ∧ T ≠ t) ∧ (missed T K ∨ written t K) then true else false
  tx t := false
  snapVal t K := noVal
  snapNoVal t K := true
  written t K := false
}

-- Inv == TypeInvariant /\ TxLifecycle. Every TypeInvariant conjunct
-- (store, snapshotStore \in Store; tx \subseteq TxId; written, missed \in
-- [TxId -> SUBSET Key]) is a sort fact here; TxLifecycle remains.
-- `store[k] /= snapshotStore[t][k]` compares value + flag pairs.
safety [Inv]
  (∀ t k, tx t →
     (¬ ((storeNoVal k ∧ snapNoVal t k) ∨
         (¬ storeNoVal k ∧ ¬ snapNoVal t k ∧ storeVal k = snapVal t k)) ∧
      ¬ written t k) → missed t k) ∧
  (∀ t, ¬ tx t →
     (∀ k, snapNoVal t k) ∧ (∀ k, ¬ written t k) ∧ (∀ k, ¬ missed t k))

-- The build's draft invariant
-- Draft invariant for KeyValueStore (version 0).
-- Representation: a set NoVal flag carries the placeholder value noVal.
invariant [store_noval_rep] ∀ K, storeNoVal K → storeVal K = noVal
invariant [snap_noval_rep] ∀ T K, snapNoVal T K → snapVal T K = noVal
-- Inactive transactions: empty snapshot, nothing written, nothing missed (Inv, second conjunct, split).
invariant [inactive_snap_empty] ∀ T K, ¬ tx T → snapNoVal T K
invariant [inactive_not_written] ∀ T K, ¬ tx T → ¬ written T K
invariant [inactive_not_missed] ∀ T K, ¬ tx T → ¬ missed T K
-- Active transaction: a key it did not write whose snapshot differs from the store is missed
-- (Inv, first conjunct).
invariant [active_diff_missed] ∀ T K, tx T → ¬ written T K →
  ¬ ((storeNoVal K ∧ snapNoVal T K) ∨
     (¬ storeNoVal K ∧ ¬ snapNoVal T K ∧ storeVal K = snapVal T K)) → missed T K
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/key-value-store-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end KeyValueStore
