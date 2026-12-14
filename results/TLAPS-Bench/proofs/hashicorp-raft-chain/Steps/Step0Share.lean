import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Original
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V1
import VeilChain.Step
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
namespace Step0Maps

private def enumValues_role_source {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : VeilChain.EnumValues t :=
  VeilChain.EnumValues.ofVeil [(HashicorpRaft_v0.role_EnumClass.Follower : t), (HashicorpRaft_v0.role_EnumClass.Candidate : t), (HashicorpRaft_v0.role_EnumClass.Leader : t)] i.distinct i.complete

private def enumValues_role_target : VeilChain.EnumValues HashicorpRaftShared.role :=
  let values : List HashicorpRaftShared.role := [HashicorpRaftShared.role.Follower, HashicorpRaftShared.role.Candidate, HashicorpRaftShared.role.Leader]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaftShared.role.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 2) (h := (show 2 < 3 by decide))) }

private theorem enumValues_role_length {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : (enumValues_role_source (t := t)).values.length = enumValues_role_target.values.length := rfl

open Classical in
noncomputable def step0_role {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : t → HashicorpRaftShared.role :=
  VeilChain.enumMap (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t))

def step0_inv_role {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : HashicorpRaftShared.role → t :=
  VeilChain.enumInv (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t))

open Classical in
@[chain_step0] theorem step0_role_Follower {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_role (HashicorpRaft_v0.role_EnumClass.Follower : t) = HashicorpRaftShared.role.Follower :=
  VeilChain.enumMap_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 0 (show 0 < 3 by decide)

@[chain_step0] theorem step0_inv_role_Follower {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_inv_role HashicorpRaftShared.role.Follower = (HashicorpRaft_v0.role_EnumClass.Follower : t) :=
  VeilChain.enumInv_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 0 (show 0 < 3 by decide)

open Classical in
@[chain_step0] theorem step0_role_Candidate {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_role (HashicorpRaft_v0.role_EnumClass.Candidate : t) = HashicorpRaftShared.role.Candidate :=
  VeilChain.enumMap_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 1 (show 1 < 3 by decide)

@[chain_step0] theorem step0_inv_role_Candidate {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_inv_role HashicorpRaftShared.role.Candidate = (HashicorpRaft_v0.role_EnumClass.Candidate : t) :=
  VeilChain.enumInv_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 1 (show 1 < 3 by decide)

open Classical in
@[chain_step0] theorem step0_role_Leader {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_role (HashicorpRaft_v0.role_EnumClass.Leader : t) = HashicorpRaftShared.role.Leader :=
  VeilChain.enumMap_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 2 (show 2 < 3 by decide)

@[chain_step0] theorem step0_inv_role_Leader {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] : step0_inv_role HashicorpRaftShared.role.Leader = (HashicorpRaft_v0.role_EnumClass.Leader : t) :=
  VeilChain.enumInv_get (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) 2 (show 2 < 3 by decide)

open Classical in
@[chain_step0] theorem step0_role_step0_inv_role {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) : step0_role (step0_inv_role b) = b :=
  VeilChain.enumMap_enumInv (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) b

open Classical in
@[chain_step0] theorem step0_inv_role_step0_role {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) : step0_inv_role (step0_role a) = a :=
  VeilChain.enumInv_enumMap (enumValues_role_source (t := t)) enumValues_role_target (enumValues_role_length (t := t)) a

@[chain_step0] theorem step0_role_inj {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a b : t) : step0_role a = step0_role b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_inv_role_step0_role a b

@[chain_step0] theorem step0_inv_role_inj {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a b : HashicorpRaftShared.role) : step0_inv_role a = step0_inv_role b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_role_step0_inv_role a b

@[chain_step0] theorem step0_role_eq_iff {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) (b : HashicorpRaftShared.role) :
    step0_role a = b ↔ a = step0_inv_role b := VeilChain.eq_iff_of_inverses step0_inv_role_step0_role step0_role_step0_inv_role a b

@[chain_step0] theorem step0_role_eq_iff' {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) (b : HashicorpRaftShared.role) :
    b = step0_role a ↔ step0_inv_role b = a := VeilChain.eq_iff_of_inverses_symm step0_inv_role_step0_role step0_role_step0_inv_role a b

@[chain_step0] theorem step0_role_ite {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (c : Prop) {_ : Decidable c} (a b : t) :
    step0_role (if c then a else b) = if c then step0_role a else step0_role b := VeilChain.map_ite step0_role c a b

@[chain_step0] theorem step0_role_eq_Follower {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) :
    step0_role a = HashicorpRaftShared.role.Follower ↔ a = (HashicorpRaft_v0.role_EnumClass.Follower : t) :=
  VeilChain.eq_iff_of_image step0_inv_role_step0_role step0_role_Follower a

@[chain_step0] theorem step0_inv_role_eq_Follower {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    step0_inv_role b = (HashicorpRaft_v0.role_EnumClass.Follower : t) ↔ b = HashicorpRaftShared.role.Follower :=
  VeilChain.eq_iff_of_image step0_role_step0_inv_role step0_inv_role_Follower b

@[chain_step0] theorem step0_inv_role_eq_Follower' {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    (HashicorpRaft_v0.role_EnumClass.Follower : t) = step0_inv_role b ↔ HashicorpRaftShared.role.Follower = b :=
  eq_comm.trans ((step0_inv_role_eq_Follower b).trans eq_comm)

@[chain_step0] theorem step0_role_eq_Candidate {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) :
    step0_role a = HashicorpRaftShared.role.Candidate ↔ a = (HashicorpRaft_v0.role_EnumClass.Candidate : t) :=
  VeilChain.eq_iff_of_image step0_inv_role_step0_role step0_role_Candidate a

@[chain_step0] theorem step0_inv_role_eq_Candidate {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    step0_inv_role b = (HashicorpRaft_v0.role_EnumClass.Candidate : t) ↔ b = HashicorpRaftShared.role.Candidate :=
  VeilChain.eq_iff_of_image step0_role_step0_inv_role step0_inv_role_Candidate b

@[chain_step0] theorem step0_inv_role_eq_Candidate' {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    (HashicorpRaft_v0.role_EnumClass.Candidate : t) = step0_inv_role b ↔ HashicorpRaftShared.role.Candidate = b :=
  eq_comm.trans ((step0_inv_role_eq_Candidate b).trans eq_comm)

@[chain_step0] theorem step0_role_eq_Leader {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (a : t) :
    step0_role a = HashicorpRaftShared.role.Leader ↔ a = (HashicorpRaft_v0.role_EnumClass.Leader : t) :=
  VeilChain.eq_iff_of_image step0_inv_role_step0_role step0_role_Leader a

@[chain_step0] theorem step0_inv_role_eq_Leader {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    step0_inv_role b = (HashicorpRaft_v0.role_EnumClass.Leader : t) ↔ b = HashicorpRaftShared.role.Leader :=
  VeilChain.eq_iff_of_image step0_role_step0_inv_role step0_inv_role_Leader b

@[chain_step0] theorem step0_inv_role_eq_Leader' {t : Type} [i : HashicorpRaft_v0.role_EnumClass t] (b : HashicorpRaftShared.role) :
    (HashicorpRaft_v0.role_EnumClass.Leader : t) = step0_inv_role b ↔ HashicorpRaftShared.role.Leader = b :=
  eq_comm.trans ((step0_inv_role_eq_Leader b).trans eq_comm)

private def enumValues_EntryKind_source : VeilChain.EnumValues HashicorpRaft_v0.EntryKind :=
  let values : List HashicorpRaft_v0.EntryKind := [HashicorpRaft_v0.EntryKind.ValueEntry, HashicorpRaft_v0.EntryKind.ConfigEntry]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaft_v0.EntryKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 2 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 2 by decide))) }

private def enumValues_EntryKind_target : VeilChain.EnumValues HashicorpRaftShared.EntryKind :=
  let values : List HashicorpRaftShared.EntryKind := [HashicorpRaftShared.EntryKind.ValueEntry, HashicorpRaftShared.EntryKind.ConfigEntry]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaftShared.EntryKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 2 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 2 by decide))) }

private theorem enumValues_EntryKind_length : enumValues_EntryKind_source.values.length = enumValues_EntryKind_target.values.length := rfl

def step0_EntryKind : HashicorpRaft_v0.EntryKind → HashicorpRaftShared.EntryKind :=
  VeilChain.enumMap enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length

def step0_inv_EntryKind : HashicorpRaftShared.EntryKind → HashicorpRaft_v0.EntryKind :=
  VeilChain.enumInv enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length

@[chain_step0] theorem step0_EntryKind_ValueEntry : step0_EntryKind HashicorpRaft_v0.EntryKind.ValueEntry = HashicorpRaftShared.EntryKind.ValueEntry :=
  VeilChain.enumMap_get enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length 0 (show 0 < 2 by decide)

@[chain_step0] theorem step0_inv_EntryKind_ValueEntry : step0_inv_EntryKind HashicorpRaftShared.EntryKind.ValueEntry = HashicorpRaft_v0.EntryKind.ValueEntry :=
  VeilChain.enumInv_get enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length 0 (show 0 < 2 by decide)

@[chain_step0] theorem step0_EntryKind_ConfigEntry : step0_EntryKind HashicorpRaft_v0.EntryKind.ConfigEntry = HashicorpRaftShared.EntryKind.ConfigEntry :=
  VeilChain.enumMap_get enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length 1 (show 1 < 2 by decide)

@[chain_step0] theorem step0_inv_EntryKind_ConfigEntry : step0_inv_EntryKind HashicorpRaftShared.EntryKind.ConfigEntry = HashicorpRaft_v0.EntryKind.ConfigEntry :=
  VeilChain.enumInv_get enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length 1 (show 1 < 2 by decide)

@[chain_step0] theorem step0_EntryKind_step0_inv_EntryKind (b : HashicorpRaftShared.EntryKind) : step0_EntryKind (step0_inv_EntryKind b) = b :=
  VeilChain.enumMap_enumInv enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length b

@[chain_step0] theorem step0_inv_EntryKind_step0_EntryKind (a : HashicorpRaft_v0.EntryKind) : step0_inv_EntryKind (step0_EntryKind a) = a :=
  VeilChain.enumInv_enumMap enumValues_EntryKind_source enumValues_EntryKind_target enumValues_EntryKind_length a

@[chain_step0] theorem step0_EntryKind_inj (a b : HashicorpRaft_v0.EntryKind) : step0_EntryKind a = step0_EntryKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_inv_EntryKind_step0_EntryKind a b

@[chain_step0] theorem step0_inv_EntryKind_inj (a b : HashicorpRaftShared.EntryKind) : step0_inv_EntryKind a = step0_inv_EntryKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_EntryKind_step0_inv_EntryKind a b

@[chain_step0] theorem step0_EntryKind_eq_iff (a : HashicorpRaft_v0.EntryKind) (b : HashicorpRaftShared.EntryKind) :
    step0_EntryKind a = b ↔ a = step0_inv_EntryKind b := VeilChain.eq_iff_of_inverses step0_inv_EntryKind_step0_EntryKind step0_EntryKind_step0_inv_EntryKind a b

@[chain_step0] theorem step0_EntryKind_eq_iff' (a : HashicorpRaft_v0.EntryKind) (b : HashicorpRaftShared.EntryKind) :
    b = step0_EntryKind a ↔ step0_inv_EntryKind b = a := VeilChain.eq_iff_of_inverses_symm step0_inv_EntryKind_step0_EntryKind step0_EntryKind_step0_inv_EntryKind a b

@[chain_step0] theorem step0_EntryKind_ite (c : Prop) {_ : Decidable c} (a b : HashicorpRaft_v0.EntryKind) :
    step0_EntryKind (if c then a else b) = if c then step0_EntryKind a else step0_EntryKind b := VeilChain.map_ite step0_EntryKind c a b

@[chain_step0] theorem step0_EntryKind_eq_ValueEntry (a : HashicorpRaft_v0.EntryKind) :
    step0_EntryKind a = HashicorpRaftShared.EntryKind.ValueEntry ↔ a = HashicorpRaft_v0.EntryKind.ValueEntry :=
  VeilChain.eq_iff_of_image step0_inv_EntryKind_step0_EntryKind step0_EntryKind_ValueEntry a

@[chain_step0] theorem step0_inv_EntryKind_eq_ValueEntry (b : HashicorpRaftShared.EntryKind) :
    step0_inv_EntryKind b = HashicorpRaft_v0.EntryKind.ValueEntry ↔ b = HashicorpRaftShared.EntryKind.ValueEntry :=
  VeilChain.eq_iff_of_image step0_EntryKind_step0_inv_EntryKind step0_inv_EntryKind_ValueEntry b

@[chain_step0] theorem step0_inv_EntryKind_eq_ValueEntry' (b : HashicorpRaftShared.EntryKind) :
    HashicorpRaft_v0.EntryKind.ValueEntry = step0_inv_EntryKind b ↔ HashicorpRaftShared.EntryKind.ValueEntry = b :=
  eq_comm.trans ((step0_inv_EntryKind_eq_ValueEntry b).trans eq_comm)

@[chain_step0] theorem step0_EntryKind_eq_ConfigEntry (a : HashicorpRaft_v0.EntryKind) :
    step0_EntryKind a = HashicorpRaftShared.EntryKind.ConfigEntry ↔ a = HashicorpRaft_v0.EntryKind.ConfigEntry :=
  VeilChain.eq_iff_of_image step0_inv_EntryKind_step0_EntryKind step0_EntryKind_ConfigEntry a

@[chain_step0] theorem step0_inv_EntryKind_eq_ConfigEntry (b : HashicorpRaftShared.EntryKind) :
    step0_inv_EntryKind b = HashicorpRaft_v0.EntryKind.ConfigEntry ↔ b = HashicorpRaftShared.EntryKind.ConfigEntry :=
  VeilChain.eq_iff_of_image step0_EntryKind_step0_inv_EntryKind step0_inv_EntryKind_ConfigEntry b

@[chain_step0] theorem step0_inv_EntryKind_eq_ConfigEntry' (b : HashicorpRaftShared.EntryKind) :
    HashicorpRaft_v0.EntryKind.ConfigEntry = step0_inv_EntryKind b ↔ HashicorpRaftShared.EntryKind.ConfigEntry = b :=
  eq_comm.trans ((step0_inv_EntryKind_eq_ConfigEntry b).trans eq_comm)

private def enumValues_MsgKind_source : VeilChain.EnumValues HashicorpRaft_v0.MsgKind :=
  let values : List HashicorpRaft_v0.MsgKind := [HashicorpRaft_v0.MsgKind.RequestVoteRequest, HashicorpRaft_v0.MsgKind.RequestVoteResponse, HashicorpRaft_v0.MsgKind.AppendEntriesRequest, HashicorpRaft_v0.MsgKind.AppendEntriesResponse]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaft_v0.MsgKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 2) (h := (show 2 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 3) (h := (show 3 < 4 by decide))) }

private def enumValues_MsgKind_target : VeilChain.EnumValues HashicorpRaftShared.MsgKind :=
  let values : List HashicorpRaftShared.MsgKind := [HashicorpRaftShared.MsgKind.RequestVoteRequest, HashicorpRaftShared.MsgKind.RequestVoteResponse, HashicorpRaftShared.MsgKind.AppendEntriesRequest, HashicorpRaftShared.MsgKind.AppendEntriesResponse]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaftShared.MsgKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 2) (h := (show 2 < 4 by decide)))
      (List.getElem_mem (l := values) (n := 3) (h := (show 3 < 4 by decide))) }

private theorem enumValues_MsgKind_length : enumValues_MsgKind_source.values.length = enumValues_MsgKind_target.values.length := rfl

def step0_MsgKind : HashicorpRaft_v0.MsgKind → HashicorpRaftShared.MsgKind :=
  VeilChain.enumMap enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length

def step0_inv_MsgKind : HashicorpRaftShared.MsgKind → HashicorpRaft_v0.MsgKind :=
  VeilChain.enumInv enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length

@[chain_step0] theorem step0_MsgKind_RequestVoteRequest : step0_MsgKind HashicorpRaft_v0.MsgKind.RequestVoteRequest = HashicorpRaftShared.MsgKind.RequestVoteRequest :=
  VeilChain.enumMap_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 0 (show 0 < 4 by decide)

@[chain_step0] theorem step0_inv_MsgKind_RequestVoteRequest : step0_inv_MsgKind HashicorpRaftShared.MsgKind.RequestVoteRequest = HashicorpRaft_v0.MsgKind.RequestVoteRequest :=
  VeilChain.enumInv_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 0 (show 0 < 4 by decide)

@[chain_step0] theorem step0_MsgKind_RequestVoteResponse : step0_MsgKind HashicorpRaft_v0.MsgKind.RequestVoteResponse = HashicorpRaftShared.MsgKind.RequestVoteResponse :=
  VeilChain.enumMap_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 1 (show 1 < 4 by decide)

@[chain_step0] theorem step0_inv_MsgKind_RequestVoteResponse : step0_inv_MsgKind HashicorpRaftShared.MsgKind.RequestVoteResponse = HashicorpRaft_v0.MsgKind.RequestVoteResponse :=
  VeilChain.enumInv_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 1 (show 1 < 4 by decide)

@[chain_step0] theorem step0_MsgKind_AppendEntriesRequest : step0_MsgKind HashicorpRaft_v0.MsgKind.AppendEntriesRequest = HashicorpRaftShared.MsgKind.AppendEntriesRequest :=
  VeilChain.enumMap_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 2 (show 2 < 4 by decide)

@[chain_step0] theorem step0_inv_MsgKind_AppendEntriesRequest : step0_inv_MsgKind HashicorpRaftShared.MsgKind.AppendEntriesRequest = HashicorpRaft_v0.MsgKind.AppendEntriesRequest :=
  VeilChain.enumInv_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 2 (show 2 < 4 by decide)

@[chain_step0] theorem step0_MsgKind_AppendEntriesResponse : step0_MsgKind HashicorpRaft_v0.MsgKind.AppendEntriesResponse = HashicorpRaftShared.MsgKind.AppendEntriesResponse :=
  VeilChain.enumMap_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 3 (show 3 < 4 by decide)

@[chain_step0] theorem step0_inv_MsgKind_AppendEntriesResponse : step0_inv_MsgKind HashicorpRaftShared.MsgKind.AppendEntriesResponse = HashicorpRaft_v0.MsgKind.AppendEntriesResponse :=
  VeilChain.enumInv_get enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length 3 (show 3 < 4 by decide)

@[chain_step0] theorem step0_MsgKind_step0_inv_MsgKind (b : HashicorpRaftShared.MsgKind) : step0_MsgKind (step0_inv_MsgKind b) = b :=
  VeilChain.enumMap_enumInv enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length b

@[chain_step0] theorem step0_inv_MsgKind_step0_MsgKind (a : HashicorpRaft_v0.MsgKind) : step0_inv_MsgKind (step0_MsgKind a) = a :=
  VeilChain.enumInv_enumMap enumValues_MsgKind_source enumValues_MsgKind_target enumValues_MsgKind_length a

@[chain_step0] theorem step0_MsgKind_inj (a b : HashicorpRaft_v0.MsgKind) : step0_MsgKind a = step0_MsgKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_inv_MsgKind_step0_MsgKind a b

@[chain_step0] theorem step0_inv_MsgKind_inj (a b : HashicorpRaftShared.MsgKind) : step0_inv_MsgKind a = step0_inv_MsgKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_MsgKind_step0_inv_MsgKind a b

@[chain_step0] theorem step0_MsgKind_eq_iff (a : HashicorpRaft_v0.MsgKind) (b : HashicorpRaftShared.MsgKind) :
    step0_MsgKind a = b ↔ a = step0_inv_MsgKind b := VeilChain.eq_iff_of_inverses step0_inv_MsgKind_step0_MsgKind step0_MsgKind_step0_inv_MsgKind a b

@[chain_step0] theorem step0_MsgKind_eq_iff' (a : HashicorpRaft_v0.MsgKind) (b : HashicorpRaftShared.MsgKind) :
    b = step0_MsgKind a ↔ step0_inv_MsgKind b = a := VeilChain.eq_iff_of_inverses_symm step0_inv_MsgKind_step0_MsgKind step0_MsgKind_step0_inv_MsgKind a b

@[chain_step0] theorem step0_MsgKind_ite (c : Prop) {_ : Decidable c} (a b : HashicorpRaft_v0.MsgKind) :
    step0_MsgKind (if c then a else b) = if c then step0_MsgKind a else step0_MsgKind b := VeilChain.map_ite step0_MsgKind c a b

@[chain_step0] theorem step0_MsgKind_eq_RequestVoteRequest (a : HashicorpRaft_v0.MsgKind) :
    step0_MsgKind a = HashicorpRaftShared.MsgKind.RequestVoteRequest ↔ a = HashicorpRaft_v0.MsgKind.RequestVoteRequest :=
  VeilChain.eq_iff_of_image step0_inv_MsgKind_step0_MsgKind step0_MsgKind_RequestVoteRequest a

@[chain_step0] theorem step0_inv_MsgKind_eq_RequestVoteRequest (b : HashicorpRaftShared.MsgKind) :
    step0_inv_MsgKind b = HashicorpRaft_v0.MsgKind.RequestVoteRequest ↔ b = HashicorpRaftShared.MsgKind.RequestVoteRequest :=
  VeilChain.eq_iff_of_image step0_MsgKind_step0_inv_MsgKind step0_inv_MsgKind_RequestVoteRequest b

@[chain_step0] theorem step0_inv_MsgKind_eq_RequestVoteRequest' (b : HashicorpRaftShared.MsgKind) :
    HashicorpRaft_v0.MsgKind.RequestVoteRequest = step0_inv_MsgKind b ↔ HashicorpRaftShared.MsgKind.RequestVoteRequest = b :=
  eq_comm.trans ((step0_inv_MsgKind_eq_RequestVoteRequest b).trans eq_comm)

@[chain_step0] theorem step0_MsgKind_eq_RequestVoteResponse (a : HashicorpRaft_v0.MsgKind) :
    step0_MsgKind a = HashicorpRaftShared.MsgKind.RequestVoteResponse ↔ a = HashicorpRaft_v0.MsgKind.RequestVoteResponse :=
  VeilChain.eq_iff_of_image step0_inv_MsgKind_step0_MsgKind step0_MsgKind_RequestVoteResponse a

@[chain_step0] theorem step0_inv_MsgKind_eq_RequestVoteResponse (b : HashicorpRaftShared.MsgKind) :
    step0_inv_MsgKind b = HashicorpRaft_v0.MsgKind.RequestVoteResponse ↔ b = HashicorpRaftShared.MsgKind.RequestVoteResponse :=
  VeilChain.eq_iff_of_image step0_MsgKind_step0_inv_MsgKind step0_inv_MsgKind_RequestVoteResponse b

@[chain_step0] theorem step0_inv_MsgKind_eq_RequestVoteResponse' (b : HashicorpRaftShared.MsgKind) :
    HashicorpRaft_v0.MsgKind.RequestVoteResponse = step0_inv_MsgKind b ↔ HashicorpRaftShared.MsgKind.RequestVoteResponse = b :=
  eq_comm.trans ((step0_inv_MsgKind_eq_RequestVoteResponse b).trans eq_comm)

@[chain_step0] theorem step0_MsgKind_eq_AppendEntriesRequest (a : HashicorpRaft_v0.MsgKind) :
    step0_MsgKind a = HashicorpRaftShared.MsgKind.AppendEntriesRequest ↔ a = HashicorpRaft_v0.MsgKind.AppendEntriesRequest :=
  VeilChain.eq_iff_of_image step0_inv_MsgKind_step0_MsgKind step0_MsgKind_AppendEntriesRequest a

@[chain_step0] theorem step0_inv_MsgKind_eq_AppendEntriesRequest (b : HashicorpRaftShared.MsgKind) :
    step0_inv_MsgKind b = HashicorpRaft_v0.MsgKind.AppendEntriesRequest ↔ b = HashicorpRaftShared.MsgKind.AppendEntriesRequest :=
  VeilChain.eq_iff_of_image step0_MsgKind_step0_inv_MsgKind step0_inv_MsgKind_AppendEntriesRequest b

@[chain_step0] theorem step0_inv_MsgKind_eq_AppendEntriesRequest' (b : HashicorpRaftShared.MsgKind) :
    HashicorpRaft_v0.MsgKind.AppendEntriesRequest = step0_inv_MsgKind b ↔ HashicorpRaftShared.MsgKind.AppendEntriesRequest = b :=
  eq_comm.trans ((step0_inv_MsgKind_eq_AppendEntriesRequest b).trans eq_comm)

@[chain_step0] theorem step0_MsgKind_eq_AppendEntriesResponse (a : HashicorpRaft_v0.MsgKind) :
    step0_MsgKind a = HashicorpRaftShared.MsgKind.AppendEntriesResponse ↔ a = HashicorpRaft_v0.MsgKind.AppendEntriesResponse :=
  VeilChain.eq_iff_of_image step0_inv_MsgKind_step0_MsgKind step0_MsgKind_AppendEntriesResponse a

@[chain_step0] theorem step0_inv_MsgKind_eq_AppendEntriesResponse (b : HashicorpRaftShared.MsgKind) :
    step0_inv_MsgKind b = HashicorpRaft_v0.MsgKind.AppendEntriesResponse ↔ b = HashicorpRaftShared.MsgKind.AppendEntriesResponse :=
  VeilChain.eq_iff_of_image step0_MsgKind_step0_inv_MsgKind step0_inv_MsgKind_AppendEntriesResponse b

@[chain_step0] theorem step0_inv_MsgKind_eq_AppendEntriesResponse' (b : HashicorpRaftShared.MsgKind) :
    HashicorpRaft_v0.MsgKind.AppendEntriesResponse = step0_inv_MsgKind b ↔ HashicorpRaftShared.MsgKind.AppendEntriesResponse = b :=
  eq_comm.trans ((step0_inv_MsgKind_eq_AppendEntriesResponse b).trans eq_comm)

private def enumValues_SubKind_source : VeilChain.EnumValues HashicorpRaft_v0.SubKind :=
  let values : List HashicorpRaft_v0.SubKind := [HashicorpRaft_v0.SubKind.Replicate, HashicorpRaft_v0.SubKind.Heartbeat, HashicorpRaft_v0.SubKind.NoSub]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaft_v0.SubKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 2) (h := (show 2 < 3 by decide))) }

private def enumValues_SubKind_target : VeilChain.EnumValues HashicorpRaftShared.SubKind :=
  let values : List HashicorpRaftShared.SubKind := [HashicorpRaftShared.SubKind.Replicate, HashicorpRaftShared.SubKind.Heartbeat, HashicorpRaftShared.SubKind.NoSub]
  { values := values
    nodup := by decide
    complete := fun x => HashicorpRaftShared.SubKind.casesOn (motive := fun a => a ∈ values) x
      (List.getElem_mem (l := values) (n := 0) (h := (show 0 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 1) (h := (show 1 < 3 by decide)))
      (List.getElem_mem (l := values) (n := 2) (h := (show 2 < 3 by decide))) }

private theorem enumValues_SubKind_length : enumValues_SubKind_source.values.length = enumValues_SubKind_target.values.length := rfl

def step0_SubKind : HashicorpRaft_v0.SubKind → HashicorpRaftShared.SubKind :=
  VeilChain.enumMap enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length

def step0_inv_SubKind : HashicorpRaftShared.SubKind → HashicorpRaft_v0.SubKind :=
  VeilChain.enumInv enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length

@[chain_step0] theorem step0_SubKind_Replicate : step0_SubKind HashicorpRaft_v0.SubKind.Replicate = HashicorpRaftShared.SubKind.Replicate :=
  VeilChain.enumMap_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 0 (show 0 < 3 by decide)

@[chain_step0] theorem step0_inv_SubKind_Replicate : step0_inv_SubKind HashicorpRaftShared.SubKind.Replicate = HashicorpRaft_v0.SubKind.Replicate :=
  VeilChain.enumInv_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 0 (show 0 < 3 by decide)

@[chain_step0] theorem step0_SubKind_Heartbeat : step0_SubKind HashicorpRaft_v0.SubKind.Heartbeat = HashicorpRaftShared.SubKind.Heartbeat :=
  VeilChain.enumMap_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 1 (show 1 < 3 by decide)

@[chain_step0] theorem step0_inv_SubKind_Heartbeat : step0_inv_SubKind HashicorpRaftShared.SubKind.Heartbeat = HashicorpRaft_v0.SubKind.Heartbeat :=
  VeilChain.enumInv_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 1 (show 1 < 3 by decide)

@[chain_step0] theorem step0_SubKind_NoSub : step0_SubKind HashicorpRaft_v0.SubKind.NoSub = HashicorpRaftShared.SubKind.NoSub :=
  VeilChain.enumMap_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 2 (show 2 < 3 by decide)

@[chain_step0] theorem step0_inv_SubKind_NoSub : step0_inv_SubKind HashicorpRaftShared.SubKind.NoSub = HashicorpRaft_v0.SubKind.NoSub :=
  VeilChain.enumInv_get enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length 2 (show 2 < 3 by decide)

@[chain_step0] theorem step0_SubKind_step0_inv_SubKind (b : HashicorpRaftShared.SubKind) : step0_SubKind (step0_inv_SubKind b) = b :=
  VeilChain.enumMap_enumInv enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length b

@[chain_step0] theorem step0_inv_SubKind_step0_SubKind (a : HashicorpRaft_v0.SubKind) : step0_inv_SubKind (step0_SubKind a) = a :=
  VeilChain.enumInv_enumMap enumValues_SubKind_source enumValues_SubKind_target enumValues_SubKind_length a

@[chain_step0] theorem step0_SubKind_inj (a b : HashicorpRaft_v0.SubKind) : step0_SubKind a = step0_SubKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_inv_SubKind_step0_SubKind a b

@[chain_step0] theorem step0_inv_SubKind_inj (a b : HashicorpRaftShared.SubKind) : step0_inv_SubKind a = step0_inv_SubKind b ↔ a = b :=
  VeilChain.eq_iff_of_leftInverse step0_SubKind_step0_inv_SubKind a b

@[chain_step0] theorem step0_SubKind_eq_iff (a : HashicorpRaft_v0.SubKind) (b : HashicorpRaftShared.SubKind) :
    step0_SubKind a = b ↔ a = step0_inv_SubKind b := VeilChain.eq_iff_of_inverses step0_inv_SubKind_step0_SubKind step0_SubKind_step0_inv_SubKind a b

@[chain_step0] theorem step0_SubKind_eq_iff' (a : HashicorpRaft_v0.SubKind) (b : HashicorpRaftShared.SubKind) :
    b = step0_SubKind a ↔ step0_inv_SubKind b = a := VeilChain.eq_iff_of_inverses_symm step0_inv_SubKind_step0_SubKind step0_SubKind_step0_inv_SubKind a b

@[chain_step0] theorem step0_SubKind_ite (c : Prop) {_ : Decidable c} (a b : HashicorpRaft_v0.SubKind) :
    step0_SubKind (if c then a else b) = if c then step0_SubKind a else step0_SubKind b := VeilChain.map_ite step0_SubKind c a b

@[chain_step0] theorem step0_SubKind_eq_Replicate (a : HashicorpRaft_v0.SubKind) :
    step0_SubKind a = HashicorpRaftShared.SubKind.Replicate ↔ a = HashicorpRaft_v0.SubKind.Replicate :=
  VeilChain.eq_iff_of_image step0_inv_SubKind_step0_SubKind step0_SubKind_Replicate a

@[chain_step0] theorem step0_inv_SubKind_eq_Replicate (b : HashicorpRaftShared.SubKind) :
    step0_inv_SubKind b = HashicorpRaft_v0.SubKind.Replicate ↔ b = HashicorpRaftShared.SubKind.Replicate :=
  VeilChain.eq_iff_of_image step0_SubKind_step0_inv_SubKind step0_inv_SubKind_Replicate b

@[chain_step0] theorem step0_inv_SubKind_eq_Replicate' (b : HashicorpRaftShared.SubKind) :
    HashicorpRaft_v0.SubKind.Replicate = step0_inv_SubKind b ↔ HashicorpRaftShared.SubKind.Replicate = b :=
  eq_comm.trans ((step0_inv_SubKind_eq_Replicate b).trans eq_comm)

@[chain_step0] theorem step0_SubKind_eq_Heartbeat (a : HashicorpRaft_v0.SubKind) :
    step0_SubKind a = HashicorpRaftShared.SubKind.Heartbeat ↔ a = HashicorpRaft_v0.SubKind.Heartbeat :=
  VeilChain.eq_iff_of_image step0_inv_SubKind_step0_SubKind step0_SubKind_Heartbeat a

@[chain_step0] theorem step0_inv_SubKind_eq_Heartbeat (b : HashicorpRaftShared.SubKind) :
    step0_inv_SubKind b = HashicorpRaft_v0.SubKind.Heartbeat ↔ b = HashicorpRaftShared.SubKind.Heartbeat :=
  VeilChain.eq_iff_of_image step0_SubKind_step0_inv_SubKind step0_inv_SubKind_Heartbeat b

@[chain_step0] theorem step0_inv_SubKind_eq_Heartbeat' (b : HashicorpRaftShared.SubKind) :
    HashicorpRaft_v0.SubKind.Heartbeat = step0_inv_SubKind b ↔ HashicorpRaftShared.SubKind.Heartbeat = b :=
  eq_comm.trans ((step0_inv_SubKind_eq_Heartbeat b).trans eq_comm)

@[chain_step0] theorem step0_SubKind_eq_NoSub (a : HashicorpRaft_v0.SubKind) :
    step0_SubKind a = HashicorpRaftShared.SubKind.NoSub ↔ a = HashicorpRaft_v0.SubKind.NoSub :=
  VeilChain.eq_iff_of_image step0_inv_SubKind_step0_SubKind step0_SubKind_NoSub a

@[chain_step0] theorem step0_inv_SubKind_eq_NoSub (b : HashicorpRaftShared.SubKind) :
    step0_inv_SubKind b = HashicorpRaft_v0.SubKind.NoSub ↔ b = HashicorpRaftShared.SubKind.NoSub :=
  VeilChain.eq_iff_of_image step0_SubKind_step0_inv_SubKind step0_inv_SubKind_NoSub b

@[chain_step0] theorem step0_inv_SubKind_eq_NoSub' (b : HashicorpRaftShared.SubKind) :
    HashicorpRaft_v0.SubKind.NoSub = step0_inv_SubKind b ↔ HashicorpRaftShared.SubKind.NoSub = b :=
  eq_comm.trans ((step0_inv_SubKind_eq_NoSub b).trans eq_comm)

@[chain_step0] theorem step0_role_forall {t : Type} [HashicorpRaft_v0.role_EnumClass t] (p : HashicorpRaftShared.role → Prop) :
    (∀ x, p x) ↔ ∀ x : t, p (step0_role x) :=
  VeilChain.forall_of_rightInverse step0_role_step0_inv_role p

@[chain_step0] theorem step0_role_exists {t : Type} [HashicorpRaft_v0.role_EnumClass t] (p : HashicorpRaftShared.role → Prop) :
    (∃ x, p x) ↔ ∃ x : t, p (step0_role x) :=
  VeilChain.exists_of_rightInverse step0_role_step0_inv_role p

@[chain_step0] theorem step0_EntryKind_forall  (p : HashicorpRaftShared.EntryKind → Prop) :
    (∀ x, p x) ↔ ∀ x : HashicorpRaft_v0.EntryKind, p (step0_EntryKind x) :=
  VeilChain.forall_of_rightInverse step0_EntryKind_step0_inv_EntryKind p

@[chain_step0] theorem step0_EntryKind_exists  (p : HashicorpRaftShared.EntryKind → Prop) :
    (∃ x, p x) ↔ ∃ x : HashicorpRaft_v0.EntryKind, p (step0_EntryKind x) :=
  VeilChain.exists_of_rightInverse step0_EntryKind_step0_inv_EntryKind p

@[chain_step0] theorem step0_MsgKind_forall  (p : HashicorpRaftShared.MsgKind → Prop) :
    (∀ x, p x) ↔ ∀ x : HashicorpRaft_v0.MsgKind, p (step0_MsgKind x) :=
  VeilChain.forall_of_rightInverse step0_MsgKind_step0_inv_MsgKind p

@[chain_step0] theorem step0_MsgKind_exists  (p : HashicorpRaftShared.MsgKind → Prop) :
    (∃ x, p x) ↔ ∃ x : HashicorpRaft_v0.MsgKind, p (step0_MsgKind x) :=
  VeilChain.exists_of_rightInverse step0_MsgKind_step0_inv_MsgKind p

@[chain_step0] theorem step0_SubKind_forall  (p : HashicorpRaftShared.SubKind → Prop) :
    (∀ x, p x) ↔ ∀ x : HashicorpRaft_v0.SubKind, p (step0_SubKind x) :=
  VeilChain.forall_of_rightInverse step0_SubKind_step0_inv_SubKind p

@[chain_step0] theorem step0_SubKind_exists  (p : HashicorpRaftShared.SubKind → Prop) :
    (∃ x, p x) ↔ ∃ x : HashicorpRaft_v0.SubKind, p (step0_SubKind x) :=
  VeilChain.exists_of_rightInverse step0_SubKind_step0_inv_SubKind p

end Step0Maps

attribute [chain_step0_unfold] HashicorpRaft_v0.messages
attribute [chain_step0_unfold] HashicorpRaft_v1.messages
attribute [chain_step0_unfold] HashicorpRaft_v0.commitHistory
attribute [chain_step0_unfold] HashicorpRaft_v1.commitHistory
attribute [chain_step0_unfold] HashicorpRaft_v0.electionHistory
attribute [chain_step0_unfold] HashicorpRaft_v1.electionHistory
attribute [chain_step0_unfold] HashicorpRaft_v0.logTermAt
attribute [chain_step0_unfold] HashicorpRaft_v1.logTermAt
attribute [chain_step0_unfold] HashicorpRaft_v0.lastLogTermOf
attribute [chain_step0_unfold] HashicorpRaft_v1.lastLogTermOf
attribute [chain_step0_unfold] HashicorpRaft_v0.configIndex
attribute [chain_step0_unfold] HashicorpRaft_v1.configIndex
attribute [chain_step0_unfold] HashicorpRaft_v0.lastConfigIndex
attribute [chain_step0_unfold] HashicorpRaft_v1.lastConfigIndex
attribute [chain_step0_unfold] HashicorpRaft_v0.previousConfigIndex
attribute [chain_step0_unfold] HashicorpRaft_v1.previousConfigIndex
attribute [chain_step0_unfold] HashicorpRaft_v0.configAt
attribute [chain_step0_unfold] HashicorpRaft_v1.configAt
attribute [chain_step0_unfold] HashicorpRaft_v0.mergeEntries
attribute [chain_step0_unfold] HashicorpRaft_v1.mergeEntries
attribute [chain_step0_unfold] HashicorpRaft_v0.isPrefixSeq
attribute [chain_step0_unfold] HashicorpRaft_v1.isPrefixSeq
attribute [chain_step0_unfold] HashicorpRaft_v0.agreeQuorum
attribute [chain_step0_unfold] HashicorpRaft_v1.agreeQuorum

#chain_step Step0Share : HashicorpRaft_v0 => HashicorpRaft_v1
  preserve [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains] from [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains]
  kind rename_enums
  state_map s => {
      currentTerm := s.currentTerm,
      votedFor := s.votedFor,
      votedForDef := s.votedForDef,
      logs := s.logs,
      pcRole := fun x0 => Step0Maps.step0_role (s.pcRole x0),
      commitIndex := s.commitIndex,
      nextIndex := s.nextIndex,
      matchIndex := s.matchIndex,
      votesGranted := s.votesGranted,
      networkMessages := s.networkMessages,
      leaseContact := s.leaseContact,
      diskBlocked := s.diskBlocked,
      committedConfig := s.committedConfig,
      committedConfigIndex := s.committedConfigIndex,
      latestConfigIndex := s.latestConfigIndex,
      latestConfig := s.latestConfig,
      persistedTerm := s.persistedTerm,
      persistedVoteTerm := s.persistedVoteTerm,
      persistedVotedFor := s.persistedVotedFor,
      persistedVotedForDef := s.persistedVotedForDef,
      pendingVoteDef := s.pendingVoteDef,
      pendingVoteCand := s.pendingVoteCand,
      pendingVoteTerm := s.pendingVoteTerm,
      elections := s.elections,
      commits := s.commits }
  theory_map th => {
      makeEntry := fun x0 x1 x2 x3 => th.makeEntry x0 (Step0Maps.step0_inv_EntryKind x1) x2 x3,
      entryTerm := th.entryTerm,
      entryKind := fun x0 => Step0Maps.step0_EntryKind (th.entryKind x0),
      entryConfig := th.entryConfig,
      entryValue := th.entryValue,
      makeMessage := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 => th.makeMessage (Step0Maps.step0_inv_MsgKind x0) (Step0Maps.step0_inv_SubKind x1) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13,
      mtype := fun x0 => Step0Maps.step0_MsgKind (th.mtype x0),
      msubtype := fun x0 => Step0Maps.step0_SubKind (th.msubtype x0),
      mterm := th.mterm,
      mlastLogTerm := th.mlastLogTerm,
      mlastLogIndex := th.mlastLogIndex,
      mvoteGranted := th.mvoteGranted,
      mprevLogIndex := th.mprevLogIndex,
      mprevLogTerm := th.mprevLogTerm,
      mentries := th.mentries,
      mcommitIndex := th.mcommitIndex,
      msuccess := th.msuccess,
      mmatchIndex := th.mmatchIndex,
      msource := th.msource,
      mdest := th.mdest,
      makeElection := th.makeElection,
      eserver := th.eserver,
      eterm := th.eterm,
      eentries := th.eentries,
      makeCommit := th.makeCommit,
      cserver := th.cserver,
      cterm := th.cterm,
      centries := th.centries,
      setIndex := th.setIndex,
      setAt := th.setAt,
      firstNew := th.firstNew,
      latestConfigIdxIn := th.latestConfigIdxIn,
      allServers := th.allServers,
      isValue := th.isValue,
      NilValue := th.NilValue,
      nilServer := th.nilServer,
      emptyBag := th.emptyBag,
      insertMessage := th.insertMessage,
      removeMessage := th.removeMessage,
      multiplicity := th.multiplicity,
      sendVoteRequests := th.sendVoteRequests }
  action_map
    Timeout i => Timeout i
    HandleRequestVoteRequest_FollowerReject => HandleRequestVoteRequest_FollowerReject
    HandleRequestVoteRequest_Reject => HandleRequestVoteRequest_Reject
    HandleRequestVoteRequest_GrantSameTerm => HandleRequestVoteRequest_GrantSameTerm
    HandleRequestVoteRequest_GrantHigherTerm => HandleRequestVoteRequest_GrantHigherTerm
    CompletePersistVote i => CompletePersistVote i
    HandleRequestVoteResponse => HandleRequestVoteResponse
    BecomeLeader i => BecomeLeader i
    ClientRequest i v => ClientRequest i v
    ProposeConfigChange i s => ProposeConfigChange i s
    ReplicateEntries i j => ReplicateEntries i j
    SendHeartbeat i j => SendHeartbeat i j
    HandleAppendEntriesRequest => HandleAppendEntriesRequest
    HandleReplicateResponse => HandleReplicateResponse
    HandleHeartbeatResponse => HandleHeartbeatResponse
    AdvanceCommitIndex i => AdvanceCommitIndex i
    CheckLeaderLease i => CheckLeaderLease i
    DiskBlock i => DiskBlock i
    DiskUnblock i => DiskUnblock i
    Crash i => Crash i
    LoseMessage => LoseMessage
    DropStaleMessage => DropStaleMessage
end
