import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `pbft.tla` (Heidi Howard, heidihoward/pbft-tlaplus
`b051d12f9ae0e6b6247f21c0cb34f305211e27e4`): the normal case, the checkpoints, the view change and the
Byzantine injections of `NextByz`, with the properties `SafetyInv` (`OneReplyInv /\ OneResultInv`) and
`CommittedInv`. The source is in `reference/`; the mapping and the encoding decisions are in
PORTING_NOTES.md.

* Replicas are the sort `replica` (`R`); `idx : replica → Int` is the replica's integer (the source's
  replicas are integers, and the primary of view `v` is `v % N`). `ByzR` is a constant finite set.
* `Tstamps == Nat \ {0}`, `SeqNums == Tstamps`, `Results == SeqNums`, and the digests and states
  (`Tstamps \union {0}`) are bounded, as in upstream's MCpbft.tla: they are the integers `0..MaxT`, the
  range of the injective `numOf` on the sort `num` (`Tstamps` is `1..MaxT`). `Views == Nat` is
  `0..MaxView`, the range of `viewOf` on the sort `vw`.
* Flat messages (pre-prepare, prepare, commit, reply, checkpoint) are relations keyed by their fields; a
  replica's log `mlogs[i].x` is a relation with the replica as its first argument.
  `msgs.request = [t : Tstamps]` never changes and is not a field.
* Messages that are values inside other messages are record sorts with a constructor and field reads
  (`mkVC`, `vcV`, …), whose laws say the reads recover the arguments and a record is its fields: a
  message is its content, so two messages with the same content are one message. These are the
  checkpoint message (`ckMsg`), the prepare proof (`prf`: the pre-prepare and the senders of its
  prepares), the view-change message (`vcMsg`), the pre-prepare (`ppMsg`) and the new-view message
  (`nvMsg`). Sets of view-change and new-view messages are Veil's `TSet`s, whose members the
  executable model visits (`msgs.viewchange`, `msgs.newview` and `mlogs[i].viewchange` are such sets);
  the other sets of records are `TLA.FinSet`s, as are the sets of replicas.
* `Cardinality` of a set of flat messages that differ only in their sender is that of the senders, a
  `replicaSet` (`TLA.FinSet`) chosen by its members. -/
veil module PbftConcrete

type replica
type replicaSet
type num
type vw
-- Checkpoint messages [n, d, i]; prepare proofs [preprepare, prepare] as the pre-prepare
-- [v, p, n, d] and the senders of the prepares; view-change messages [v, n, c, p, i]; pre-prepare
-- messages [v, p, n, d]; new-view messages [v, vc, o, p]. Each with its finite sets.
type ckMsg
type ckSet
type prf
type prfSet
type vcMsg
type vcSet
type ppMsg
type ppSet
type nvMsg
type nvSet
instantiate rs : TLA.FinSet replica replicaSet
instantiate cks : TLA.FinSet ckMsg ckSet
instantiate prs : TLA.FinSet prf prfSet
instantiate vcs : TSet vcMsg vcSet
instantiate pps : TLA.FinSet ppMsg ppSet
instantiate nvs : TSet nvMsg nvSet
open TLA

-- CONSTANT R, ByzR, Checkpoints; N == Cardinality(R), F == (N - 1) \div 3
immutable individual AllR : replicaSet
immutable individual ByzR : replicaSet
immutable relation Checkpoints : num → Bool
immutable individual nN : Int
immutable individual fF : Int
-- The replica's integer.
immutable function idx : replica → Int
-- Tstamps \union {0} = 0..MaxT and Views = 0..MaxView, through the index sorts.
immutable individual MaxT : Int
immutable function numOf : num → Int
immutable individual MaxView : Int
immutable function viewOf : vw → Int
-- `\union` on sets of replicas: `TLA.FinSet` has no union operation.
immutable function setUnion : replicaSet → replicaSet → replicaSet

-- Record sorts: a constructor and the field reads.
-- CheckpointMessages == [n : SeqNums, d : StateDigests, i : R]
immutable function mkCk : num → num → replica → ckMsg
immutable function ckN : ckMsg → num
immutable function ckD : ckMsg → num
immutable function ckI : ckMsg → replica
-- PrepareProof == [preprepare : PrePrepareMessages, prepare : SUBSET PrepareMessages]. Every proof
-- the source builds (`Pm`, `InjectViewChange` under `ValidPrepareProof`) has prepares with the
-- pre-prepare's v, n and d, so `prepare` is the set of their senders: `mkPrf v p n d senders`.
immutable function mkPrf : vw → replica → num → num → replicaSet → prf
immutable function prfV : prf → vw
immutable function prfP : prf → replica
immutable function prfN : prf → num
immutable function prfD : prf → num
immutable function prfS : prf → replicaSet
-- ViewChangeMessages == [v : Views, n : SeqNums \union {0}, c : SUBSET CheckpointMessages,
--                        p : SUBSET PrepareProof, i : R]
immutable function mkVC : vw → num → ckSet → prfSet → replica → vcMsg
immutable function vcV : vcMsg → vw
immutable function vcN : vcMsg → num
immutable function vcC : vcMsg → ckSet
immutable function vcP : vcMsg → prfSet
immutable function vcI : vcMsg → replica
-- PrePrepareMessages == [v : Views, p : R, n : SeqNums, d : RequestDigests], as values (the `o` of a
-- new-view message).
immutable function mkPP : vw → replica → num → num → ppMsg
immutable function ppV : ppMsg → vw
immutable function ppP : ppMsg → replica
immutable function ppN : ppMsg → num
immutable function ppD : ppMsg → num
-- NewViewMessages == [v : Views, vc : SUBSET ViewChangeMessages, o : SUBSET PrePrepareMessages, p : R]
immutable function mkNV : vw → vcSet → ppSet → replica → nvMsg
immutable function nvV : nvMsg → vw
immutable function nvVC : nvMsg → vcSet
immutable function nvO : nvMsg → ppSet
immutable function nvP : nvMsg → replica

-- VARIABLE msgs: msgs.preprepare ∋ [v |-> v, p |-> p, n |-> n, d |-> d] is `msgsPP v p n d`;
-- msgs.prepare and msgs.commit ∋ [v, i, n, d]; msgs.reply ∋ [v, i, t, r];
-- msgs.checkpoint ∋ [n, d, i]; msgs.viewchange and msgs.newview are sets of records.
relation msgsPP : vw → replica → num → num → Bool
relation msgsPrep : vw → replica → num → num → Bool
relation msgsCommit : vw → replica → num → num → Bool
relation msgsReply : vw → replica → num → num → Bool
relation msgsCkpt : num → num → replica → Bool
individual msgsVC : vcSet
individual msgsNV : nvSet
-- VARIABLE mlogs: mlogs[i].request ∋ [t |-> t] is `logReq i t`; the other logs likewise.
-- mlogs[i].reply is never written in the source. mlogs[i].viewchange is `logVC i`.
relation logReq : replica → num → Bool
relation logPP : replica → vw → replica → num → num → Bool
relation logPrep : replica → vw → replica → num → num → Bool
relation logCommit : replica → vw → replica → num → num → Bool
relation logCkpt : replica → num → num → replica → Bool
function logVC : replica → vcSet
-- VARIABLE views, states, sCheckpoint, vChange
function views : replica → Int
function states : replica → Int
relation sCk : replica → num → num → replica → Bool
relation vChange : replica → Bool

#gen_state

-- ASSUME N = 3*F + 1, with F == (N - 1) \div 3 (the two together are N = 3F + 1).
assumption [N_card] nN = FinSet.card AllR
assumption [N_3F1] nN = 3 * fF + 1
-- Not in the source's ASSUME ("Note that if |ByzR| > F then the protocol is not guaranteed to be
-- safe"): the properties are false without it (PORTING_NOTES.md).
assumption [ByzR_le_F] FinSet.card ByzR ≤ fF
-- ASSUME ByzR \subseteq R holds as `replica` is R. ASSUME Checkpoints \subseteq SeqNums:
assumption [Checkpoints_SeqNums] ∀ n : num, Checkpoints n → 1 ≤ numOf n

-- The encoding: `replica` is R (`AllR`), with the integers 0..N-1 (the paper's identification of
-- replicas, and the only replicas that can be primary under `v % N`); `num` indexes 0..MaxT and `vw`
-- indexes 0..MaxView one to one.
assumption [AllR_all] ∀ q : replica, FinSet.mem q AllR
assumption [idx_range] ∀ q : replica, 0 ≤ idx q ∧ idx q < nN
assumption [idx_injective] ∀ q r : replica, idx q = idx r → q = r
assumption [MaxT_pos] 1 ≤ MaxT
assumption [numOf_range] ∀ n : num, 0 ≤ numOf n ∧ numOf n ≤ MaxT
assumption [numOf_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxT → ∃ n : num, numOf n = x
assumption [numOf_injective] ∀ n m : num, numOf n = numOf m → n = m
assumption [MaxView_nonneg] 0 ≤ MaxView
assumption [viewOf_range] ∀ v : vw, 0 ≤ viewOf v ∧ viewOf v ≤ MaxView
assumption [viewOf_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxView → ∃ v : vw, viewOf v = x
assumption [viewOf_injective] ∀ v w : vw, viewOf v = viewOf w → v = w

-- TLA+ finite sets of replicas: extensionality, the members of `\cap` and `\union`, and the
-- cardinality laws that `TLA.LawfulTSet` states for TLA+'s finite sets.
assumption [set_extensional] ∀ (a b : replicaSet), (∀ x : replica, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [set_inter] ∀ (x : replica) (a b : replicaSet), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [set_union] ∀ (x : replica) (a b : replicaSet), FinSet.mem x (setUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [set_card_nonneg] ∀ s : replicaSet, 0 ≤ FinSet.card s
assumption [set_card_zero] ∀ s : replicaSet, FinSet.card s = 0 ↔ ∀ x : replica, ¬ FinSet.mem x s
assumption [set_card_union] ∀ (a b : replicaSet),
  FinSet.card (setUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_subset] ∀ (a b : replicaSet),
  (∀ x : replica, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b
-- The sets of checkpoint messages, prepare proofs and pre-prepares are TLA+ sets: their members
-- determine them.
assumption [ckSet_extensional] ∀ (a b : ckSet), (∀ x : ckMsg, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [prfSet_extensional] ∀ (a b : prfSet), (∀ x : prf, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [ppSet_extensional] ∀ (a b : ppSet), (∀ x : ppMsg, FinSet.mem x a = FinSet.mem x b) → a = b

-- The record sorts: the reads recover the constructor's arguments, and a record is its fields.
assumption [ck_fields] ∀ (n d : num) (j : replica), ckN (mkCk n d j) = n ∧ ckD (mkCk n d j) = d ∧
  ckI (mkCk n d j) = j
assumption [ck_eta] ∀ x : ckMsg, mkCk (ckN x) (ckD x) (ckI x) = x
assumption [prf_fields] ∀ (v : vw) (p : replica) (n d : num) (s : replicaSet),
  prfV (mkPrf v p n d s) = v ∧ prfP (mkPrf v p n d s) = p ∧ prfN (mkPrf v p n d s) = n ∧
  prfD (mkPrf v p n d s) = d ∧ prfS (mkPrf v p n d s) = s
assumption [prf_eta] ∀ x : prf, mkPrf (prfV x) (prfP x) (prfN x) (prfD x) (prfS x) = x
assumption [vc_fields] ∀ (v : vw) (n : num) (c : ckSet) (p : prfSet) (i : replica),
  vcV (mkVC v n c p i) = v ∧ vcN (mkVC v n c p i) = n ∧ vcC (mkVC v n c p i) = c ∧
  vcP (mkVC v n c p i) = p ∧ vcI (mkVC v n c p i) = i
assumption [vc_eta] ∀ m : vcMsg, mkVC (vcV m) (vcN m) (vcC m) (vcP m) (vcI m) = m
assumption [pp_fields] ∀ (v : vw) (p : replica) (n d : num),
  ppV (mkPP v p n d) = v ∧ ppP (mkPP v p n d) = p ∧ ppN (mkPP v p n d) = n ∧ ppD (mkPP v p n d) = d
assumption [pp_eta] ∀ x : ppMsg, mkPP (ppV x) (ppP x) (ppN x) (ppD x) = x
assumption [nv_fields] ∀ (v : vw) (vc : vcSet) (o : ppSet) (p : replica),
  nvV (mkNV v vc o p) = v ∧ nvVC (mkNV v vc o p) = vc ∧ nvO (mkNV v vc o p) = o ∧ nvP (mkNV v vc o p) = p
assumption [nv_eta] ∀ m : nvMsg, mkNV (nvV m) (nvVC m) (nvO m) (nvP m) = m

-- Init: msgs.request = [t : Tstamps] (not a field), every other set empty, views and states 0,
-- sCheckpoint empty, vChange FALSE.
after_init {
  msgsPP V P N D := false
  msgsPrep V P N D := false
  msgsCommit V P N D := false
  msgsReply V P N D := false
  msgsCkpt N D P := false
  msgsVC := vcs.empty
  msgsNV := nvs.empty
  logReq P N := false
  logPP Q V P N D := false
  logPrep Q V P N D := false
  logCommit Q V P N D := false
  logCkpt Q N D P := false
  logVC P := vcs.empty
  views P := (0 : Int)
  states P := (0 : Int)
  sCk Q N D P := false
  vChange P := false
}

-- Next == \E i \in R: PrePrepare(i) \/ ... : one action per disjunct, with the parameter i.
-- h(i) == Max0({m.n: m \in sCheckpoint[i]}): `hN`, the n of the stable checkpoint or 0 (every
-- checkpoint message has n \in SeqNums, so n >= 1).
-- NextN(i) == Max0({m.n: m \in mlogs[i].preprepare}) + 1, likewise.

-- PrePrepare(i) ==
--     /\ i = views[i] % N
--     /\ NextN(i) \in SeqNums
--     /\ \E m \in (msgs.request \ mlogs[i].request) :
--         /\ msgs' = [msgs EXCEPT !.preprepare = @ \cup {[v |-> views[i], p |-> i, n |-> NextN(i), d |-> RequestDigest(m)]}]
--         /\ mlogs' = [mlogs EXCEPT ![i].preprepare = @ \cup {[...]}, ![i].request = @ \cup {m}]
--         /\ UNCHANGED <<views, states, sCheckpoint, vChange>>
action PrePrepare (i : replica) {
  require idx i = views i % nN
  let mx : num :| (∀ (v : vw) (p : replica) (n d : num), logPP i v p n d → numOf n ≤ numOf mx) ∧
    (numOf mx = 0 ∨ ∃ (v : vw) (p : replica) (d : num), logPP i v p mx d)
  require numOf mx + 1 ≤ MaxT
  let nx : num :| numOf nx = numOf mx + 1
  let t : num :| 1 ≤ numOf t ∧ ¬ logReq i t
  let vI : vw :| viewOf vI = views i
  msgsPP vI i nx t := true
  logPP i vI i nx t := true
  logReq i t := true
}

-- Prepare(i) ==
--     /\ i /= views[i] % N
--     /\ ~vChange[i]
--     /\ \E m \in msgs.preprepare, rm \in mlogs[i].request :
--         /\ m.d = RequestDigest(rm)
--         /\ m.p = m.v % N
--         /\ m.v = views[i]
--         /\ m.n > h(i)
--         /\ m.n <= h(i) + k
--         /\ \A mpp \in mlogs[i].preprepare :
--             /\ mpp.v = m.v
--             /\ mpp.n = m.n
--             => mpp.d = m.d
--         /\ msgs' = [msgs EXCEPT !.prepare = @ \cup {[v |-> m.v, n |-> m.n, i |-> i, d |-> m.d]}]
--         /\ mlogs' = [mlogs EXCEPT ![i].request = @ \cup {rm}, ![i].preprepare = @ \cup {m},
--                                   ![i].prepare = @ \cup {[v |-> m.v, n |-> m.n, i |-> i, d |-> m.d]}]
--     /\ UNCHANGED <<views, states, sCheckpoint, vChange>>
-- The `=>` stands at the column of the bullets, so it ends the junction list, whose conjunction is
-- its antecedent: (mpp.v = m.v /\ mpp.n = m.n) => mpp.d = m.d (TLC evaluates it so; PORTING_NOTES.md).
-- k == 10.
action Prepare (i : replica) {
  require idx i ≠ views i % nN
  require ¬ vChange i
  let hN : num :| (∀ (n d : num) (q : replica), sCk i n d q → numOf n ≤ numOf hN) ∧
    (numOf hN = 0 ∨ ∃ (d : num) (q : replica), sCk i hN d q)
  let v : vw :| viewOf v = views i
  let d : num :| logReq i d
  let p : replica :| idx p = viewOf v % nN
  let n : num :| msgsPP v p n d ∧ numOf n > numOf hN ∧ numOf n ≤ numOf hN + 10
  require ∀ (mv : vw) (mp : replica) (mn md : num), logPP i mv mp mn md → mv = v ∧ mn = n → md = d
  msgsPrep v i n d := true
  logPP i v p n d := true
  logPrep i v i n d := true
}

-- AcceptPrepare(i) ==
--     /\ ~vChange[i]
--     /\ \E m \in msgs.prepare :
--         /\ m.v = views[i] /\ m.n > h(i) /\ m.n <= h(i) + k
--         /\ mlogs' = [mlogs EXCEPT ![i].prepare = @ \cup {m}]
--     /\ UNCHANGED <<msgs, views, states, sCheckpoint, vChange>>
action AcceptPrepare (i : replica) {
  require ¬ vChange i
  let hN : num :| (∀ (n d : num) (q : replica), sCk i n d q → numOf n ≤ numOf hN) ∧
    (numOf hN = 0 ∨ ∃ (d : num) (q : replica), sCk i hN d q)
  let v : vw :| viewOf v = views i
  let n : num :| numOf n > numOf hN ∧ numOf n ≤ numOf hN + 10
  let j : replica :| ∃ d : num, msgsPrep v j n d
  let d : num :| msgsPrep v j n d
  logPrep i v j n d := true
}

-- Prepared(m,v,n,i) ==
--     /\ m \in mlogs[i].request
--     /\ \E ppm \in mlogs[i].preprepare: ppm.v = v /\ ppm.d = RequestDigest(m) /\ ppm.n = n
--     /\ Cardinality({pm \in mlogs[i].prepare: pm.v = v /\ pm.d = RequestDigest(m) /\ pm.n = n}) >= 2*F
-- The prepares of the set differ only in their sender: its cardinality is that of the senders.
ghost relation Prepared (t : num) (v : vw) (n : num) (i : replica) :=
  logReq i t ∧ (∃ p : replica, logPP i v p n t) ∧
    ∀ s : replicaSet, (∀ q : replica, FinSet.mem q s ↔ logPrep i v q n t) → FinSet.card s ≥ 2 * fF

-- CommittedLocal(m,v,n,i) ==
--     /\ Prepared(m,v,n,i)
--     /\ Cardinality({cm \in mlogs[i].commit: cm.v = v /\ cm.d = RequestDigest(m) /\ cm.n = n}) >= 2*F + 1
ghost relation CommittedLocal (t : num) (v : vw) (n : num) (i : replica) :=
  Prepared t v n i ∧
    ∀ s : replicaSet, (∀ q : replica, FinSet.mem q s ↔ logCommit i v q n t) → FinSet.card s ≥ 2 * fF + 1

-- Commit(i) ==
--     /\ ~vChange[i]
--     /\ \E m \in mlogs[i].request, n \in SeqNums, v \in Views :
--         /\ Prepared(m,v,n,i)
--         /\ msgs' = [msgs EXCEPT !.commit = @ \cup {[v |-> v, n |-> n, i |-> i, d |-> RequestDigest(m)]}]
--         /\ mlogs' = [mlogs EXCEPT ![i].commit = @ \cup {[v |-> v, n |-> n, i |-> i, d |-> RequestDigest(m)]}]
--     /\ UNCHANGED <<views, states, sCheckpoint, vChange>>
action Commit (i : replica) {
  require ¬ vChange i
  let t : num :| logReq i t
  let v : vw :| ∃ (p : replica) (n : num), logPP i v p n t
  let n : num :| 1 ≤ numOf n ∧ ∃ p : replica, logPP i v p n t
  let pv : replicaSet :| ∀ q : replica, FinSet.mem q pv ↔ logPrep i v q n t
  require FinSet.card pv ≥ 2 * fF
  msgsCommit v i n t := true
  logCommit i v i n t := true
}

-- AcceptCommit(i) ==
--     /\ ~vChange[i]
--     /\ \E m \in msgs.commit: m.v = views[i] /\ mlogs' = [mlogs EXCEPT ![i].commit = @ \cup {m}]
--     /\ UNCHANGED <<msgs, views, states, sCheckpoint, vChange>>
action AcceptCommit (i : replica) {
  require ¬ vChange i
  let v : vw :| viewOf v = views i
  let j : replica :| ∃ (n d : num), msgsCommit v j n d
  let n : num :| ∃ d : num, msgsCommit v j n d
  let d : num :| msgsCommit v j n d
  logCommit i v j n d := true
}

-- ExecuteNoCheckpoint(i) ==
--     /\ ~vChange[i]
--     /\ \E m \in mlogs[i].request : \E n \in SeqNums, v \in Views :
--             /\ CommittedLocal(m,v,n,i)
--             /\ states[i] = n - 1
--             /\ n \notin Checkpoints
--             /\ msgs' = [msgs EXCEPT !.reply = @ \cup {[v |-> v, t |-> m.t, i |-> i, r |-> n]}]
--             /\ states' = [states EXCEPT ![i] = n]
--     /\ UNCHANGED <<mlogs, views, sCheckpoint, vChange>>
action ExecuteNoCheckpoint (i : replica) {
  require ¬ vChange i
  let n : num :| numOf n = states i + 1
  require ¬ Checkpoints n
  let t : num :| logReq i t ∧ ∃ (v : vw) (p : replica), logPP i v p n t
  let v : vw :| ∃ p : replica, logPP i v p n t
  let pv : replicaSet :| ∀ q : replica, FinSet.mem q pv ↔ logPrep i v q n t
  require FinSet.card pv ≥ 2 * fF
  let cm : replicaSet :| ∀ q : replica, FinSet.mem q cm ↔ logCommit i v q n t
  require FinSet.card cm ≥ 2 * fF + 1
  msgsReply v i t n := true
  states i := numOf n
}

-- ExecuteAndCheckpoint(i): as ExecuteNoCheckpoint with n \in Checkpoints, and
--     msgs' also adds [n |-> n, d |-> StateDigest(n), i |-> i] to msgs.checkpoint,
--     mlogs' = [mlogs EXCEPT ![i].checkpoint = @ \cup {[n |-> n, d |-> StateDigest(n), i |-> i]}]
-- StateDigest(s) == s.
action ExecuteAndCheckpoint (i : replica) {
  require ¬ vChange i
  let n : num :| numOf n = states i + 1
  require Checkpoints n
  let t : num :| logReq i t ∧ ∃ (v : vw) (p : replica), logPP i v p n t
  let v : vw :| ∃ p : replica, logPP i v p n t
  let pv : replicaSet :| ∀ q : replica, FinSet.mem q pv ↔ logPrep i v q n t
  require FinSet.card pv ≥ 2 * fF
  let cm : replicaSet :| ∀ q : replica, FinSet.mem q cm ↔ logCommit i v q n t
  require FinSet.card cm ≥ 2 * fF + 1
  msgsReply v i t n := true
  msgsCkpt n n i := true
  logCkpt i n n i := true
  states i := numOf n
}

-- UnstableCheckpoint(i) ==
--     /\ \E m \in msgs.checkpoint :
--         /\ m.n > h(i)
--         /\ Cardinality({mc \in mlogs[i].checkpoint : mc.n = m.n /\ mc.d = m.d} \union {m}) < 2*F + 1
--         /\ mlogs' = [mlogs EXCEPT ![i].checkpoint = @ \cup {m}]
--     /\ UNCHANGED <<msgs, views, states, sCheckpoint, vChange>>
action UnstableCheckpoint (i : replica) {
  let hN : num :| (∀ (n d : num) (q : replica), sCk i n d q → numOf n ≤ numOf hN) ∧
    (numOf hN = 0 ∨ ∃ (d : num) (q : replica), sCk i hN d q)
  let n : num :| numOf n > numOf hN ∧ ∃ (d : num) (j : replica), msgsCkpt n d j
  let d : num :| ∃ j : replica, msgsCkpt n d j
  let j : replica :| msgsCkpt n d j
  let cs : replicaSet :| ∀ q : replica, FinSet.mem q cs ↔ logCkpt i n d q ∨ q = j
  require FinSet.card cs < 2 * fF + 1
  logCkpt i n d j := true
}

-- StableCheckpoint(i) ==
--     /\ \E m \in msgs.checkpoint :
--         /\ Cardinality({mc \in mlogs[i].checkpoint : mc.n = m.n /\ mc.d = m.d} \union {m}) = 2*F + 1
--         /\ states[i] >= m.n
--         /\ mlogs' = [mlogs EXCEPT ![i].preprepare = {mpp \in @ : mpp.n > m.n},
--                                   ![i].prepare = {mp \in @ : mp.n > m.n},
--                                   ![i].commit = {mc \in @ : mc.n > m.n},
--                                   ![i].checkpoint = {mc \in @ : mc.n > m.n}]
--         /\ sCheckpoint' = [sCheckpoint EXCEPT ![i] = {mc \in mlogs[i].checkpoint : mc.n = m.n /\ mc.d = m.d} \union {m}]
--     /\ UNCHANGED <<msgs, views, states, vChange>>
action StableCheckpoint (i : replica) {
  let n : num :| numOf n ≤ states i ∧ ∃ (d : num) (j : replica), msgsCkpt n d j
  let d : num :| ∃ j : replica, msgsCkpt n d j
  let j : replica :| msgsCkpt n d j
  let cs : replicaSet :| ∀ q : replica, FinSet.mem q cs ↔ logCkpt i n d q ∨ q = j
  require FinSet.card cs = 2 * fF + 1
  -- sCheckpoint' reads the unprimed mlogs[i].checkpoint: before the log is pruned.
  sCk X N D Q := if X = i then (if N = n ∧ D = d ∧ (logCkpt i n d Q ∨ Q = j) then true else false)
    else sCk X N D Q
  logPP X V P N D := if logPP X V P N D ∧ (X ≠ i ∨ numOf N > numOf n) then true else false
  logPrep X V P N D := if logPrep X V P N D ∧ (X ≠ i ∨ numOf N > numOf n) then true else false
  logCommit X V P N D := if logCommit X V P N D ∧ (X ≠ i ∨ numOf N > numOf n) then true else false
  logCkpt X N D Q := if logCkpt X N D Q ∧ (X ≠ i ∨ numOf N > numOf n) then true else false
}

-- Castro & Liskov S4.4, the view change. This specification has no timers: a backup can always start
-- a view change.

-- PreparedAfterN(i,n) == {y \in mlogs[i].request \X Views \X SeqNums: y[3] > n /\ Prepared(y[1], y[2], y[3], i)}
-- Pm(m, v, n, i) == [preprepare |-> CHOOSE ppm \in mlogs[i].preprepare: ppm.v = v /\ ppm.n = n /\ ppm.d = RequestDigest(m),
--                    prepare |-> {pm \in mlogs[i].prepare: pm.v = v /\ pm.n = n /\ pm.d = RequestDigest(m)}]
-- `PmOf i n x`: x is Pm(e[1], e[2], e[3], i) for some e \in PreparedAfterN(i, n). The CHOOSE ranges over
-- pre-prepares that differ only in their primary; TLC takes the least, which is what PmOf takes.
ghost relation PmOf (i : replica) (hN : num) (x : prf) :=
  numOf (prfN x) > numOf hN ∧ 1 ≤ numOf (prfN x) ∧ Prepared (prfD x) (prfV x) (prfN x) i ∧
    logPP i (prfV x) (prfP x) (prfN x) (prfD x) ∧
    (∀ p : replica, logPP i (prfV x) p (prfN x) (prfD x) → idx (prfP x) ≤ idx p) ∧
    (∀ q : replica, FinSet.mem q (prfS x) ↔ logPrep i (prfV x) q (prfN x) (prfD x))

-- ValidCheckpointProof(cp, n) ==
--     \/ /\ n = 0 /\ cp = {}
--     \/ /\ n /= 0 /\ Cardinality(cp) = 2*F + 1
--        /\ \E d \in StateDigests: \A m \in cp: m.n = n /\ m.d = StateDigest(n)
ghost relation ValidCheckpointProof (c : ckSet) (n : num) :=
  (numOf n = 0 ∧ ∀ x : ckMsg, ¬ FinSet.mem x c) ∨
    (numOf n ≠ 0 ∧ FinSet.card c = 2 * fF + 1 ∧
      ∃ _d : num, ∀ x : ckMsg, FinSet.mem x c → ckN x = n ∧ ckD x = n)

-- ValidPrepareProof(pp, n_min) == \E v \in Views, n \in SeqNums, d \in RequestDigests:
--     /\ n > n_min /\ pp.preprepare.v = v /\ pp.preprepare.p = v % N /\ pp.preprepare.n = n
--     /\ pp.preprepare.d = d /\ Cardinality(pp.prepare) = 2*F
--     /\ \A ppm \in pp.prepare: ppm.v = v /\ ppm.n = n /\ ppm.d = d
-- The prepares of a proof match its pre-prepare by construction, and are as many as their senders.
ghost relation ValidPrepareProof (x : prf) (nmin : num) :=
  1 ≤ numOf (prfN x) ∧ numOf (prfN x) > numOf nmin ∧ idx (prfP x) = viewOf (prfV x) % nN ∧
    FinSet.card (prfS x) = 2 * fF

-- ValidViewChange(m,v) == m.v = v /\ ValidCheckpointProof(m.c, m.n) /\ \A pp \in m.p: ValidPrepareProof(pp, m.n)
ghost relation ValidViewChange (m : vcMsg) (v : vw) :=
  vcV m = v ∧ ValidCheckpointProof (vcC m) (vcN m) ∧ ∀ x : prf, FinSet.mem x (vcP m) → ValidPrepareProof x (vcN m)

-- GetDigest(ppms, sn) == IF {ppm \in ppms: ppm.n = sn} = {} THEN 0 ELSE (CHOOSE ppm \in ppms: ppm.n = sn).d
-- where ppms == UNION {{pp.preprepare: pp \in vcm.p}: vcm \in V}. CHOOSE is TLC's: the least record,
-- records ordered by view first (PORTING_NOTES.md), then primary, then digest. `PPBefore a b`: the
-- pre-prepare of proof a comes no later than that of proof b, for the same sequence number.
ghost relation PPBefore (a b : prf) :=
  viewOf (prfV a) < viewOf (prfV b) ∨
    (prfV a = prfV b ∧ (idx (prfP a) < idx (prfP b) ∨ (prfP a = prfP b ∧ numOf (prfD a) ≤ numOf (prfD b))))

ghost relation DigestIs (V : vcSet) (sn d : num) :=
  ((¬ ∃ vc : vcMsg, vc ∈ V ∧ ∃ x : prf, FinSet.mem x (vcP vc) ∧ prfN x = sn) ∧ numOf d = 0) ∨
    (∃ vc : vcMsg, vc ∈ V ∧ ∃ x : prf, FinSet.mem x (vcP vc) ∧ prfN x = sn ∧ prfD x = d ∧
      ∀ vc' : vcMsg, vc' ∈ V → ∀ y : prf, FinSet.mem y (vcP vc') → prfN y = sn → PPBefore x y)

-- GenerateO(V,i,v) ==
--     LET mins == Max0(UNION {{cp.n: cp \in vcm.c}: vcm \in V})
--         ppms == UNION {{pp.preprepare: pp \in vcm.p}: vcm \in V}
--         maxs == Max0({ppm.n: ppm \in ppms})
--         apa == { j \in SeqNums : mins+1 <= j /\ j <= maxs} IN
--     {[v |-> v, p |-> i, n |-> sn, d |-> GetDigest(ppms,sn)] : sn \in apa }
-- `InO V i v x`: x \in GenerateO(V,i,v). For sn >= 1, mins + 1 <= sn is "every cp.n is below sn", and
-- sn <= maxs is "some ppm.n is at least sn".
ghost relation InO (V : vcSet) (i : replica) (v : vw) (x : ppMsg) :=
  ppV x = v ∧ ppP x = i ∧ 1 ≤ numOf (ppN x) ∧
    (∀ vc : vcMsg, vc ∈ V → ∀ c : ckMsg, FinSet.mem c (vcC vc) → numOf (ckN c) < numOf (ppN x)) ∧
    (∃ vc : vcMsg, vc ∈ V ∧ ∃ y : prf, FinSet.mem y (vcP vc) ∧ numOf (ppN x) ≤ numOf (prfN y)) ∧
    DigestIs V (ppN x) (ppD x)

-- GenerateViewChangeMsg(i) ==
--     LET n == Max0({m.n: m \in sCheckpoint[i]})
--     IN [v |-> views[i] + 1, n |-> n, c |-> sCheckpoint[i],
--         p |-> {Pm(e[1], e[2], e[3], i) : e \in PreparedAfterN(i, n)}, i |-> i]
-- ViewChange(i) ==
--     /\ i /= views[i] % N
--     /\ vChange' = [vChange EXCEPT ![i] = TRUE]
--     /\ msgs' = [msgs EXCEPT !.viewchange = @ \cup {GenerateViewChangeMsg(i)}]
--     /\ UNCHANGED <<mlogs, views, states, sCheckpoint>>
-- views[i] + 1 is a view of `vw`: TLC's model bounds the views (PORTING_NOTES.md).
action ViewChange (i : replica) {
  require idx i ≠ views i % nN
  let v1 : vw :| viewOf v1 = views i + 1
  let hN : num :| (∀ (n d : num) (q : replica), sCk i n d q → numOf n ≤ numOf hN) ∧
    (numOf hN = 0 ∨ ∃ (d : num) (q : replica), sCk i hN d q)
  let c : ckSet :| ∀ x : ckMsg, FinSet.mem x c ↔ sCk i (ckN x) (ckD x) (ckI x)
  let ps : prfSet :| ∀ x : prf, FinSet.mem x ps ↔ PmOf i hN x
  vChange i := true
  msgsVC := vcs.insert (mkVC v1 hN c ps i) msgsVC
}

-- AcceptViewChange(i) ==
--     /\ i = (views[i] + 1) % N
--     /\ \E m \in msgs.viewchange :
--         /\ ValidViewChange(m, views[i] + 1)
--         /\ Cardinality({vcm \in mlogs[i].viewchange : vcm.v = views[i] + 1}) < 2*F
--         /\ mlogs' = [mlogs EXCEPT ![i].viewchange = @ \cup {m}]
--     /\ UNCHANGED <<msgs, views, states, sCheckpoint, vChange>>
action AcceptViewChange (i : replica) {
  require idx i = (views i + 1) % nN
  let v1 : vw :| viewOf v1 = views i + 1
  let m : vcMsg :| m ∈ msgsVC
  require ValidViewChange m v1
  let lv : vcSet :| ∀ x : vcMsg, x ∈ lv ↔ x ∈ logVC i ∧ vcV x = v1
  require (vcs.count lv : Int) < 2 * fF
  logVC i := vcs.insert m (logVC i)
}

-- NewView(i) ==
--     /\ i = (views[i] + 1) % N
--     /\ Cardinality({m \in mlogs[i].viewchange : m.v = views[i] + 1}) = 2*F
--     /\ LET V == {m \in mlogs[i].viewchange : m.v = views[i] + 1} \cup {GenerateViewChangeMsg(i)}
--            O == GenerateO(V, i, views[i]+1) IN
--         /\ msgs' = [msgs EXCEPT !.newview = @ \cup {[v |-> views[i] + 1, vc |-> V, o |-> O, p |-> i]}]
--         /\ mlogs' = [mlogs EXCEPT ![i].preprepare = @ \cup O, ![i].viewchange = {}]
--     /\ views' = [views EXCEPT ![i] = views[i] + 1]
--     /\ vChange' = [vChange EXCEPT ![i] = FALSE]
--     /\ UNCHANGED <<states, sCheckpoint>>
-- GenerateViewChangeMsg(i) as in ViewChange.
action NewView (i : replica) {
  require idx i = (views i + 1) % nN
  let v1 : vw :| viewOf v1 = views i + 1
  let lv : vcSet :| ∀ x : vcMsg, x ∈ lv ↔ x ∈ logVC i ∧ vcV x = v1
  require (vcs.count lv : Int) = 2 * fF
  let hN : num :| (∀ (n d : num) (q : replica), sCk i n d q → numOf n ≤ numOf hN) ∧
    (numOf hN = 0 ∨ ∃ (d : num) (q : replica), sCk i hN d q)
  let c : ckSet :| ∀ x : ckMsg, FinSet.mem x c ↔ sCk i (ckN x) (ckD x) (ckI x)
  let ps : prfSet :| ∀ x : prf, FinSet.mem x ps ↔ PmOf i hN x
  let vv := vcs.insert (mkVC v1 hN c ps i) lv
  let o : ppSet :| ∀ x : ppMsg, FinSet.mem x o ↔ InO vv i v1 x
  msgsNV := nvs.insert (mkNV v1 vv o i) msgsNV
  logPP X V P N D := if logPP X V P N D ∨ (X = i ∧ FinSet.mem (mkPP V P N D) (o)) then true else false
  logVC i := vcs.empty
  views i := views i + 1
  vChange i := false
}

-- AcceptNewView(i) ==
--     \E m \in msgs.newview :
--         /\ m.v = views[i] + 1
--         /\ m.p = m.v % N
--         /\ \A vcm \in m.vc: ValidViewChange(vcm,m.v)
--         /\ Cardinality(m.vc) = 2*F +1
--         /\ m.o = GenerateO(m.vc, m.p, m.v)
--         /\ LET pms == {[v |-> ppm.v, n |-> ppm.n, i |-> i, d |-> ppm.d] : ppm \in m.o} IN
--             /\ mlogs' = [mlogs EXCEPT ![i].preprepare = @ \cup m.o, ![i].prepare = @ \cup pms]
--             /\ msgs' = [msgs EXCEPT !.prepare = @ \cup pms]
--     /\ views' = [views EXCEPT ![i] = views[i] + 1]
--     /\ vChange' = [vChange EXCEPT ![i] = FALSE]
--     /\ UNCHANGED <<states, sCheckpoint>>
action AcceptNewView (i : replica) {
  let m : nvMsg :| m ∈ msgsNV
  require viewOf (nvV m) = views i + 1
  require idx (nvP m) = viewOf (nvV m) % nN
  require ∀ x : vcMsg, x ∈ nvVC m → ValidViewChange x (nvV m)
  require (vcs.count (nvVC m) : Int) = 2 * fF + 1
  require ∀ x : ppMsg, FinSet.mem x (nvO m) ↔ InO (nvVC m) (nvP m) (nvV m) x
  logPP X V P N D := if logPP X V P N D ∨ (X = i ∧ FinSet.mem (mkPP V P N D) (nvO m)) then true else false
  logPrep X V J N D := if logPrep X V J N D ∨ (X = i ∧ J = i ∧ ∃ P : replica, FinSet.mem (mkPP V P N D) (nvO m))
    then true else false
  msgsPrep V J N D := if msgsPrep V J N D ∨ (J = i ∧ ∃ P : replica, FinSet.mem (mkPP V P N D) (nvO m)) then true else false
  views i := views i + 1
  vChange i := false
}

-- NextByz == Next \/ InjectMessage, InjectMessage == \E i \in ByzR : InjectPreprepare(i) \/ ...

-- InjectPreprepare(i) ==
--     /\ \E v \in Views, n \in SeqNums, d \in RequestDigests :
--         /\ i = v % N
--         /\ msgs' = [msgs EXCEPT !.preprepare = @ \cup {[v |-> v, p |-> i, n |-> n, d |-> d]}]
--     /\ UNCHANGED <<mlogs, views, states, sCheckpoint, vChange>>
action InjectPreprepare (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| idx i = viewOf v % nN
  let n : num :| 1 ≤ numOf n
  let d : num :| True
  msgsPP v i n d := true
}

-- InjectPrepare(i) == \E v \in Views, n \in SeqNums, d \in RequestDigests :
--     msgs' = [msgs EXCEPT !.prepare = @ \cup {[v |-> v, i |-> i, n |-> n, d |-> d]}]
action InjectPrepare (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| True
  let n : num :| 1 ≤ numOf n
  let d : num :| True
  msgsPrep v i n d := true
}

-- InjectCommit(i): likewise for msgs.commit.
action InjectCommit (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| True
  let n : num :| 1 ≤ numOf n
  let d : num :| True
  msgsCommit v i n d := true
}

-- InjectReply(i) == \E v \in Views, t \in Tstamps, r \in Results :
--     msgs' = [msgs EXCEPT !.reply = @ \cup {[v |-> v, t |-> t, i |-> i, r |-> r]}]
action InjectReply (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| True
  let t : num :| 1 ≤ numOf t
  let r : num :| 1 ≤ numOf r
  msgsReply v i t r := true
}

-- InjectCheckpoint(i) == \E n \in SeqNums, d \in StateDigests :
--     msgs' = [msgs EXCEPT !.checkpoint = @ \cup {[n |-> n, d |-> d, i |-> i]}]
action InjectCheckpoint (i : replica) {
  require FinSet.mem i ByzR
  let n : num :| 1 ≤ numOf n
  let d : num :| True
  msgsCkpt n d i := true
}

-- InjectViewChange(i) ==
--     /\ \E v \in Views, n \in (SeqNums \cup {0}),
--             c \in SUBSET msgs.checkpoint,
--             p \in SUBSET [preprepare : msgs.preprepare, prepare : SUBSET msgs.prepare] :
--         /\ ValidCheckpointProof(c, n)
--         /\ \A pp \in p: ValidPrepareProof(pp, n)
--         /\ msgs' = [msgs EXCEPT !.viewchange = @ \cup {[v |-> v, n |-> n, c |-> c, p |-> p, i |-> i]}]
--     /\ UNCHANGED <<mlogs, views, states, sCheckpoint, vChange>>
-- p's two conditions are taken together, for each proof.
action InjectViewChange (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| True
  let n : num :| True
  let c : ckSet :| ∀ x : ckMsg, FinSet.mem x c → msgsCkpt (ckN x) (ckD x) (ckI x)
  require ValidCheckpointProof c n
  let ps : prfSet :| ∀ x : prf, FinSet.mem x ps → (msgsPP (prfV x) (prfP x) (prfN x) (prfD x) ∧
    (∀ q : replica, FinSet.mem q (prfS x) → msgsPrep (prfV x) q (prfN x) (prfD x)) ∧ ValidPrepareProof x n)
  msgsVC := vcs.insert (mkVC v n c ps i) msgsVC
}

-- InjectNewView(i) ==
--     /\ \E v \in Views, vc \in SUBSET msgs.viewchange, o \in SUBSET msgs.preprepare :
--         /\ i = v % N
--         /\ \A vcm \in vc: ValidViewChange(vcm, v)
--         /\ o = GenerateO(vc, i, v)
--         /\ msgs' = [msgs EXCEPT !.newview = @ \cup {[v |-> v, vc |-> vc, o |-> o, p |-> i]}]
--     /\ UNCHANGED <<mlogs, views, states, sCheckpoint, vChange>>
-- vc's two conditions are taken together, for each view-change message; o is GenerateO's set, required
-- to be in msgs.preprepare.
action InjectNewView (i : replica) {
  require FinSet.mem i ByzR
  let v : vw :| idx i = viewOf v % nN
  let vc : vcSet :| ∀ x : vcMsg, x ∈ vc → x ∈ msgsVC ∧ ValidViewChange x v
  let o : ppSet :| ∀ x : ppMsg, FinSet.mem x o ↔ InO vc i v x
  require ∀ x : ppMsg, FinSet.mem x o → msgsPP (ppV x) (ppP x) (ppN x) (ppD x)
  msgsNV := nvs.insert (mkNV v vc o i) msgsNV
}

-- Decided(t,r) == Cardinality({rm.i: rm \in {m \in msgs.reply: m.t = t /\ m.r = r}}) >= F+1
ghost relation Decided (t r : num) :=
  ∃ s : replicaSet, (∀ q : replica, FinSet.mem q s ↔ ∃ v : vw, msgsReply v q t r) ∧ FinSet.card s ≥ fF + 1

-- SafetyInv == OneReplyInv /\ OneResultInv
-- OneReplyInv == \A t \in Tstamps : \A r1, r2 \in Results : Decided(t,r1) /\ Decided(t,r2) => r1 = r2
safety [OneReplyInv] ∀ (t r1 r2 : num), 1 ≤ numOf t → 1 ≤ numOf r1 → 1 ≤ numOf r2 →
  Decided t r1 → Decided t r2 → r1 = r2
-- OneResultInv == \A t1, t2 \in Tstamps : \A r \in Results : Decided(t1,r) /\ Decided(t2,r) => t1 = t2
safety [OneResultInv] ∀ (t1 t2 r : num), 1 ≤ numOf t1 → 1 ≤ numOf t2 → 1 ≤ numOf r →
  Decided t1 r → Decided t2 r → t1 = t2

-- Committed(m,v,n) == Cardinality({i \in (R \ ByzR) : Prepared(m,v,n,i) \/ h(i) >= n}) >= F+1
-- CommittedInv == \A m \in RequestMessages, v \in Views, n \in SeqNums, i \in (R \ ByzR):
--     CommittedLocal(m,v,n,i) => Committed(m,v,n)
-- h(i) >= n, for n >= 1: some message of sCheckpoint[i] has a sequence number >= n.
safety [CommittedInv] ∀ (t : num) (v : vw) (n : num) (i : replica), 1 ≤ numOf t → 1 ≤ numOf n →
  ¬ FinSet.mem i ByzR → CommittedLocal t v n i →
    ∃ s : replicaSet, (∀ q : replica, FinSet.mem q s ↔ ¬ FinSet.mem q ByzR ∧
      (Prepared t v n q ∨ ∃ (k d : num) (j : replica), sCk q k d j ∧ numOf k ≥ numOf n)) ∧
      FinSet.card s ≥ fF + 1

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PbftConcrete
