import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive monitorT | Mq | Mw | Mr | Mmu
inductive pcT | PcNew | PcIdle | PcCall | PcFilledReturn | PcUnsafeEnd | PcAnnounce
  | PcAnnounced | PcWaitQ | PcOfferEnter | PcOffer | PcOfferFlushed
  | PcOffered | PcAwaitEnter | PcAwait | PcWaitW | PcFillReady
  | PcTakeEnter | PcTake | PcFilled | PcRun | PcWait | PcExit | PcExited
  | PcPublished | PcFinish | PcFinishMu | PcFinishEnd | PcFinishWriter
  | PcFinishReader | PcFinishReaderEnd | PcFinishCleaner | PcSuspend
  | PcBarrier | PcBarrierDone | PcBarrierMu | PcWaitMu | PcRecheck
  | PcCheckpoint | PcCommit
inductive opT | OpNone | OpPut | OpGet | OpPeek | OpUnsafePut
inductive kindT | KNone | KLoad | KCache | KLoadDone | KCacheHit | KCacheMiss
  | KFinished | KWait | KDone
inductive stageT | SInitialStates | SGet | SGot | SEmpty | SPut | SAppend | SPutReturn
  | SFinish | SSuspend | SSuspending | SCheckpoint | SResume | SDone
open monitorT pcT opT kindT stageT

variable {thread threadSet : Type} [TLA.FinSet thread threadSet]
variable (pc : thread → pcT) (op : thread → opT) (kind : thread → kindT) (stage : thread → stageT)
variable (owner : monitorT → thread) (ownerSet : monitorT → Prop) (waiters : monitorT → thread → Prop)
variable (result : thread → Prop) (isClient : thread → Prop)
variable (counted workers : threadSet) (writerFile : Int) (writerDone finish stop : Prop)
variable (mainT writerT readerT cleanerT : thread)

theorem split_DQMain_initialStates :
  (stage mainT = SInitialStates →
    (pc mainT = PcIdle ∨ pc mainT = PcCall) ∧ (pc mainT = PcCall → op mainT = OpPut)) ↔
  ((stage mainT = SInitialStates → (pc mainT = PcIdle ∨ pc mainT = PcCall)) ∧
  (stage mainT = SInitialStates → pc mainT = PcCall → op mainT = OpPut)) := by
  grind

theorem split_DQMain_append :
  (stage mainT = SAppend → (pc mainT = PcOfferEnter ∨ pc mainT = PcOffer ∨ pc mainT = PcOfferFlushed ∨ pc mainT = PcOffered ∨ pc mainT = PcCall) ∧ op mainT = OpPut) ↔
  ((stage mainT = SAppend → (pc mainT = PcOfferEnter ∨ pc mainT = PcOffer ∨ pc mainT = PcOfferFlushed ∨ pc mainT = PcOffered ∨ pc mainT = PcCall)) ∧
  (stage mainT = SAppend → op mainT = OpPut)) := by
  grind

theorem split_DQMain_putReturn :
  (stage mainT = SPutReturn → pc mainT = PcCall ∧ op mainT = OpPut) ↔
  ((stage mainT = SPutReturn → pc mainT = PcCall) ∧
  (stage mainT = SPutReturn → op mainT = OpPut)) := by
  grind

theorem split_DQWorker_get :
  (∀ p : thread, FinSet.mem p workers → stage p = SGet →
    (pc p = PcIdle ∨ pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcWaitQ ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled) ∧ (pc p ≠ PcIdle → op p = OpGet) ∧ ¬ result p) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SGet → (pc p = PcIdle ∨ pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcWaitQ ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled)) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SGet → pc p ≠ PcIdle → op p = OpGet) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SGet → ¬ result p)) := by
  grind

theorem split_DQWorker_got :
  (∀ p : thread, FinSet.mem p workers → stage p = SGot → pc p = PcCall ∧ op p = OpGet) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SGot → pc p = PcCall) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SGot → op p = OpGet)) := by
  grind

theorem split_DQWorker_empty :
  (∀ p : thread, FinSet.mem p workers → stage p = SEmpty → (pc p = PcCall ∨ pc p = PcFilledReturn) ∧ op p = OpGet) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SEmpty → (pc p = PcCall ∨ pc p = PcFilledReturn)) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SEmpty → op p = OpGet)) := by
  grind

theorem split_DQWorker_put :
  (∀ p : thread, FinSet.mem p workers → stage p = SPut → (pc p = PcIdle ∨ pc p = PcCall) ∧ (pc p = PcCall → op p = OpPut)) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SPut → (pc p = PcIdle ∨ pc p = PcCall)) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SPut → pc p = PcCall → op p = OpPut)) := by
  grind

theorem split_DQWorker_append :
  (∀ p : thread, FinSet.mem p workers → stage p = SAppend → (pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcCall) ∧ op p = OpPut) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SAppend → (pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcCall)) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SAppend → op p = OpPut)) := by
  grind

theorem split_DQWorker_putReturn :
  (∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → pc p = PcCall ∧ op p = OpPut) ↔
  ((∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → pc p = PcCall) ∧
  (∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → op p = OpPut)) := by
  grind

theorem split_DQWaiters_q :
  (∀ p : thread, waiters Mq p → FinSet.mem p workers ∧ pc p = PcWaitQ) ↔
  ((∀ p : thread, waiters Mq p → FinSet.mem p workers) ∧
  (∀ p : thread, waiters Mq p → pc p = PcWaitQ)) := by
  grind

theorem split_DQWaiters_r :
  (∀ p : thread, waiters Mr p → p = readerT ∧ pc readerT = PcWait) ↔
  ((∀ p : thread, waiters Mr p → p = readerT) ∧
  (∀ p : thread, waiters Mr p → pc readerT = PcWait)) := by
  grind

theorem split_DQWaiters_mu :
  (∀ p : thread, waiters Mmu p → p = mainT ∧ pc mainT = PcWaitMu) ↔
  ((∀ p : thread, waiters Mmu p → p = mainT) ∧
  (∀ p : thread, waiters Mmu p → pc mainT = PcWaitMu)) := by
  grind

theorem split_DQProto_announce :
  (∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) →
    stop ∧ ¬ finish ∧ counted = workers) ↔
  ((∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → stop) ∧
  (∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → ¬ finish) ∧
  (∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → counted = workers)) := by
  grind

theorem split_DQProto_mu_waiter :
  (waiters Mmu mainT →
    (¬ finish → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))) ∧
    (finish → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu))) ↔
  ((waiters Mmu mainT → ¬ finish → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))) ∧
  (waiters Mmu mainT → finish → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu))) := by
  grind

theorem split_DQProto_barrierMu :
  (pc mainT = PcBarrierMu →
    (kind mainT = KFinished ∨ kind mainT = KWait ∨ kind mainT = KDone) ∧
    (kind mainT = KFinished → finish) ∧
    ((kind mainT = KWait ∧ ¬ finish) → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))) ∧
    ((kind mainT ≠ KFinished ∧ finish) → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu))) ↔
  ((pc mainT = PcBarrierMu → (kind mainT = KFinished ∨ kind mainT = KWait ∨ kind mainT = KDone)) ∧
  (pc mainT = PcBarrierMu → kind mainT = KFinished → finish) ∧
  (pc mainT = PcBarrierMu → (kind mainT = KWait ∧ ¬ finish) → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))) ∧
  (pc mainT = PcBarrierMu → (kind mainT ≠ KFinished ∧ finish) → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu))) := by
  grind

theorem split_DQProto_worker_done :
  (∀ w : thread, FinSet.mem w workers → stage w = SDone → finish ∧ writerDone) ↔
  ((∀ w : thread, FinSet.mem w workers → stage w = SDone → finish) ∧
  (∀ w : thread, FinSet.mem w workers → stage w = SDone → writerDone)) := by
  grind

theorem split_DQProto_init_workers :
  ((stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) →
    ∀ w : thread, FinSet.mem w workers → stage w = SGet ∧ pc w = PcIdle) ↔
  (((stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → stage w = SGet) ∧
  ((stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → pc w = PcIdle)) := by
  grind

