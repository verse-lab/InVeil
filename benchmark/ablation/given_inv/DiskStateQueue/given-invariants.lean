invariant [DQTypeOK_owner]
  ∀ m : monitorT, ¬ ownerSet m → owner m = mainT

invariant [DQTypeOK_stage]
  ∀ p : thread, ¬ isClient p → stage p = SInitialStates

invariant [DQTypeOK_counted]
  ∀ p : thread, FinSet.mem p counted → FinSet.mem p workers

invariant [DQOwner_q_type]
  ownerSet Mq → isClient (owner Mq)

invariant [DQOwner_q]
  ∀ p : thread, isClient p → ((ownerSet Mq ∧ owner Mq = p) ↔ (pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled ∨ pc p = PcFinish ∨ pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcSuspend))

invariant [DQOwner_w_type]
  ownerSet Mw → isClient (owner Mw) ∨ owner Mw = writerT

invariant [DQOwner_w]
  ∀ p : thread, isClient p → ((ownerSet Mw ∧ owner Mw = p) ↔ (pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcAwait))

invariant [DQOwner_w_writer]
  (ownerSet Mw ∧ owner Mw = writerT) ↔ (pc writerT = PcRun ∨ pc writerT = PcPublished)

invariant [DQOwner_r_type]
  ownerSet Mr → isClient (owner Mr) ∨ owner Mr = readerT

invariant [DQOwner_r]
  ∀ p : thread, isClient p → ((ownerSet Mr ∧ owner Mr = p) ↔ (pc p = PcTake ∨ pc p = PcFinishReaderEnd))

invariant [DQOwner_r_reader]
  (ownerSet Mr ∧ owner Mr = readerT) ↔ (pc readerT = PcRun ∨ pc readerT = PcExit)

invariant [DQOwner_mu_type]
  ownerSet Mmu → isClient (owner Mmu)

invariant [DQOwner_mu]
  ∀ p : thread, isClient p → ((ownerSet Mmu ∧ owner Mmu = p) ↔ pc p = PcBarrierMu)

invariant [DQBg_writer]
  (pc writerT = PcNew ∨ pc writerT = PcRun ∨ pc writerT = PcWait ∨ pc writerT = PcPublished ∨ pc writerT = PcExited)

invariant [DQBg_reader]
  (pc readerT = PcNew ∨ pc readerT = PcRun ∨ pc readerT = PcWait ∨ pc readerT = PcExit ∨ pc readerT = PcExited)

invariant [DQBg_cleaner]
  (pc cleanerT = PcIdle ∨ pc cleanerT = PcExited)

invariant [DQMain_stage]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn ∨ stage mainT = SSuspend ∨ stage mainT = SSuspending ∨ stage mainT = SCheckpoint ∨ stage mainT = SResume ∨ stage mainT = SDone)

-- DQMain_initialStates, split: each clause below is one conjunct of the source clause.
invariant [DQMain_initialStates_pc]
  stage mainT = SInitialStates → (pc mainT = PcIdle ∨ pc mainT = PcCall)

invariant [DQMain_initialStates_op]
  stage mainT = SInitialStates → pc mainT = PcCall → op mainT = OpPut

-- DQMain_append, split: each clause below is one conjunct of the source clause.
invariant [DQMain_append_pc]
  stage mainT = SAppend → (pc mainT = PcOfferEnter ∨ pc mainT = PcOffer ∨ pc mainT = PcOfferFlushed ∨ pc mainT = PcOffered ∨ pc mainT = PcCall)

invariant [DQMain_append_op]
  stage mainT = SAppend → op mainT = OpPut

-- DQMain_putReturn, split: each clause below is one conjunct of the source clause.
invariant [DQMain_putReturn_pc]
  stage mainT = SPutReturn → pc mainT = PcCall

invariant [DQMain_putReturn_op]
  stage mainT = SPutReturn → op mainT = OpPut

invariant [DQMain_suspend]
  stage mainT = SSuspend → pc mainT = PcIdle

invariant [DQMain_suspending]
  stage mainT = SSuspending → (pc mainT = PcSuspend ∨ pc mainT = PcBarrier ∨ pc mainT = PcBarrierMu ∨ pc mainT = PcWaitMu ∨ pc mainT = PcRecheck ∨ pc mainT = PcBarrierDone)

invariant [DQMain_checkpoint]
  stage mainT = SCheckpoint → (pc mainT = PcIdle ∨ pc mainT = PcCheckpoint ∨ pc mainT = PcCommit)

invariant [DQMain_resume]
  stage mainT = SResume → pc mainT = PcIdle

invariant [DQMain_done]
  stage mainT = SDone → pc mainT = PcIdle

invariant [DQWorker_stage]
  ∀ p : thread, FinSet.mem p workers → (stage p = SGet ∨ stage p = SGot ∨ stage p = SEmpty ∨ stage p = SPut ∨ stage p = SAppend ∨ stage p = SPutReturn ∨ stage p = SFinish ∨ stage p = SDone)

-- DQWorker_get, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_get_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → (pc p = PcIdle ∨ pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcWaitQ ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled)

invariant [DQWorker_get_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → pc p ≠ PcIdle → op p = OpGet

invariant [DQWorker_get_result]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → ¬ result p

-- DQWorker_got, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_got_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SGot → pc p = PcCall

invariant [DQWorker_got_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SGot → op p = OpGet

-- DQWorker_empty, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_empty_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SEmpty → (pc p = PcCall ∨ pc p = PcFilledReturn)

invariant [DQWorker_empty_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SEmpty → op p = OpGet

-- DQWorker_put, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_put_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SPut → (pc p = PcIdle ∨ pc p = PcCall)

invariant [DQWorker_put_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SPut → pc p = PcCall → op p = OpPut

-- DQWorker_append, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_append_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SAppend → (pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcCall)

invariant [DQWorker_append_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SAppend → op p = OpPut

-- DQWorker_putReturn, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_putReturn_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → pc p = PcCall

invariant [DQWorker_putReturn_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → op p = OpPut

invariant [DQWorker_finish]
  ∀ p : thread, FinSet.mem p workers → stage p = SFinish → (pc p = PcIdle ∨ pc p = PcFinish ∨ pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcFinishWriter ∨ pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner)

invariant [DQWorker_done]
  ∀ p : thread, FinSet.mem p workers → stage p = SDone → pc p = PcIdle

-- DQWaiters_q, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_q_worker]
  ∀ p : thread, waiters Mq p → FinSet.mem p workers

invariant [DQWaiters_q_pc]
  ∀ p : thread, waiters Mq p → pc p = PcWaitQ

invariant [DQWaiters_w]
  ∀ p : thread, waiters Mw p →
    (p = writerT ∧ pc writerT = PcWait ∧ writerFile = -1 ∧ ¬ writerDone) ∨
    (isClient p ∧ pc p = PcWaitW ∧ writerFile ≠ -1)

-- DQWaiters_r, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_r_reader]
  ∀ p : thread, waiters Mr p → p = readerT

invariant [DQWaiters_r_pc]
  ∀ p : thread, waiters Mr p → pc readerT = PcWait

-- DQWaiters_mu, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_mu_main]
  ∀ p : thread, waiters Mmu p → p = mainT

invariant [DQWaiters_mu_pc]
  ∀ p : thread, waiters Mmu p → pc mainT = PcWaitMu

invariant [DQWaiters_counted]
  ∀ p : thread, FinSet.mem p workers → (FinSet.mem p counted ↔ (pc p = PcWaitQ ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced))

invariant [DQProto_finish_q]
  finish → ∀ p : thread, ¬ waiters Mq p

invariant [DQProto_stop_free]
  ¬ stop → ∃ w : thread, FinSet.mem w workers ∧ ¬ waiters Mq w

-- DQProto_announce, split: each clause below is one conjunct of the source clause.
invariant [DQProto_announce_stop]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → stop

invariant [DQProto_announce_finish]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → ¬ finish

invariant [DQProto_announce_counted]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → counted = workers

-- DQProto_mu_waiter, split: each clause below is one conjunct of the source clause.
invariant [DQProto_mu_waiter_live]
  waiters Mmu mainT → ¬ finish → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))

invariant [DQProto_mu_waiter_finished]
  waiters Mmu mainT → finish → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu)

-- DQProto_barrierMu, split: each clause below is one conjunct of the source clause.
invariant [DQProto_barrierMu_kind]
  pc mainT = PcBarrierMu → (kind mainT = KFinished ∨ kind mainT = KWait ∨ kind mainT = KDone)

invariant [DQProto_barrierMu_finished]
  pc mainT = PcBarrierMu → kind mainT = KFinished → finish

invariant [DQProto_barrierMu_wait]
  pc mainT = PcBarrierMu → (kind mainT = KWait ∧ ¬ finish) → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))

invariant [DQProto_barrierMu_finishMu]
  pc mainT = PcBarrierMu → (kind mainT ≠ KFinished ∧ finish) → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu)

invariant [DQProto_main_done]
  stage mainT = SDone → ¬ stop ∨ finish

-- DQProto_worker_done, split: each clause below is one conjunct of the source clause.
invariant [DQProto_worker_done_finish]
  ∀ w : thread, FinSet.mem w workers → stage w = SDone → finish

invariant [DQProto_worker_done_writer]
  ∀ w : thread, FinSet.mem w workers → stage w = SDone → writerDone

invariant [DQProto_await]
  ∀ p : thread, isClient p → (pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW) → ¬ finish

invariant [DQProto_writer_exited]
  pc writerT = PcExited → writerDone

invariant [DQProto_writer_done]
  writerDone → finish

invariant [DQProto_finishing]
  ∀ p : thread, isClient p → (pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcFinishWriter ∨ pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner) → finish

invariant [DQProto_finishing_writer]
  ∀ p : thread, isClient p → (pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner) → writerDone

-- DQProto_init_workers, split: each clause below is one conjunct of the source clause.
invariant [DQProto_init_workers_stage]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → stage w = SGet

invariant [DQProto_init_workers_pc]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → pc w = PcIdle

