/-!
Executable interpretation of the TezEdge MC_safety constants. Hash is a
parameter because the upstream CHOOSE over Int has no TLC enumeration.
-/

def pickFirst {α : Type} [Encodable α] [Inhabited α] (s : Finset α) : α :=
  (orderedMembers s).headD default

theorem pickFirst_mem {α : Type} [Encodable α] [Inhabited α] (s : Finset α)
    (hne : s.Nonempty) : pickFirst s ∈ s := by
  obtain ⟨value, hvalue⟩ := hne
  have h := (memOrderedMembers s value).2 hvalue
  unfold pickFirst
  rw [← memOrderedMembers]
  generalize orderedMembers s = members at *
  cases members with
  | nil => simp at h
  | cons => simp

def configuredChoices (α : Type) [Inhabited α] [Encodable α] : Choices α where
  preendorsement := pickFirst
  endorsement := pickFirst
  proposal := pickFirst
  value := pickFirst
  number := pickFirst
  pqc := pickFirst
  outsideChain _ _ := genesis

theorem configuredChoices_valid (α : Type) [Inhabited α] [Encodable α] :
    (configuredChoices α).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact pickFirst_mem

/-- MC_safety uses node IDs 0..4 and modulo COMMITTEE_SIZE = 4. -/
def scheduleNode (index : Int) : Fin 5 :=
  ⟨(index % 4).toNat, by omega⟩

def configuredCommittee (level : Int) : Finset (Fin 5) :=
  if level = 0 then Finset.univ else Finset.univ.erase (scheduleNode level)

def configuredProposer (level round : Int) : Fin 5 :=
  if round % 4 = 0 then scheduleNode (level + 1) else scheduleNode (level + round)

def configuredCorrect : Finset (Fin 5) := {1, 2, 3, 4}

def configuredFaulty : Finset (Fin 5) := {0}

abbrev configuredSorts : Instantiation where
  node := Fin 5
  config := Config (Fin 5)
  baker := Local (Fin 5)
  chain := List (Block (Fin 5))
  event := Event (Fin 5)
  pending := Finset (Event (Fin 5))
  proposal := Proposal (Fin 5)
  proposals := Finset (Proposal (Fin 5))
  votes := Finset (Preendorsement (Fin 5))

def configuredConfig (hashValue : Int) : Config (Fin 5) where
  correct := configuredCorrect
  faulty := configuredFaulty
  committee := configuredCommittee
  proposer := configuredProposer
  committeeSize := 4
  hashValue := hashValue
  choice := configuredChoices (Fin 5)
  choiceValid := configuredChoices_valid (Fin 5)

abbrev ConcreteTheory :=
  Theory configuredSorts.node configuredSorts.config configuredSorts.baker configuredSorts.chain
    configuredSorts.event configuredSorts.pending configuredSorts.proposal configuredSorts.proposals
    configuredSorts.votes

def configuredTheory (hashValue : Int) : ConcreteTheory :=
  { cfg := configuredConfig hashValue }

def configuredTheoryZero :=
  configuredTheory 0

private abbrev concreteReader : IsSubReaderOf ConcreteTheory ConcreteTheory := inferInstance

section
variable (th : ConcreteTheory)

-- The schedule assumptions quantify only over 1..10. Enumerate just that
-- interval in the checker.
instance (priority := high) : Decidable (proposerInCommittee (ρ_sub := concreteReader) th) := by
  let window := Finset.Icc (1 : Int) 10
  apply decidable_of_iff
    (∀ l ∈ window, ∀ r ∈ window, (if th.cfg.proposer l r ∈ th.cfg.committee l then true else false) = true)
  change _ ↔ ∀ l r : Int, 1 ≤ l → l ≤ 10 → 1 ≤ r → r ≤ 10 →
    (if th.cfg.proposer l r ∈ th.cfg.committee l then true else false) = true
  simp only [window, Finset.mem_Icc]
  constructor
  · intro h l r hlo hhi rlo rhi
    exact h l ⟨hlo, hhi⟩ r ⟨rlo, rhi⟩
  · intro h l hl r hr
    exact h l r hl.1 hl.2 hr.1 hr.2

instance (priority := high) : Decidable (committees (ρ_sub := concreteReader) th) := by
  let window := Finset.Icc (1 : Int) 10
  apply decidable_of_iff (∀ l ∈ window, ((th.cfg.committee l).card : Int) = th.cfg.committeeSize ∧
    3 * (((th.cfg.committee l) ∩ th.cfg.faulty).card : Int) + 1 ≤ (th.cfg.committee l).card)
  change _ ↔ ∀ l : Int, 1 ≤ l → l ≤ 10 →
    ((th.cfg.committee l).card : Int) = th.cfg.committeeSize ∧
    3 * (((th.cfg.committee l) ∩ th.cfg.faulty).card : Int) + 1 ≤ (th.cfg.committee l).card
  simp only [window, Finset.mem_Icc, and_imp]

-- These assumptions hold over the full record and chain types. Their
-- executable decisions use the proofs, with no enumeration of those types.
instance : Decidable (validChoices (ρ_sub := concreteReader) th) :=
  isTrue th.cfg.choiceValid

instance : Decidable (prefixRefl (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ h : List (Block (Fin 5)), isPrefix h h
  intro h
  exact List.prefix_rfl)

instance : Decidable (initialChain (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ (c : Config (Fin 5)) (p q : Fin 5),
    (initLocal p c.proposer).blockchain = (initLocal q c.proposer).blockchain ∧
    ((initLocal p c.proposer).blockchain.length : Int) = 1
  exact fun _ _ _ => ⟨rfl, rfl⟩)

instance : Decidable (initialBaker (ρ_sub := concreteReader) th) := isTrue (by
  intro c p
  change (initLocal p c.proposer).level = 1 ∧ (initLocal p c.proposer).round = 1 ∧
    (p = c.proposer 1 1 → (initLocal p c.proposer).phase = .P) ∧
    (p ≠ c.proposer 1 1 → (initLocal p c.proposer).phase = .P_) ∧
    ((endorseMsgs (initLocal p c.proposer)).card : Int) = 0
  simp [initLocal, endorseMsgs])

instance : Decidable (faultyCountNonneg (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ c : Config (Fin 5), 0 ≤ (c.faulty.card : Int)
  exact fun _ => Int.natCast_nonneg _)

instance : Decidable (phasePreservesEndorsements (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ (s : Local (Fin 5)) (ph : Phase),
    ((endorseMsgs {s with phase := ph}).card : Int) = (endorseMsgs s).card
  intros; rfl)

instance : Decidable (endorsePreservesEndorsements (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ (c : Config (Fin 5)) (s : Local (Fin 5)) (q : Finset (Preendorsement (Fin 5))),
    ((endorseMsgs (endorsed c s q)).card : Int) = (endorseMsgs s).card
  intros; rfl)

instance : Decidable (handleEndorsements (ρ_sub := concreteReader) th) := isTrue (by
  intro c s e ph
  change ((endorseMsgs (receiveLocal c s e ph)).card : Int) =
    (endorseMsgs s).card + (if TenderbakeData.addsEndorsement c s e then 1 else 0)
  have h := receiveLocal_endorsementCount c s e ph
  by_cases accepted : TenderbakeData.addsEndorsement c s e = true
  · simp only [accepted, ite_true] at h ⊢
    exact_mod_cast h
  · simp only [accepted] at h ⊢
    exact_mod_cast h)

instance : Decidable (advanceFiltersEndorsements (ρ_sub := concreteReader) th) := isTrue (by
  intro c p s
  change ((endorseMsgs (advanceLocal c p s)).card : Int) ≤ (endorseMsgs s).card
  exact_mod_cast advanceLocal_endorsementCount c p s)

instance : Decidable (phasePreservesChain (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ (s : Local (Fin 5)) (ph : Phase), ({s with phase := ph} : Local (Fin 5)).blockchain =
    s.blockchain
  intros; rfl)

instance : Decidable (endorsePreservesChain (ρ_sub := concreteReader) th) := isTrue (by
  change ∀ (c : Config (Fin 5)) (s : Local (Fin 5)) (q : Finset (Preendorsement (Fin 5))),
    (endorsed c s q).blockchain = s.blockchain
  intros; rfl)

instance : Decidable (handlePreservesChain (ρ_sub := concreteReader) th) :=
  isTrue receiveLocal_chain

instance : Decidable (advanceChain (ρ_sub := concreteReader) th) :=
  isTrue advanceLocal_chain

instance : Decidable (advanceWithoutDecision (ρ_sub := concreteReader) th) := isTrue (by
  intro c s h
  change ((endorseMsgs s).card : Int) < 2 * (c.faulty.card : Int) + 1 at h
  have below : (endorseMsgs s).card < c.threshold := by
    unfold Config.threshold
    exact_mod_cast h
  change extendChain c s = s.blockchain
  simp [extendChain, decision, below])

instance : Decidable (advanceWithDecision (ρ_sub := concreteReader) th) := isTrue (by
  intro c s h
  change 2 * (c.faulty.card : Int) + 1 ≤ ((endorseMsgs s).card : Int) at h
  have enough : c.threshold ≤ (endorseMsgs s).card := by
    unfold Config.threshold
    exact_mod_cast h
  change (extendChain c s).tail = s.blockchain ∧
    ((extendChain c s).length : Int) = (s.blockchain.length : Int) + 1
  simp [extendChain, decision, Nat.not_lt.mpr enough])

instance : Decidable (advancePhase (ρ_sub := concreteReader) th) := isTrue (by
  intro c p s
  change (p = c.proposer (advanceLocal c p s).level (advanceLocal c p s).round →
      (advanceLocal c p s).phase = .P) ∧
    (p ≠ c.proposer (advanceLocal c p s).level (advanceLocal c p s).round →
      (advanceLocal c p s).phase = .P_)
  unfold advanceLocal advanceState
  split <;> simp)
end

theorem configuredTheory_assumptions (hashValue : Int) :
    Assumptions _ configuredSorts.node configuredSorts.config configuredSorts.baker
      configuredSorts.chain configuredSorts.event configuredSorts.pending configuredSorts.proposal
      configuredSorts.proposals configuredSorts.votes (configuredTheory hashValue) := by
  unfold Assumptions
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ∀ p : Fin 5, (if p ∈ configuredCorrect then true else false) ∨
      (if p ∈ configuredFaulty then true else false)
    decide
  · change ∀ l r : Int, 1 ≤ l → l ≤ 10 → 1 ≤ r → r ≤ 10 →
      (if configuredProposer l r ∈ configuredCommittee l then true else false) = true
    intro level round hlo hhi rlo rhi
    interval_cases level <;> interval_cases round <;> decide
  · change ∀ l : Int, 1 ≤ l → l ≤ 10 →
      (((configuredCommittee l).card : Int) = (4 : Nat) ∧
        3 * (((configuredCommittee l) ∩ configuredFaulty).card : Int) + 1 ≤
          (configuredCommittee l).card)
    intro level hlo hhi
    interval_cases level <;> decide
  all_goals exact of_decide_eq_true rfl
