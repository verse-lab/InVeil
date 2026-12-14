/-! No source clause of `given-invariants.lean` is split. The model's `safety [Unforgeability]`
follows from the given clauses and the model's quorum assumptions in one state, as the
given-invariant gate requires a `derive` of it. The model's symbols are left abstract;
`Obedient n` is the model's ghost relation `¬ faultS n ∧ ¬ faultA n`, inlined. -/

set_option linter.unusedVariables false

theorem given_implies_Unforgeability {node quorumA quorumB : Type}
    (memberA : node → quorumA → Prop) (memberB : node → quorumB → Prop)
    (faultA faultS faultI rcvInit accept : node → Prop) (sentMsg rcvMsg : node → node → Prop)
    (b_quorum_contains_symmetric_a_quorum :
      ∀ B, ∃ A, ∀ N, memberA N A → memberB N B ∧ ¬ faultI N ∧ ¬ faultA N)
    (a_quorum_has_obedient_node : ∀ A, ∃ N, memberA N A ∧ ¬ faultS N ∧ ¬ faultA N)
    (h_ObRcv : ∀ s d : node, (¬ faultS d ∧ ¬ faultA d) → rcvMsg s d → sentMsg s d)
    (h_ObAcc : ∀ n : node, (¬ faultS n ∧ ¬ faultA n) → accept n →
      ∃ b : quorumB, ∀ src : node, memberB src b → rcvMsg src n)
    (h_SafeInv : (∀ m : node, (¬ faultS m ∧ ¬ faultA m) → ¬ rcvInit m) →
      ∀ m d : node, (¬ faultS m ∧ ¬ faultA m) → ¬ sentMsg m d) :
    (∃ N, ¬ faultS N ∧ ¬ faultA N ∧ accept N) → (∃ M, ¬ faultS M ∧ ¬ faultA M ∧ rcvInit M) := by
  rintro ⟨N, hS, hA, hacc⟩
  obtain ⟨b, hb⟩ := h_ObAcc N ⟨hS, hA⟩ hacc
  obtain ⟨a, ha⟩ := b_quorum_contains_symmetric_a_quorum b
  obtain ⟨src, hmem, hsS, hsA⟩ := a_quorum_has_obedient_node a
  have hrcv : rcvMsg src N := hb src (ha src hmem).1
  have hsent : sentMsg src N := h_ObRcv src N ⟨hS, hA⟩ hrcv
  apply Classical.byContradiction
  intro hno
  exact h_SafeInv (fun m hm hi => hno ⟨m, hm.1, hm.2, hi⟩) src N ⟨hsS, hsA⟩ hsent
