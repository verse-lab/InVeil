-- `Symmetric(n)` is inlined as `¬ faultI n ∧ ¬ faultA n`; `Obedient` and `Correct` are the
-- model's ghost relations of the same names. `HasAQuorumRcv(n, rcvMsg)` and
-- `HasBQuorumRcv(n, rcvMsg)` are inlined as the model's quorum tests.
invariant [SymRow]
  ∀ n : node, (¬ faultI n ∧ ¬ faultA n) → ((∀ d : node, sentMsg n d) ∨ (∀ d : node, ¬ sentMsg n d))

invariant [ObRcv]
  ∀ s d : node, Obedient d → rcvMsg s d → sentMsg s d

invariant [ObAcc]
  ∀ n : node, Obedient n → accept n → ∃ b : quorumB, ∀ src : node, memberB src b → rcvMsg src n

invariant [SafeInv]
  (∀ m : node, Obedient m → ¬ rcvInit m) → ∀ m d : node, Obedient m → ¬ sentMsg m d

invariant [CorrA]
  ∀ c : node, Correct c → (∃ a : quorumA, ∀ src : node, memberA src a → rcvMsg src c) →
    ∀ d : node, sentMsg c d

invariant [CorrB]
  ∀ c : node, Correct c → (∃ b : quorumB, ∀ src : node, memberB src b → rcvMsg src c) → accept c
