ghost relation mappedTerminated :=
  ∀ i : node, ¬ active i

ghost relation mappedDetected :=
  tpos = nodeAt 0 ∧ tcolor = white ∧ color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)

-- System changes the token position whenever it is taken in this instance.
-- DetectTermination changes only the projected flag from false to true,
-- with every projected node inactive both before and after.
temporal [TargetDetectionFairness]
  𝒲ℱ (InitiateProbe ∨ PassToken ·) →
  ((◇ □ ⌜ mappedTerminated ∧ ¬ mappedDetected ⌝) →
    □ ◇ (⌜ mappedTerminated ∧ ¬ mappedDetected ⌝ ∧ ◯ ⌜ mappedTerminated ∧ mappedDetected ⌝))
