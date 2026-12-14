import VeilRefinement.Frontend

-- The paired source theorem observes only Init. This instance projects the
-- three initial fields onto the values read by TypeInvariant and SafetyInvariant.
veil module NanoInitial

type node
type hashValue

enum hashTag = {InHash, NoHash, InvalidHash}
enum blockTag = {NoBlock, SignedBlock, InvalidBlock}

individual lastHash : hashTag
function distributedLedger : node → hashValue → blockTag
relation receivedSigned : node → hashValue → Bool
relation receivedInvalid : node → Bool
relation validSignature : node → hashValue → Bool

#gen_state

after_init {
  lastHash := NoHash
  distributedLedger N H := NoBlock
  receivedSigned N H := false
  receivedInvalid N := false
  validSignature N H := false
}

-- The TLC wrapper also observes Init with stuttering only.
action stutter { pure () }

safety [Safety]
  lastHash ≠ InvalidHash ∧
  (∀ n h, distributedLedger n h ≠ InvalidBlock) ∧
  (∀ n, ¬ receivedInvalid n) ∧
  (∀ n h, distributedLedger n h ≠ NoBlock → validSignature n h)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end NanoInitial
