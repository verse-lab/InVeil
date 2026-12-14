import VeilRefinement.Frontend

/-! Translation of `lmcs20/Tendermint_1round_safety.tla` (Konnov, Lazić, Stoilkovska and Widder,
    2020) at konnov/fault-tolerant-benchmarks c9e8de463e0a6bc378d8f05270ffc7db043e79e6: a counter
    system for one round of binary Tendermint consensus with `F` Byzantine processes. The source
    is in `reference/`; the mapping is in PORTING_NOTES.md. -/
veil module Tendermint1RoundConcrete

-- Locs == {"propose", "prevote", "precommit", "decide0", "decide1", "nodecision"}
enum loc = { propose, prevote, precommit, decide0, decide1, nodecision }
-- Values == {"0", "1"}; v0 is "0" and v1 is "1".
enum value = { v0, v1 }

-- CONSTANTS N, T, F
immutable individual N : Int
immutable individual T : Int
immutable individual F : Int

-- counters: the number of correct processes at every location.
function counters : loc → Int
-- nproposals: the proposals sent, for values "0" and "1".
function nproposals : value → Int
-- nprevotes and nprecommits are functions on ValuesExt == Values \union {Nil}. Each is kept as its
-- restriction to Values plus its entry at Nil.
function nprevotes : value → Int
individual nprevotesNil : Int
function nprecommits : value → Int
individual nprecommitsNil : Int

#gen_state

-- ASSUME(N = 3 * T + 1 /\ F <= T /\ F >= 0)
assumption [NTF] N = 3 * T + 1 ∧ F ≤ T ∧ F ≥ 0

-- Init ==
--     /\ counters = [ l \in Locs |-> IF l = "propose" THEN N - F ELSE 0 ]
--     /\ nproposals \in [ Values -> { 0, 1 } ]
--     /\ nprevotes = [ v \in ValuesExt |-> 0 ]
--     /\ nprecommits = [ v \in ValuesExt |-> 0 ]
after_init {
  counters L := if L = propose then (N - F : Int) else (0 : Int)
  -- One choice in {0, 1} for each of the two values.
  let sent0 ← pick Bool
  let sent1 ← pick Bool
  nproposals v0 := if sent0 then (1 : Int) else (0 : Int)
  nproposals v1 := if sent1 then (1 : Int) else (0 : Int)
  nprevotes V := (0 : Int)
  nprevotesNil := (0 : Int)
  nprecommits V := (0 : Int)
  nprecommitsNil := (0 : Int)
}

-- Line22(v) ==
--     /\ nproposals[v] > 0
--     /\ counters["propose"] > 0
--     /\ \/ nprevotes' = [nprevotes EXCEPT ![v] = @ + 1]   \* line 24
--        \/ nprevotes' = [nprevotes EXCEPT ![Nil] = @ + 1] \* line 26
--     /\ counters' = [ counters EXCEPT !["propose"] = @ - 1,
--                                      !["prevote"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprecommits>>
action Line22 (v : value) {
  require nproposals v > 0
  require counters propose > 0
  -- The two disjuncts always lead to different successors (v differs from Nil).
  let line24 ← pick Bool
  if line24 then
    nprevotes v := (nprevotes v + 1 : Int)
  else
    nprevotesNil := (nprevotesNil + 1 : Int)
  counters propose := (counters propose - 1 : Int)
  counters prevote := (counters prevote + 1 : Int)
}

-- Line36(v) ==
--     /\ nproposals[v] > 0
--     /\ nprevotes[v] + F >= 2 * T + 1
--     /\ counters["prevote"] > 0
--     /\ nprecommits' = [nprecommits EXCEPT ![v] = @ + 1]
--     /\ counters' = [ counters EXCEPT !["prevote"] = @ - 1,
--                                      !["precommit"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprevotes>>
action Line36 (v : value) {
  require nproposals v > 0
  require nprevotes v + F ≥ 2 * T + 1
  require counters prevote > 0
  nprecommits v := (nprecommits v + 1 : Int)
  counters prevote := (counters prevote - 1 : Int)
  counters precommit := (counters precommit + 1 : Int)
}

-- Line44 ==
--     /\ nprevotes[Nil] + F >= 2 * T + 1
--     /\ counters["prevote"] > 0
--     /\ nprecommits' = [nprecommits EXCEPT ![Nil] = @ + 1]
--     /\ counters' = [ counters EXCEPT !["prevote"] = @ - 1,
--                                      !["precommit"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprevotes>>
-- `Next` takes it as `\exists v \in Values: Line44`, although `Line44` has no parameter; the
-- unused `_v` keeps that existential.
action Line44 (_v : value) {
  require nprevotesNil + F ≥ 2 * T + 1
  require counters prevote > 0
  nprecommitsNil := (nprecommitsNil + 1 : Int)
  counters prevote := (counters prevote - 1 : Int)
  counters precommit := (counters precommit + 1 : Int)
}

-- Line49(v) ==
--     /\ nproposals[v] > 0
--     /\ nprecommits[v] + F >= 2 * T + 1
--     /\ \E loc \in { "propose", "prevote", "precommit" }:
--         LET decision ==
--             IF v = "0" THEN "decide0" ELSE "decide1"
--         IN
--         /\ counters[loc] > 0
--         /\ counters' = [ counters EXCEPT ![loc] = @ - 1,
--                                          ![decision] = @ + 1]
--         /\ UNCHANGED <<nproposals, nprevotes, nprecommits>>
action Line49 (v : value) {
  require nproposals v > 0
  require nprecommits v + F ≥ 2 * T + 1
  let l :| (l = propose ∨ l = prevote ∨ l = precommit) ∧ counters l > 0
  let decision := if v = v0 then decide0 else decide1
  -- `l` is never `decision`, so the two updates do not alias.
  counters l := (counters l - 1 : Int)
  counters decision := (counters decision + 1 : Int)
}

-- OnTimeoutPropose ==
--     /\ counters["propose"] > 0
--     /\ nprevotes' = [nprevotes EXCEPT ![Nil] = @ + 1]
--     /\ counters' = [ counters EXCEPT !["propose"] = @ - 1,
--                                      !["prevote"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprecommits>>
action OnTimeoutPropose {
  require counters propose > 0
  nprevotesNil := (nprevotesNil + 1 : Int)
  counters propose := (counters propose - 1 : Int)
  counters prevote := (counters prevote + 1 : Int)
}

-- Line34OnTimeoutPrevote ==
--     /\ nprevotes["0"] + nprevotes["1"] + nprevotes[Nil] + F >= 2 * T + 1
--     /\ counters["prevote"] > 0
--     /\ nprecommits' = [nprecommits EXCEPT ![Nil] = @ + 1]
--     /\ counters' = [ counters EXCEPT !["prevote"] = @ - 1,
--                                      !["precommit"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprevotes>>
action Line34OnTimeoutPrevote {
  require nprevotes v0 + nprevotes v1 + nprevotesNil + F ≥ 2 * T + 1
  require counters prevote > 0
  nprecommitsNil := (nprecommitsNil + 1 : Int)
  counters prevote := (counters prevote - 1 : Int)
  counters precommit := (counters precommit + 1 : Int)
}

-- Line47OnTimeoutPrecommit ==
--     /\ nprecommits["0"] + nprecommits["1"] + nprecommits[Nil] + F >= 2 * T + 1
--     /\ counters["precommit"] > 0
--     /\ counters' = [ counters EXCEPT !["precommit"] = @ - 1,
--                                      !["nodecision"] = @ + 1]
--     /\ UNCHANGED <<nproposals, nprevotes, nprecommits>>
action Line47OnTimeoutPrecommit {
  require nprecommits v0 + nprecommits v1 + nprecommitsNil + F ≥ 2 * T + 1
  require counters precommit > 0
  counters precommit := (counters precommit - 1 : Int)
  counters nodecision := (counters nodecision + 1 : Int)
}

-- The disjunct `UNCHANGED <<counters, nproposals, nprevotes, nprecommits>>` of `Next`.
action Stutter {
  pure ()
}

-- RoundAgreementInv ==
--     counters["decide0"] = 0 \/ counters["decide1"] = 0
safety [RoundAgreementInv] counters decide0 = 0 ∨ counters decide1 = 0

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Tendermint1RoundConcrete
