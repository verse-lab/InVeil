
---- MODULE ReplayFair ----
EXTENDS PirateShip, TLC
VARIABLE pc
InitReplay == Init /\ pc = 0 /\ leader[0]
DiscardPair(s,r) ==
  /\ DiscardMessages
  /\ network' = [network EXCEPT ![r][s] = SelectSeq(@,
        LAMBDA m: ~(m.view < view[r] \/
          (m.view = view[r] /\ m.type = "ViewChange" /\ leader[r])))]
Action == CASE
       pc = 0 -> (SendEntries(0) /\ Last(branch'[0]).tx = <<1>>)
    [] pc = 1 -> (ReceiveEntries(1,0))
    [] pc = 2 -> (ReceiveEntries(2,0))
    [] pc = 3 -> (ReceiveVote(0,1))
    [] pc = 4 -> (ReceiveVote(0,2))
    [] pc = 5 -> (SendEntries(0) /\ Last(branch'[0]).tx = <<2>>)
    [] pc = 6 -> (Timeout(1))
    [] pc = 7 -> (Timeout(2))
    [] pc = 8 -> (Timeout(3))
    [] pc = 9 -> (BecomeLeader(1))
    [] pc = 10 -> (ReceiveNewView(2,1))
    [] pc = 11 -> (ReceiveNewView(3,1))
    [] pc = 12 -> (ReceiveVote(1,2))
    [] pc = 13 -> (ReceiveVote(1,3))
    [] pc = 14 -> (SendEntries(1) /\ Last(branch'[1]).tx = <<1>>)
    [] pc = 15 -> (Timeout(0))
    [] pc = 16 -> (Timeout(0))
    [] pc = 17 -> (Timeout(2))
    [] pc = 18 -> (Timeout(3))
    [] pc = 19 -> (DiscardPair(0,2))
    [] pc = 20 -> (BecomeLeader(2) /\ Front(branch'[2]) = Head(network[2][0]).branch)
    [] pc = 21 -> (ReceiveNewView(0,2))
    [] pc = 22 -> (ReceiveNewView(3,2))
    [] pc = 23 -> (ReceiveVote(2,0))
    [] pc = 24 -> (ReceiveVote(2,3))
    [] pc = 25 -> (Timeout(1))
    [] pc = 26 -> (Timeout(1))
    [] pc = 27 -> (Timeout(2))
    [] pc = 28 -> (Timeout(3))
    [] pc = 29 -> (DiscardPair(1,3))
    [] pc = 30 -> (BecomeLeader(3) /\ Front(branch'[3]) = Head(network[3][1]).branch)
    [] pc = 31 -> (ReceiveNewView(2,3))
    [] OTHER -> FALSE
OriginalStep == byzActions = 0 =>
  \A i \in R: IsPrefixWithoutEmpty(Committed(i), Committed(i)')
NextReplay ==
  \/ /\ pc < 32
     /\ Action
     /\ IF pc = 31
          THEN PrintT(<<ReplicaSeq, byzActions, commitIndex[2], commitIndex'[2],
                    Committed(2), Committed(2)', ~OriginalStep>>)
          ELSE TRUE
     /\ pc' = pc + 1
  \/ /\ pc = 32
     /\ UNCHANGED pc
     /\ DiscardMessages
     /\ network' # network
FullVars == <<pc, vars>>
SpecReplay == InitReplay /\ [][NextReplay]_FullVars
AppendOnlyReplay == [][OriginalStep]_FullVars
FairReplay == SpecReplay /\ Fairness
NoFairCompletion == ~([]<>(pc = 32))
====
