---- MODULE CCFSmtTypes ----
EXTENDS CCFProofDefs

EntryRecords ==
    [term : Int, contentType : {TypeEntry, TypeSignature}]
    \cup [term : Int, contentType : {TypeReconfiguration}, configuration : SUBSET Servers]
    \cup [term : Int, contentType : {TypeRetired}, retired : SUBSET Servers]

MessageRecords ==
    [type : {RequestVoteRequest}, term : Int, source : Servers, dest : Servers,
     lastCommittableTerm : Int, lastCommittableIndex : Int, isPreVote : BOOLEAN]
    \cup [type : {RequestVoteResponse}, term : Int, source : Servers, dest : Servers,
          voteGranted : BOOLEAN, isPreVote : BOOLEAN]
    \cup [type : {AppendEntriesRequest}, term : Int, source : Servers, dest : Servers,
          prevLogIndex : Int, prevLogTerm : Int, entries : Seq(EntryRecords), commitIndex : Int]
    \cup [type : {AppendEntriesResponse}, term : Int, source : Servers, dest : Servers,
          success : BOOLEAN, lastLogIndex : Int]
    \cup [type : {ProposeVoteRequest}, term : Int, source : Servers, dest : Servers]

StateTypes ==
    /\ preVoteStatus \in [Servers -> SUBSET {PreVoteDisabled, PreVoteCapable, PreVoteEnabled}]
    /\ messages \in [Servers -> Seq(MessageRecords)]
    /\ \A i \in Servers : configurations[i] \in [DOMAIN configurations[i] -> SUBSET Servers]
                         /\ DOMAIN configurations[i] \subseteq Int
    /\ hasJoined \in [Servers -> BOOLEAN]
    /\ retirementCompleted \in [Servers -> SUBSET Servers]
    /\ currentTerm \in [Servers -> Int]
    /\ leadershipState \in [Servers -> LeadershipStates]
    /\ membershipState \in [Servers -> MembershipStates]
    /\ votedFor \in [Servers -> Servers \cup {Nil}]
    /\ isNewFollower \in [Servers -> BOOLEAN]
    /\ log \in [Servers -> Seq(EntryRecords)]
    /\ commitIndex \in [Servers -> Int]
    /\ votesGranted \in [Servers -> SUBSET Servers]
    /\ sentIndex \in [Servers -> [Servers -> Int]]
    /\ matchIndex \in [Servers -> [Servers -> Int]]

\* The body of CommittedLogAppendOnlyProp, monitored over whole Next steps.
VARIABLE committedLogViolated

TrackCommittedLog ==
    committedLogViolated' = (committedLogViolated \/
        ~(\A i \in Servers : IsPrefix(Committed(i), Committed(i)')))
====
