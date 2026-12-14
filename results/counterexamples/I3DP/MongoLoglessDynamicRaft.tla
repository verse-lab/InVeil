---- MODULE MongoLoglessDynamicRaft ----

EXTENDS Naturals, Integers, FiniteSets, Sequences, TLC, Randomization

CONSTANT
    \* @type: Set(Str);
    Server,
    \* @type: Str;
    Secondary,
    \* @type: Str;
    Primary,
    \* @type: Str;
    Nil,
    \* @type: Int;
    InitTerm

VARIABLE
    \* @type: Str -> Int;
    currentTerm,
    \* @type: Str -> Str;
    state,
    \* @type: Str -> Int;
    configVersion,
    \* @type: Str -> Int;
    configTerm,
    \* @type: Str -> Set(Str);
    config

vars == <<currentTerm, state, configVersion, configTerm, config>>

Quorums(S) == {i \in SUBSET(S) : Cardinality(i) * 2 > Cardinality(S)}

QuorumsAt(i) == Quorums(config[i])

Empty(s) == Len(s) = 0

IsNewerConfig(i, j) ==
    \/ configTerm[i] > configTerm[j]
    \/ /\ configTerm[i] = configTerm[j]
       /\ configVersion[i] > configVersion[j]

IsNewerOrEqualConfig(i, j) ==
    \/ /\ configTerm[i] = configTerm[j]
       /\ configVersion[i] = configVersion[j]
    \/ IsNewerConfig(i, j)

\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
NewerConfig(ci, cj) ==
    
    \/ ci[2] > cj[2] 
    
    \/ /\ ci[2] = cj[2]
       /\ ci[1] > cj[1]  

\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
NewerOrEqualConfig(ci, cj) == NewerConfig(ci, cj) \/ ci = cj

CanVoteForConfig(i, j, term) ==
    /\ currentTerm[i] < term
    /\ IsNewerOrEqualConfig(j, i)
    

QuorumsOverlap(x, y) == \A qx \in Quorums(x), qy \in Quorums(y) : qx \cap qy # {}

ConfigIsCommitted(s) == 
    /\ state[s] = Primary
    
    /\ configTerm[s] = currentTerm[s]
    /\ \E Q \in QuorumsAt(s) : 
        \A t \in Q : 
            
            /\ configVersion[s] = configVersion[t]
            /\ configTerm[s] = configTerm[t]
            
            /\ currentTerm[t] = currentTerm[s]

-------------------------------------------------------------------------------------------

UpdateTermsExpr(i, j) ==
    /\ currentTerm[i] > currentTerm[j]
    /\ currentTerm' = [currentTerm EXCEPT ![j] = currentTerm[i]]
    /\ state' = [state EXCEPT ![j] = Secondary]

UpdateTerms(i, j) == 
    /\ UpdateTermsExpr(i, j)
    /\ UNCHANGED <<configVersion, configTerm, config>>

BecomeLeader(i, voteQuorum) == 
    
    LET newTerm == currentTerm[i] + 1 IN
    /\ i \in config[i] 
    /\ i \in voteQuorum 
    /\ \A v \in voteQuorum : CanVoteForConfig(v, i, newTerm)
    
    /\ currentTerm' = [s \in Server |-> IF s \in voteQuorum THEN newTerm ELSE currentTerm[s]]
    /\ state' = [s \in Server |->
                    IF s = i THEN Primary
                    ELSE IF s \in voteQuorum THEN Secondary 
                    ELSE state[s]]
    
    /\ configTerm' = [configTerm EXCEPT ![i] = newTerm]
    /\ UNCHANGED <<config, configVersion>>    

Reconfig(i, newConfig) ==
    /\ state[i] = Primary
    /\ ConfigIsCommitted(i)
    /\ QuorumsOverlap(config[i], newConfig)
    /\ i \in newConfig
    /\ configTerm' = [configTerm EXCEPT ![i] = currentTerm[i]]
    /\ configVersion' = [configVersion EXCEPT ![i] = configVersion[i] + 1]
    /\ config' = [config EXCEPT ![i] = newConfig]
    /\ UNCHANGED <<currentTerm, state>>

SendConfig(i, j) ==
    /\ state[j] = Secondary
    /\ IsNewerConfig(i, j)
    /\ configVersion' = [configVersion EXCEPT ![j] = configVersion[i]]
    /\ configTerm' = [configTerm EXCEPT ![j] = configTerm[i]]
    /\ config' = [config EXCEPT ![j] = config[i]]
    /\ UNCHANGED <<currentTerm, state>>

Init == 
    /\ currentTerm = [i \in Server |-> InitTerm]
    /\ state       = [i \in Server |-> Secondary]
    /\ configVersion =  [i \in Server |-> 1]
    /\ configTerm    =  [i \in Server |-> InitTerm]
    /\ \E initConfig \in SUBSET Server :
        /\ initConfig # {}
        /\ config = [i \in Server |-> initConfig]

ReconfigAction == \E s \in Server, newConfig \in SUBSET Server : Reconfig(s, newConfig)
SendConfigAction == \E s,t \in Server : SendConfig(s, t)
BecomeLeaderAction == \E i \in Server : \E Q \in Quorums(config[i]) :  BecomeLeader(i, Q)
UpdateTermsAction == \E s,t \in Server : UpdateTerms(s,t)

Next ==
    \/ ReconfigAction
    \/ SendConfigAction
    \/ BecomeLeaderAction
    \/ UpdateTermsAction

Spec == Init /\ [][Next]_vars

------------------------------------------

\* @type: (Str) => <<Int, Int>>;
CV(i) == <<configVersion[i], configTerm[i]>>
ConfigDisabled(i) == 
    \A Q \in Quorums(config[i]) : \E n \in Q : NewerConfig(CV(n), CV(i))

OnePrimaryPerTerm ==
    \A s,t \in Server : 
        (/\ state[s] = Primary 
         /\ state[t] = Primary 
         /\ currentTerm[s] = currentTerm[t]) => (s = t)

Safety == 
    /\ OnePrimaryPerTerm

CONSTANT
    \* @type: Int;
    MaxTerm,
    \* @type: Int;
    MaxLogLen,
    \* @type: Int;
    MaxConfigVersion

SeqOf(set, n) == UNION {[1..m -> set] : m \in 0..n}
BoundedSeq(S, n) == SeqOf(S, n)
NatFinite == 0..3
PositiveNat == 1..3
NumRandSubsets == 13

TypeOK ==
    /\ currentTerm \in [Server -> Nat]
    /\ state \in [Server -> {Secondary, Primary}]
    /\ config \in [Server -> SUBSET Server]
    /\ configVersion \in [Server -> Nat]
    /\ configTerm \in [Server -> Nat]

TypeOKRandom == 
    /\ currentTerm \in RandomSubset(3, [Server -> InitTerm..MaxTerm])
    /\ state \in RandomSubset(NumRandSubsets, [Server -> {Secondary, Primary}])
    /\ config \in RandomSubset(NumRandSubsets, [Server -> SUBSET Server])
    /\ configVersion \in RandomSubset(NumRandSubsets, [Server -> 0..MaxConfigVersion])
    /\ configTerm \in RandomSubset(NumRandSubsets, [Server -> InitTerm..MaxTerm])

StateConstraint == \A s \in Server :
                    /\ currentTerm[s] <= MaxTerm
                    /\ configVersion[s] <= MaxConfigVersion

NextUnchanged == UNCHANGED vars

Symmetry == Permutations(Server)

Test == TRUE

=============================================================================
