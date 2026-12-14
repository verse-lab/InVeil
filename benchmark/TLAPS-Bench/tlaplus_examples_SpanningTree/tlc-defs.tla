InstanceOther == CHOOSE n \in Nodes : n /= Root
InstanceLast == CHOOSE n \in Nodes : n /= Root /\ n /= InstanceOther
InstanceEdges == {{Root, InstanceOther}, {InstanceOther, InstanceLast}}
