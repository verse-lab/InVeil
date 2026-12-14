CompleteGraph == [n \in Nodes |-> Nodes]
InstanceExistsPath(m, n) == m \in Nodes /\ n \in Nodes
DoneMarkedReachable == (pc = "Done") => marked = Reachable
