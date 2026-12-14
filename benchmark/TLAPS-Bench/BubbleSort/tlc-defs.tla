FiniteInit == A = <<3,1,2>> /\ Init
DoneCorrect == pc = "Done" => IsSorted(A) /\ IsPermOf(A, A0)
