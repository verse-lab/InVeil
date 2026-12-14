local instance : TLA.FinSet Bool (OrdList Bool) := TLA.FinSet.ofLawfulTSet

set_option veil.violationIsError true in
#model_check { ids := OrdList Bool, journalSeq := List Bool } { }
