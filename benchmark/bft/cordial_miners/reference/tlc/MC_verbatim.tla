---------------------------- MODULE MC_verbatim ----------------------------
(* Not upstream. The source with the R0 reading only (CordialMinersSpecification.dummy-defect.tla via run.sh SPEC), *)
(* with the smallest VertexSet the ASSUMEs name: the dummy vertices. TLC stops at DVinVSAs. *)
EXTENDS CordialMinersSpecification, TLC
MCVertexSet == {DummyVertex(p) : p \in Proc}
MCChooseLeader(x) == 1
=============================================================================
