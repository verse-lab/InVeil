-------------------------------- MODULE Tree --------------------------------
(* EXTRACT of leandernikolaus/hotstuff-ivy@21ef22e655338d70936807ea8689971e78888402 tla/Tree.tla,  *)
(* lines 1-38, verbatim. The TLAPS lemmas, the inductive invariant and its   *)
(* proof that follow in the upstream file are deliberately omitted.        *)
EXTENDS Naturals, NaturalsInduction, TLAPS, FiniteSets, SequenceTheorems

(***************************************************************************)
(* A tree of blocks.                                                       *)
(* One block is genesis                                                    *)
(***************************************************************************)
CONSTANT Blocks

Rounds == Nat \cup {-1}

ASSUME ExistsBlock == Blocks /= {}
gen == CHOOSE b \in Blocks: TRUE

(***************************************************************************)
(* Variables:                                                              *)
(* - round assigns a Round to every block.                                 *)
(* - blocks not yet added to the tree have round -1                        *)
(* - parent give for every block a parent                                  *)
(* - blocks not yet added are their own parent                             *)
(* - the genesis (root) is its own parent                                  *)
(***************************************************************************)

VARIABLE round, parent

(***************************************************************************)
(* TLAPS cannot handle recursive operator definitions.                     *)
(*                                                                         *)
(* Therefore the definition of the Ancestor operator below is a bit        *)
(* verbose.                                                                *)
(***************************************************************************)
Extend(A) == A \cup { bc \in Blocks \X Blocks: <<bc[1], parent[bc[2]]>> \in A }
A0 == { bc \in Blocks \X Blocks: bc[1] = bc[2] }

ancestors[i \in Nat] == IF i=0 THEN A0
                        ELSE Extend(ancestors[i-1])

Ancestor(b,c) == \E i \in Nat: <<b,c>> \in ancestors[i]

=============================================================================
