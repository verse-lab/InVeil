import VeilRefinement

/-! A consumed message becomes a persistent abstract fact. No concrete history
field is added. Run with `lake env lean VeilRefinement/examples/Relational.lean`. -/
open Lean Veil Veil.ModelChecker.Refinement
set_option veil.violationIsError false
set_option refinement.execution "interpreted"

veil module Message
individual sent : Bool
individual message : Bool
individual delivered : Bool
#gen_state
after_init { sent := false; message := false; delivered := false }
action Send { require ¬ sent; sent := true; message := true }
action Deliver { require message; message := false; delivered := true }
action Idle { require delivered }
safety [received_was_sent] delivered → sent
#gen_spec
#register_module
end Message

veil module Fact
individual fact : Bool
individual delivered : Bool
#gen_state
after_init { fact := false; delivered := false }
action Establish { require ¬ fact; fact := true }
action Receive { require fact; require ¬ delivered; delivered := true }
action Idle { require delivered }
safety [received_has_fact] delivered → fact
#gen_spec
#register_module
end Fact

refinement_map forgetful c => { fact := c.message, delivered := c.delivered }
refinement Forgetful : Message.Small {} {} => Fact.Small {} {} using forgetful

refinement_relation history c a => {
  clauses
    [delivered_eq] a.delivered = c.delivered
    [message_evidence] c.message → a.fact
    [fact_trace] a.fact → c.sent
}
refinement History : Message.Small => Fact.Small using history

refinement_relation wrong c a => {
  clauses
    [delivered_eq] a.delivered = c.delivered
    [forgotten_fact] a.fact = c.message
}
refinement Wrong : Message.Small => Fact.Small using wrong

-- Send can stutter or establish the fact. Stutter is chosen, but Receive
-- then fails. Full replay finds the other history: this is inconclusive.
refinement_relation ambiguous c a => {
  clauses
    [delivered_eq] a.delivered = c.delivered
    [receipt_evidence] c.delivered → a.fact
    [fact_trace] a.fact → c.sent
}
refinement Ambiguous : Message.Small => Fact.Small using ambiguous

-- Both histories fail: confirmation must report a real violation.
refinement_relation impossible c a => {
  clauses
    [delivered_eq] a.delivered = c.delivered
    [no_receipt] ¬ a.delivered
    [fact_trace] a.fact → c.sent
}
refinement Impossible : Message.Small => Fact.Small using impossible

-- Two histories share one concrete fingerprint. BFS expands the first;
-- a walk follows the second through a repeated send and finds the mismatch.
veil module Cycle
individual pending : Bool
#gen_state
after_init { pending := false }
action Send { require ¬ pending; pending := true }
action Drop { require pending; pending := false }
#gen_spec
#register_module
end Cycle

veil module Once
individual fact : Bool
#gen_state
after_init { fact := false }
action Establish { require ¬ fact; fact := true }
#gen_spec
#register_module
end Once

refinement_relation retained c a => {
  clauses
    [evidence] c.pending → a.fact
}
refinement Retained : Cycle.Small {} {} => Once.Small {} {} using retained

def cycleConfig : Config := { actionMap := [(`Send, .action `Establish), (`Drop, .stutter)] }

refinement_relation badInitial c a => {
  clauses
    [bad_initial] c.sent ∧ a.fact
}
refinement BadInitial : Message.Small => Fact.Small using badInitial

def config : Config := { actionMap := [(`Send, .actionOrStutter `Establish), (`Deliver, .action `Receive), (`Idle, .actionOrStutter `Idle)] }
#check_refinement Forgetful config
#check_refinement History config
#check_refinement Wrong config
#check_refinement Ambiguous config
#check_refinement Impossible config
#check_refinement History { config with mode := .simulate, numTraces := 3, maxSteps := 3, seed := 7 }
#check_refinement Ambiguous { config with mode := .simulate, numTraces := 3, maxSteps := 3, seed := 7 }
#check_refinement Impossible { config with mode := .simulate, numTraces := 3, maxSteps := 3, seed := 7 }
#check_refinement Ambiguous { config with relationCap := 1 }

#check_refinement Retained cycleConfig
#check_refinement Retained { cycleConfig with mode := .simulate, numTraces := 1, maxSteps := 4, seed := 7 }
#check_refinement BadInitial config
#check_refinement History { config with observationPaths := [
  { name := "named_idle", steps := [{ act := `Send }, { act := `Deliver }, { act := `Idle }] }] }

symbolic_refinement HistoryTransfer : Message => Fact { state_relation using history }
#check_refinement_transfer HistoryTransfer (expect := transfers)
