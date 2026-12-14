import CRDT
import TraceRefinement

namespace CRDTTraceGoals

open Classical

noncomputable section

private abbrev State (node : Type) := CRDT.State (CRDT.FieldAbstractType node)

def typeOK {node : Type} (th : CRDT.Theory node) (s : State node) : Prop :=
  ∀ n o, if th.inNode n ∧ th.inNode o then 0 ≤ s.counter n o else s.counter n o = 0

def safety {node : Type} (th : CRDT.Theory node) (s : State node) : Prop :=
  ∀ n o, th.inNode n → th.inNode o → s.counter o n ≤ s.counter n n

def agreeing {node : Type} (th : CRDT.Theory node) (s : State node) : Prop :=
  ∀ n o v, th.inNode n → th.inNode o → th.inNode v → s.counter n v = s.counter o v

def monotonic {node : Type} (th : CRDT.Theory node) (before after : State node) : Prop :=
  ∀ n o, th.inNode n → th.inNode o → before.counter n o ≤ after.counter n o

def gossip {node : Type} (th : CRDT.Theory node) (n o : node)
    (before after : State node) : Prop :=
  th.inNode n ∧ th.inNode o ∧
    ∀ row col, after.counter row col =
      if row = o ∧ th.inNode col then max (before.counter n col) (before.counter o col)
      else before.counter row col

def gossipMove {node : Type} (th : CRDT.Theory node) (n o : node)
    (before after : State node) : Prop :=
  before ≠ after ∧ gossip th n o before after

def gossipOrStutter {node : Type} (th : CRDT.Theory node)
    (before after : State node) : Prop :=
  (∃ n o, gossip th n o before after) ∨ before = after

def gossipFairness {node : Type} (th : CRDT.Theory node) (states : Nat → State node) : Prop :=
  ∀ n o, th.inNode n → th.inNode o → TlapsBench.weaklyFair (gossipMove th n o) states

def ogSpec {node : Type} [Inhabited node] (th : CRDT.Theory node) (states : Nat → State node) : Prop :=
  (CRDT.relationalTransitionSystem node).assumptions th ∧
  (∀ k, typeOK th (states k) ∧ safety th (states k)) ∧
  (∀ k, gossipOrStutter th (states k) (states (k + 1))) ∧
  (∀ start, gossipFairness th (fun k => states (start + k)))

def fairSpec {node : Type} [Inhabited node] (th : CRDT.Theory node) (states : Nat → State node) : Prop :=
  TlapsBench.behavior (CRDT.relationalTransitionSystem node) th states ∧
  gossipFairness th states ∧
  ∃ start, ∀ k ≥ start, gossipOrStutter th (states k) (states (k + 1))

def Monotonicity (node : Type) [Inhabited node] : Prop :=
  ∀ th states, TlapsBench.behavior (CRDT.relationalTransitionSystem node) th states →
    ∀ k, monotonic th (states k) (states (k + 1)) ∨ states k = states (k + 1)

def OGLiveness (node : Type) [Inhabited node] : Prop :=
  ∀ (th : CRDT.Theory node) states, ogSpec th states → ∃ k, agreeing th (states k)

def Convergence (node : Type) [Inhabited node] : Prop :=
  ∀ (th : CRDT.Theory node) states, fairSpec th states → ∀ start, ∃ k ≥ start, agreeing th (states k)

end

end CRDTTraceGoals
