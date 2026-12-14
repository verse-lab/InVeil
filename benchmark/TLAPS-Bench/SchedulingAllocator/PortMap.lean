import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.Sequences

/-! The port's vocabulary on this counterpart's states (α). The port's sorts
are the counterpart's abbreviations: `client` and `resource` are `Bool`,
`resourceSet` is `Bool × Bool` (one flag per resource), `requests` is one row
per client and `clientSeq` is `List client`. The fields are declared
identically in both models. -/

set_option autoImplicit false

-- The port's sorts that the counterpart keeps as abbreviations of the same name.
abbrev port_client := client
abbrev port_resource := resource
abbrev port_resourceSet := resourceSet
abbrev port_requests := requests
abbrev port_clientSeq := clientSeq

-- `Clients`, `Resources`: both clients and both resources of the instance.
def port_Clients : client → Bool := fun _ => true
def port_Resources : resource → Bool := fun _ => true

-- `numClients`, `clientIdx`, `numResources`, `resourceIdx`: the instance's
-- sizes and index bijections (`false` is 0, `true` is 1).
def port_numClients : Int := 2
def port_clientIdx : client → Int := fun c => if c then 1 else 0
def port_numResources : Int := 2
def port_resourceIdx : resource → Int := fun r => if r then 1 else 0

-- The Boolean pair is the full powerset of the two configured resources.
instance : TLA.FinSet resource resourceSet where
  mem r s := rowMem s r
  empty := (false, false)
  insert r s := if r then (s.1, true) else (true, s.2)
  remove r s := if r then (s.1, false) else (false, s.2)
  inter s t := (s.1 && t.1, s.2 && t.2)
  union s t := (s.1 || t.1, s.2 || t.2)
  diff s t := (s.1 && !t.1, s.2 && !t.2)
  card s := (if s.1 then 1 else 0) + (if s.2 then 1 else 0)

def port_rowDiff : resourceSet → resourceSet → resourceSet := rowDiff

-- Request maps: `requestEmpty`; `requestRow` and `requestUpdate` are the
-- counterpart's (every client is in `Clients`, so `request_update`'s guard
-- always holds).
def port_requestEmpty : requests := ((false, false), (false, false))
def port_requestRow : requests → client → resourceSet := requestRow
def port_requestUpdate : requests → client → resourceSet → requests := requestUpdate

-- `outsideUnsat`: `ReadUnsat` for a client outside `Clients`, of which there
-- is none here: `false`.
def port_outsideUnsat : requests → client → resource → Bool := fun _ _ _ => false

-- List supplies TLA.TSeq with one-based reads. The model keeps Drop explicit.
def port_seqDrop : clientSeq → Int → clientSeq :=
  fun s i => if 1 ≤ i then s.eraseIdx (i - 1).toNat else s
