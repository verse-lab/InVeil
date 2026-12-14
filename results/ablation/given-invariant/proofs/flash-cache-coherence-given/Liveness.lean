import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement

/-! Revised translation of `FlashWithMutex.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/
veil module FlashProtocol

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

type node
type data

enum nodeCmd = {NODE_None, NODE_Get, NODE_GetX}
enum cacheMode = {CACHE_I, CACHE_S, CACHE_E}
enum uniCmdU = {UNI_Undef, UNI_None, UNI_Get, UNI_GetX, UNI_Put, UNI_PutX, UNI_Nak}
enum invCmdT = {INV_None, INV_Inv, INV_InvAck}
enum rpCmdT = {RP_None, RP_Replace}
enum wbCmdT = {WB_None, WB_Wb}
enum shwbCmdT = {SHWB_None, SHWB_ShWb, SHWB_FAck}
enum nakcCmdT = {NAKC_None, NAKC_Nakc}
enum reqCmd = {Get, GetX}

immutable relation isData : data → Bool
immutable individual Undef : data
-- The node a node-typed field holds while its `…Def` bit is false (`Undefined`).
immutable individual undefNode : node
-- Witnesses of `NODEFinite == IsFiniteSet(NODE)` (see the assumptions below).
immutable individual numNodes : Int
immutable function nodeIdx : node → Int

-- Home is chosen once by `Init` and never reassigned, but it is a TLA+
-- variable, so it stays a mutable component here.
individual Home : node

function procCmd : node → nodeCmd
relation invMarked : node → Bool
function cacheState : node → cacheMode
function cacheData : node → data

individual dirPending : Bool
individual dirLocal : Bool
individual dirDirty : Bool
individual dirHeadVld : Bool
individual dirHeadPtr : node
individual dirHeadPtrDef : Bool
individual dirShrVld : Bool
relation dirShrSet : node → Bool
individual dirShrSetUndef : Bool
relation dirInvSet : node → Bool
individual dirInvSetUndef : Bool

individual memData : data

function uniCmd : node → uniCmdU
function uniProc : node → node
relation uniProcDef : node → Bool
function uniData : node → data

function invMsgCmd : node → invCmdT
function rpMsgCmd : node → rpCmdT

individual wbCmd : wbCmdT
individual wbProc : node
individual wbProcDef : Bool
individual wbData : data

individual shwbCmd : shwbCmdT
individual shwbProc : node
individual shwbProcDef : Bool
individual shwbData : data

individual nakcCmd : nakcCmdT

individual currData : data
individual prevData : data

individual pendReqSrc : node
individual pendReqSrcDef : Bool
individual pendReqCmd : uniCmdU
individual collecting : Bool

individual fwdCmd : uniCmdU
individual fwdSrc : node
individual fwdSrcDef : Bool

#gen_state

assumption [data_nonempty] ∃ D, isData D
assumption [undef_not_data] ¬ isData Undef
-- `ASSUME NODEFinite == IsFiniteSet(NODE)`: `nodeIdx` injects `NODE` into
-- `0 .. numNodes-1`. A set is finite iff such an injection exists, and
-- `numNodes`/`nodeIdx` are universally quantified theory constants, so these
-- two assumptions are `IsFiniteSet(NODE)` with its existentials Skolemized.
assumption [node_finite_range] ∀ n : node, 0 ≤ nodeIdx n ∧ nodeIdx n < numNodes
assumption [node_finite_injective] ∀ n1 n2 : node, nodeIdx n1 = nodeIdx n2 → n1 = n2

-- `InvNodes(exclude)` without the exclusion set; each use intersects it with
-- its own `N ≠ …` conjuncts.
ghost relation invNode (p : node) :=
  (dirShrVld ∧ dirShrSet p) ∨ (dirHeadVld ∧ dirHeadPtrDef ∧ dirHeadPtr = p)

after_init {
  let d : data :| isData d
  Home := *
  procCmd N := NODE_None
  invMarked N := false
  cacheState N := CACHE_I
  cacheData N := Undef
  dirPending := false
  dirLocal := false
  dirDirty := false
  dirHeadVld := false
  dirHeadPtr := undefNode
  dirHeadPtrDef := false
  dirShrVld := false
  dirShrSet N := false
  dirShrSetUndef := false
  dirInvSet N := false
  dirInvSetUndef := false
  memData := d
  uniCmd N := UNI_None
  uniProc N := undefNode
  uniProcDef N := false
  uniData N := Undef
  invMsgCmd N := INV_None
  rpMsgCmd N := RP_None
  wbCmd := WB_None
  wbProc := undefNode
  wbProcDef := false
  wbData := Undef
  shwbCmd := SHWB_None
  shwbProc := undefNode
  shwbProcDef := false
  shwbData := Undef
  nakcCmd := NAKC_None
  currData := d
  prevData := d
  pendReqSrc := undefNode
  pendReqSrcDef := false
  pendReqCmd := UNI_Undef
  collecting := false
  fwdCmd := UNI_None
  fwdSrc := undefNode
  fwdSrcDef := false
}

action Store (src : node) (d : data) {
  require isData d
  require cacheState src = CACHE_E
  cacheData src := d
  currData := d
}

action PI_Remote (src : node) (c : reqCmd) {
  require src ≠ Home
  require procCmd src = NODE_None
  require cacheState src = CACHE_I
  if c = Get then
    procCmd src := NODE_Get
    uniCmd src := UNI_Get
  else
    procCmd src := NODE_GetX
    uniCmd src := UNI_GetX
  uniProc src := Home
  uniProcDef src := true
  uniData src := Undef
}

action PI_Local_Get_Get {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_I
  require ¬ dirPending
  require dirDirty
  procCmd Home := NODE_Get
  dirPending := true
  uniCmd Home := UNI_Get
  uniProc Home := dirHeadPtr
  uniProcDef Home := dirHeadPtrDef
  uniData Home := Undef
  -- `Dir.HeadPtr # Home` also holds when the pointer is `Undefined`.
  if ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ Home then
    fwdCmd := UNI_Get
  pendReqSrc := Home
  pendReqSrcDef := true
  pendReqCmd := UNI_Get
  collecting := false
}

action PI_Local_Get_Put {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_I
  require ¬ dirPending
  require ¬ dirDirty
  dirLocal := true
  if invMarked Home then
    cacheState Home := CACHE_I
    cacheData Home := Undef
  else
    cacheState Home := CACHE_S
    cacheData Home := memData
  procCmd Home := NODE_None
  invMarked Home := false
}

action PI_Local_GetX_GetX {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_I ∨ cacheState Home = CACHE_S
  require ¬ dirPending
  require dirDirty
  procCmd Home := NODE_GetX
  dirPending := true
  uniCmd Home := UNI_GetX
  uniProc Home := dirHeadPtr
  uniProcDef Home := dirHeadPtrDef
  uniData Home := Undef
  if ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ Home then
    fwdCmd := UNI_GetX
  pendReqSrc := Home
  pendReqSrcDef := true
  pendReqCmd := UNI_GetX
  collecting := false
}

-- The `_Inv` / `_Grant` disjuncts of the source are selected by `Dir.HeadVld`,
-- which is exactly what distinguishes their guards.
action PI_Local_GetX_PutX {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_I ∨ cacheState Home = CACHE_S
  require ¬ dirPending
  require ¬ dirDirty
  procCmd Home := NODE_None
  invMarked Home := false
  cacheState Home := CACHE_E
  cacheData Home := memData
  if dirHeadVld then
    dirInvSet N := if invNode N ∧ N ≠ Home then true else false
    dirInvSetUndef := false
    invMsgCmd N := if (invNode N ∧ N ≠ Home) then INV_Inv else INV_None
    dirPending := true
    dirLocal := true
    dirDirty := true
    dirHeadVld := false
    dirHeadPtr := undefNode
    dirHeadPtrDef := false
    dirShrVld := false
    dirShrSet N := false
    dirShrSetUndef := false
    pendReqSrc := Home
    pendReqSrcDef := true
    collecting := true
    prevData := currData
  else
    dirLocal := true
    dirDirty := true
}

action PI_Remote_PutX (dst : node) {
  require dst ≠ Home
  require procCmd dst = NODE_None
  require cacheState dst = CACHE_E
  wbCmd := WB_Wb
  wbProc := dst
  wbProcDef := true
  wbData := cacheData dst
  cacheState dst := CACHE_I
  cacheData dst := Undef
}

action PI_Local_PutX {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_E
  memData := cacheData Home
  cacheState Home := CACHE_I
  cacheData Home := Undef
  dirDirty := false
  if ¬ dirPending then
    dirLocal := false
}

action PI_Remote_Replace (src : node) {
  require src ≠ Home
  require procCmd src = NODE_None
  require cacheState src = CACHE_S
  cacheState src := CACHE_I
  cacheData src := Undef
  rpMsgCmd src := RP_Replace
}

action PI_Local_Replace {
  require procCmd Home = NODE_None
  require cacheState Home = CACHE_S
  dirLocal := false
  cacheState Home := CACHE_I
  cacheData Home := Undef
}

action NI_Nak (dst : node) {
  require uniCmd dst = UNI_Nak
  uniCmd dst := UNI_None
  uniProc dst := undefNode
  uniProcDef dst := false
  uniData dst := Undef
  procCmd dst := NODE_None
  invMarked dst := false
}

action NI_Nak_Clear {
  require nakcCmd = NAKC_Nakc
  nakcCmd := NAKC_None
  dirPending := false
}

action NI_Local_Get_Nak (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_Get
  require uniProcDef src ∧ uniProc src = Home
  require rpMsgCmd src ≠ RP_Replace
  require dirPending
    ∨ (dirDirty ∧ dirLocal ∧ cacheState Home ≠ CACHE_E)
    ∨ (dirDirty ∧ ¬ dirLocal ∧ dirHeadPtrDef ∧ dirHeadPtr = src)
  uniCmd src := UNI_Nak
  uniProc src := Home
  uniProcDef src := true
  uniData src := Undef
}

action NI_Local_Get_Get (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_Get
  require uniProcDef src ∧ uniProc src = Home
  require rpMsgCmd src ≠ RP_Replace
  require ¬ dirPending
  require dirDirty
  require ¬ dirLocal
  require ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ src
  dirPending := true
  uniCmd src := UNI_Get
  uniProc src := dirHeadPtr
  uniProcDef src := dirHeadPtrDef
  uniData src := Undef
  if ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ Home then
    fwdCmd := UNI_Get
  pendReqSrc := src
  pendReqSrcDef := true
  pendReqCmd := UNI_Get
  collecting := false
}

action NI_Local_Get_Put (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_Get
  require uniProcDef src ∧ uniProc src = Home
  require rpMsgCmd src ≠ RP_Replace
  require ¬ dirPending
  require dirDirty → (dirLocal ∧ cacheState Home = CACHE_E)
  let wasDirty := dirDirty
  let oldMem := memData
  let homeData := cacheData Home
  if wasDirty then
    dirDirty := false
    dirHeadVld := true
    dirHeadPtr := src
    dirHeadPtrDef := true
    memData := homeData
    cacheState Home := CACHE_S
    uniData src := homeData
  else
    if dirHeadVld then
      dirInvSet N := if dirShrSet N ∨ N = src then true else false
      dirInvSetUndef := dirShrSetUndef
      dirShrSet src := true
      dirShrVld := true
    else
      dirHeadVld := true
      dirHeadPtr := src
      dirHeadPtrDef := true
    uniData src := oldMem
  uniCmd src := UNI_Put
  uniProc src := Home
  uniProcDef src := true
}

action NI_Remote_Nak (src : node) (dst : node) {
  require src ≠ dst
  require dst ≠ Home
  require uniCmd src = UNI_Get ∨ uniCmd src = UNI_GetX
  require uniProcDef src ∧ uniProc src = dst
  require cacheState dst ≠ CACHE_E
  uniCmd src := UNI_Nak
  uniProc src := dst
  uniProcDef src := true
  uniData src := Undef
  nakcCmd := NAKC_Nakc
  fwdCmd := UNI_None
  fwdSrc := src
  fwdSrcDef := true
}

action NI_Remote_Get_Put (src : node) (dst : node) {
  require src ≠ dst
  require dst ≠ Home
  require uniCmd src = UNI_Get
  require uniProcDef src ∧ uniProc src = dst
  require cacheState dst = CACHE_E
  let dstData := cacheData dst
  cacheState dst := CACHE_S
  uniCmd src := UNI_Put
  uniProc src := dst
  uniProcDef src := true
  uniData src := dstData
  fwdCmd := UNI_None
  fwdSrc := src
  fwdSrcDef := true
  if src ≠ Home then
    shwbCmd := SHWB_ShWb
    shwbProc := src
    shwbProcDef := true
    shwbData := dstData
}

action NI_Local_GetX_Nak (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_GetX
  require uniProcDef src ∧ uniProc src = Home
  require dirPending
    ∨ (dirDirty ∧ dirLocal ∧ cacheState Home ≠ CACHE_E)
    ∨ (dirDirty ∧ ¬ dirLocal ∧ dirHeadPtrDef ∧ dirHeadPtr = src)
  uniCmd src := UNI_Nak
  uniProc src := Home
  uniProcDef src := true
  uniData src := Undef
}

action NI_Local_GetX_GetX (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_GetX
  require uniProcDef src ∧ uniProc src = Home
  require ¬ dirPending
  require dirDirty
  require ¬ dirLocal
  require ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ src
  dirPending := true
  uniCmd src := UNI_GetX
  uniProc src := dirHeadPtr
  uniProcDef src := dirHeadPtrDef
  uniData src := Undef
  if ¬ dirHeadPtrDef ∨ dirHeadPtr ≠ Home then
    fwdCmd := UNI_GetX
  pendReqSrc := src
  pendReqSrcDef := true
  pendReqCmd := UNI_GetX
  collecting := false
}

-- The three disjuncts are guarded by `Dir.Dirty` and `NoOtherSharers(src)`.
action NI_Local_GetX_PutX (src : node) {
  require src ≠ Home
  require uniCmd src = UNI_GetX
  require uniProcDef src ∧ uniProc src = Home
  require ¬ dirPending
  require dirDirty → (dirLocal ∧ cacheState Home = CACHE_E)
  let wasDirty := dirDirty
  let wasLocal := dirLocal
  let homeData := cacheData Home
  -- NoOtherSharers(src) == Dir.HeadVld => (Dir.HeadPtr = src /\ Dir.ShrSet \subseteq {src}).
  -- `Undefined \in Dir.ShrSet` falsifies `\subseteq {src}`, since `src \in NODE`.
  let noOther := ¬ dirHeadVld ∨
    (dirHeadPtrDef ∧ dirHeadPtr = src ∧ ¬ dirShrSetUndef ∧ ∀ N, dirShrSet N → N = src)
  if wasDirty then
    uniData src := homeData
    dirLocal := false
    dirDirty := true
    dirHeadVld := true
    dirHeadPtr := src
    dirHeadPtrDef := true
    dirShrVld := false
    dirShrSet N := false
    dirShrSetUndef := false
    dirInvSet N := false
    dirInvSetUndef := false
    cacheState Home := CACHE_I
    cacheData Home := Undef
  else
    if noOther then
      uniData src := memData
      dirLocal := false
      dirDirty := true
      dirHeadVld := true
      dirHeadPtr := src
      dirHeadPtrDef := true
      dirShrVld := false
      dirShrSet N := false
      dirShrSetUndef := false
      dirInvSet N := false
      dirInvSetUndef := false
      if wasLocal ∧ procCmd Home = NODE_Get then
        invMarked Home := true
      cacheState Home := CACHE_I
      cacheData Home := Undef
    else
      uniData src := memData
      dirInvSet N := if invNode N ∧ N ≠ Home ∧ N ≠ src then true else false
      dirInvSetUndef := false
      invMsgCmd N := if (invNode N ∧ N ≠ Home ∧ N ≠ src) then INV_Inv else INV_None
      dirPending := true
      dirLocal := false
      dirDirty := true
      dirHeadVld := true
      dirHeadPtr := src
      dirHeadPtrDef := true
      dirShrVld := false
      dirShrSet N := false
      dirShrSetUndef := false
      if wasLocal then
        if procCmd Home = NODE_Get then
          invMarked Home := true
        cacheState Home := CACHE_I
        cacheData Home := Undef
      pendReqSrc := src
      pendReqSrcDef := true
      pendReqCmd := UNI_GetX
      collecting := true
      prevData := currData
  uniCmd src := UNI_PutX
  uniProc src := Home
  uniProcDef src := true
}

action NI_Remote_GetX_PutX (src : node) (dst : node) {
  require src ≠ dst
  require dst ≠ Home
  require uniCmd src = UNI_GetX
  require uniProcDef src ∧ uniProc src = dst
  require cacheState dst = CACHE_E
  let dstData := cacheData dst
  cacheState dst := CACHE_I
  cacheData dst := Undef
  uniCmd src := UNI_PutX
  uniProc src := dst
  uniProcDef src := true
  uniData src := dstData
  fwdCmd := UNI_None
  fwdSrc := src
  fwdSrcDef := true
  if src ≠ Home then
    shwbCmd := SHWB_FAck
    shwbProc := src
    shwbProcDef := true
    shwbData := Undef
}

action NI_Local_Put {
  require uniCmd Home = UNI_Put
  let d := uniData Home
  uniCmd Home := UNI_None
  uniProc Home := undefNode
  uniProcDef Home := false
  uniData Home := Undef
  dirPending := false
  dirDirty := false
  dirLocal := true
  memData := d
  if invMarked Home then
    cacheState Home := CACHE_I
    cacheData Home := Undef
  else
    cacheState Home := CACHE_S
    cacheData Home := d
  procCmd Home := NODE_None
  invMarked Home := false
}

action NI_Remote_Put (dst : node) {
  require dst ≠ Home
  require uniCmd dst = UNI_Put
  let d := uniData dst
  uniCmd dst := UNI_None
  uniProc dst := undefNode
  uniProcDef dst := false
  uniData dst := Undef
  if invMarked dst then
    cacheState dst := CACHE_I
    cacheData dst := Undef
  else
    cacheState dst := CACHE_S
    cacheData dst := d
  procCmd dst := NODE_None
  invMarked dst := false
}

action NI_Local_PutXAcksDone {
  require uniCmd Home = UNI_PutX
  let d := uniData Home
  uniCmd Home := UNI_None
  uniProc Home := undefNode
  uniProcDef Home := false
  uniData Home := Undef
  dirPending := false
  dirLocal := true
  dirHeadVld := false
  dirHeadPtr := undefNode
  dirHeadPtrDef := false
  procCmd Home := NODE_None
  invMarked Home := false
  cacheState Home := CACHE_E
  cacheData Home := d
}

action NI_Remote_PutX (dst : node) {
  require dst ≠ Home
  require uniCmd dst = UNI_PutX
  require procCmd dst = NODE_GetX
  let d := uniData dst
  uniCmd dst := UNI_None
  uniProc dst := undefNode
  uniProcDef dst := false
  uniData dst := Undef
  procCmd dst := NODE_None
  invMarked dst := false
  cacheState dst := CACHE_E
  cacheData dst := d
}

action NI_Inv (dst : node) {
  require dst ≠ Home
  require invMsgCmd dst = INV_Inv
  invMsgCmd dst := INV_InvAck
  if procCmd dst = NODE_Get then
    invMarked dst := true
  cacheState dst := CACHE_I
  cacheData dst := Undef
}

action NI_InvAck (src : node) {
  require src ≠ Home
  require invMsgCmd src = INV_InvAck
  require dirPending
  require dirInvSet src
  invMsgCmd src := INV_None
  if (∃ N, N ≠ src ∧ dirInvSet N) ∨ dirInvSetUndef then
    dirInvSet src := false
  else
    dirInvSet src := false
    dirPending := false
    if dirLocal ∧ ¬ dirDirty then
      dirLocal := false
    collecting := false
}

action NI_Wb {
  require wbCmd = WB_Wb
  let d := wbData
  wbCmd := WB_None
  wbProc := undefNode
  wbProcDef := false
  wbData := Undef
  dirDirty := false
  dirHeadVld := false
  dirHeadPtr := undefNode
  dirHeadPtrDef := false
  memData := d
}

action NI_FAck {
  require shwbCmd = SHWB_FAck
  let p := shwbProc
  let pDef := shwbProcDef
  shwbCmd := SHWB_None
  shwbProc := undefNode
  shwbProcDef := false
  shwbData := Undef
  dirPending := false
  if dirDirty then
    dirHeadPtr := p
    dirHeadPtrDef := pDef
}

action NI_ShWb {
  require shwbCmd = SHWB_ShWb
  let p := shwbProc
  let pDef := shwbProcDef
  let d := shwbData
  shwbCmd := SHWB_None
  shwbProc := undefNode
  shwbProcDef := false
  shwbData := Undef
  dirPending := false
  dirDirty := false
  dirShrVld := true
  dirInvSet N := if dirShrSet N ∨ (pDef ∧ N = p) then true else false
  dirInvSetUndef := if dirShrSetUndef ∨ ¬ pDef then true else false
  dirShrSet N := if dirShrSet N ∨ (pDef ∧ N = p) then true else false
  dirShrSetUndef := if dirShrSetUndef ∨ ¬ pDef then true else false
  memData := d
}

action NI_Replace (src : node) {
  require rpMsgCmd src = RP_Replace
  rpMsgCmd src := RP_None
  if dirShrVld then
    dirShrSet src := false
    dirInvSet src := false
}

-- [Next]_vars permits indefinite stuttering when all fair handlers are disabled.
action stutter { pure () }

-- TypeOK. Every clause that Veil's sorts already enforce is omitted; what
-- remains is the part the source can actually violate.
safety [TypeOK]
  isData memData ∧ isData currData ∧ isData prevData ∧
  -- `CacheData`, `UniMsg[i].Data`, `WbMsg.Data`, `ShWbMsg.Data \in DataU`:
  -- the `data` sort has elements outside `DATA \cup {Undefined}`
  (∀ N, isData (cacheData N) ∨ cacheData N = Undef) ∧
  (∀ N, isData (uniData N) ∨ uniData N = Undef) ∧
  (isData wbData ∨ wbData = Undef) ∧
  (isData shwbData ∨ shwbData = Undef) ∧
  ¬ dirShrSetUndef ∧ ¬ dirInvSetUndef ∧
  (∀ N, uniCmd N ≠ UNI_Undef) ∧
  fwdCmd ≠ UNI_Undef

safety [CacheDataProp]
  ∀ p,
    (cacheState p = CACHE_E → cacheData p = currData) ∧
    (cacheState p = CACHE_S →
      (collecting → cacheData p = prevData) ∧
      (¬ collecting → cacheData p = currData))

safety [MemDataProp]
  ¬ dirDirty → memData = currData

safety [Lemma_1]
  ∀ dst, cacheState dst = CACHE_E →
    dirDirty ∧
    wbCmd ≠ WB_Wb ∧
    shwbCmd ≠ SHWB_ShWb ∧
    (∀ p, p ≠ dst → cacheState p ≠ CACHE_E) ∧
    uniCmd Home ≠ UNI_Put ∧
    (∀ q, uniCmd q ≠ UNI_PutX)

safety [Lemma_2]
  ∀ src dst,
    (src ≠ dst ∧ dst ≠ Home ∧
     uniCmd src = UNI_Get ∧ uniProcDef src ∧ uniProc src = dst) →
    dirPending ∧ ¬ dirLocal ∧
    pendReqSrcDef ∧ pendReqSrc = src ∧ fwdCmd = UNI_Get

safety [Lemma_3]
  ∀ src dst,
    (src ≠ dst ∧ dst ≠ Home ∧
     uniCmd src = UNI_GetX ∧ uniProcDef src ∧ uniProc src = dst) →
    dirPending ∧ ¬ dirLocal ∧
    pendReqSrcDef ∧ pendReqSrc = src ∧ fwdCmd = UNI_GetX

safety [Lemma_4]
  ∀ p,
    (p ≠ Home ∧ invMsgCmd p = INV_InvAck) →
    dirPending ∧ collecting ∧
    nakcCmd = NAKC_None ∧ shwbCmd = SHWB_None ∧
    (∀ q,
      ((uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) →
        uniProcDef q ∧ uniProc q = Home) ∧
      (uniCmd q = UNI_PutX →
        uniProcDef q ∧ uniProc q = Home ∧ pendReqSrcDef ∧ pendReqSrc = q))

-- FairSpec uses one weak-fairness condition per handler disjunction.
-- Remote handlers with an omitted destination range over every node.
-- The two local Put handlers belong only to the current Home's disjunction.
-- Every fair handler changes its message or protocol state.
temporal [ReqProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ∀ n : node, ⌜ procCmd n ≠ NODE_None ⌝ ↝ ⌜ procCmd n = NODE_None ⌝

temporal [DirProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ⌜ dirPending ⌝ ↝ ⌜ ¬ dirPending ⌝

temporal [UniProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ∀ n : node, ⌜ uniCmd n ≠ UNI_None ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝

temporal [InvProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ∀ n : node, ⌜ invMsgCmd n ≠ INV_None ⌝ ↝ ⌜ invMsgCmd n = INV_None ⌝

temporal [RpProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ∀ n : node, ⌜ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ rpMsgCmd n = RP_None ⌝

temporal [WbProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ⌜ wbCmd = WB_Wb ⌝ ↝ ⌜ wbCmd = WB_None ⌝

temporal [ShWbProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ⌜ shwbCmd ≠ SHWB_None ⌝ ↝ ⌜ shwbCmd = SHWB_None ⌝

temporal [NakcProgress]
  ((∀ n : node,
      𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n
          ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n
          ∨ NI_Remote_Put n ∨ NI_Remote_PutX n
          ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone))
          ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧
      𝒲ℱ (NI_Inv n ∨ NI_InvAck n) ∧ 𝒲ℱ (NI_Replace n)) ∧
    𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ NI_Wb ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) →
  ⌜ nakcCmd = NAKC_Nakc ⌝ ↝ ⌜ nakcCmd = NAKC_None ⌝

-- lemma module TemporalGlue
section
/-- Eliminate a value fixed in front of a leads-to: if every `F x` leads to `G`,
and every `P` state is in some `F x`, then `P` leads to `G`. -/
theorem leads_to_exists_elim {σ : Type} {α : Type} (F : α → Lentil.pred σ) (P G : Lentil.pred σ) :
    ((∀ x, F x ↝ G) ∧ (P ⇒ ∃ x, F x)) |-tl- (P ↝ G) := by
  tstart hLat hCover
  tunfold Lentil.leads_to Lentil.always_implies at *
  trewrite [← Lentil.always_forall] at hLat
  tmonotone
  tintro hp
  tspecialize hCover hp
  trcases hCover with ⟨m, hm⟩
  tspecialize hLat m
  tapply hLat
  tassumption

/-- An always-implication is a leads-to. -/
theorem implies_leads_to {σ : Type} (P Q : Lentil.pred σ) :
    (P ⇒ Q) |-tl- (P ↝ Q) := by
  tstart h
  tunfold Lentil.leads_to Lentil.always_implies at *
  tmonotone
  tintro hp
  tapply Lentil.now_weaken_to_eventually
  tspecialize h hp
  tassumption
end

invariant [TypeOK_memData]
  isData memData

invariant [TypeOK_currData]
  isData currData

invariant [TypeOK_prevData]
  isData prevData

invariant [TypeOK_cacheData]
  ∀ N, isData (cacheData N) ∨ cacheData N = Undef

invariant [TypeOK_uniData]
  ∀ N, isData (uniData N) ∨ uniData N = Undef

invariant [TypeOK_wbData]
  isData wbData ∨ wbData = Undef

invariant [TypeOK_shwbData]
  isData shwbData ∨ shwbData = Undef

invariant [TypeOK_shrSet]
  ¬ dirShrSetUndef

invariant [TypeOK_invSet]
  ¬ dirInvSetUndef

invariant [TypeOK_uniCmd]
  ∀ N, uniCmd N ≠ UNI_Undef

invariant [TypeOK_fwdCmd]
  fwdCmd ≠ UNI_Undef

invariant [UndefFields_dirHeadPtr]
  ¬ dirHeadPtrDef → dirHeadPtr = undefNode

invariant [UndefFields_uniProc]
  ∀ N, ¬ uniProcDef N → uniProc N = undefNode

invariant [UndefFields_wbProc]
  ¬ wbProcDef → wbProc = undefNode

invariant [UndefFields_shwbProc]
  ¬ shwbProcDef → shwbProc = undefNode

invariant [UndefFields_pendReqSrc]
  ¬ pendReqSrcDef → pendReqSrc = undefNode

invariant [UndefFields_fwdSrc]
  ¬ fwdSrcDef → fwdSrc = undefNode

-- InvOwner_E, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_E_headVld]
  ∀ p, p ≠ Home → cacheState p = CACHE_E → dirHeadVld

invariant [InvOwner_E_head]
  ∀ p, p ≠ Home → cacheState p = CACHE_E → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p)))

-- InvOwner_PutX, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_PutX_headVld]
  ∀ p, p ≠ Home → uniCmd p = UNI_PutX → dirHeadVld

invariant [InvOwner_PutX_head]
  ∀ p, p ≠ Home → uniCmd p = UNI_PutX → ((dirHeadPtrDef ∧ dirHeadPtr = p) ∨ (shwbCmd = SHWB_FAck ∧ (shwbProcDef ∧ shwbProc = p)))

-- InvOwner_Wb, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_Wb_procDef]
  wbCmd = WB_Wb → wbProcDef

invariant [InvOwner_Wb_procNotHome]
  wbCmd = WB_Wb → ¬ (wbProcDef ∧ wbProc = Home)

invariant [InvOwner_Wb_headVld]
  wbCmd = WB_Wb → dirHeadVld

invariant [InvOwner_Wb_head]
  wbCmd = WB_Wb → (((dirHeadPtrDef ∧ wbProcDef ∧ dirHeadPtr = wbProc) ∨ (¬ dirHeadPtrDef ∧ ¬ wbProcDef)) ∨ (shwbCmd = SHWB_FAck ∧ ((shwbProcDef ∧ wbProcDef ∧ shwbProc = wbProc) ∨ (¬ shwbProcDef ∧ ¬ wbProcDef))))

-- InvOwner_Fwd, split: each clause below is one conjunct of the source clause.
invariant [InvOwner_Fwd_headVld]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → dirHeadVld

invariant [InvOwner_Fwd_head]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirDirty → ((dirHeadPtrDef ∧ uniProcDef n ∧ dirHeadPtr = uniProc n) ∨ (¬ dirHeadPtrDef ∧ ¬ uniProcDef n))

invariant [InvOwner_FAck]
  shwbCmd = SHWB_FAck → dirDirty → (cacheState shwbProc = CACHE_E ∨ uniCmd shwbProc = UNI_PutX ∨ (wbCmd = WB_Wb ∧ ((wbProcDef ∧ shwbProcDef ∧ wbProc = shwbProc) ∨ (¬ wbProcDef ∧ ¬ shwbProcDef))))

invariant [InvHome_inv]
  invMsgCmd Home = INV_None

invariant [InvHome_rp]
  rpMsgCmd Home = RP_None

invariant [InvHome_shr]
  ¬ dirShrSet Home

invariant [InvHome_invSet]
  ¬ dirInvSet Home

-- InvDir_head, split: each clause below is one conjunct of the source clause.
invariant [InvDir_head_def]
  dirHeadVld → dirHeadPtrDef

invariant [InvDir_head_notHome]
  dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)

invariant [InvDir_shrVld]
  dirShrVld → dirHeadVld

invariant [InvDir_shrSet]
  ¬ dirShrVld → ∀ q, ¬ dirShrSet q

invariant [InvDir_dirty]
  dirDirty → ¬ dirShrVld

invariant [InvDir_dirtyRemote]
  dirDirty ∧ ¬ dirLocal → dirHeadVld

invariant [InvDir_dirtyLocal]
  dirDirty ∧ dirLocal → cacheState Home = CACHE_E

-- InvDir_homeE, split: each clause below is one conjunct of the source clause.
invariant [InvDir_homeE_dirty]
  cacheState Home = CACHE_E → dirDirty

invariant [InvDir_homeE_local]
  cacheState Home = CACHE_E → dirLocal

-- InvDir_homeS, split: each clause below is one conjunct of the source clause.
invariant [InvDir_homeS_local]
  cacheState Home = CACHE_S → dirLocal

invariant [InvDir_homeS_dirty]
  cacheState Home = CACHE_S → ¬ dirDirty

invariant [InvDir_homeS_coll]
  cacheState Home = CACHE_S → ¬ collecting

-- InvProcUni, split: each clause below is one conjunct of the source clause.
invariant [InvProcUni_none]
  ∀ n, (procCmd n = NODE_None ↔ uniCmd n = UNI_None)

invariant [InvProcUni_get]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_Put) → procCmd n = NODE_Get

invariant [InvProcUni_getX]
  ∀ n, (uniCmd n = UNI_GetX ∨ uniCmd n = UNI_PutX) → procCmd n = NODE_GetX

invariant [InvProcUni_marked]
  ∀ n, invMarked n → procCmd n = NODE_Get

invariant [InvProcUni_cache]
  ∀ n, procCmd n ≠ NODE_None → cacheState n = CACHE_I

invariant [InvProcUni_procDef]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProcDef n

invariant [InvProcUni_procSelf]
  ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → ¬ (uniProcDef n ∧ uniProc n = n)

invariant [InvProcUni_put]
  ∀ n, (uniCmd n = UNI_Put ∧ n ≠ Home) → rpMsgCmd n = RP_None

invariant [InvProcUni_fwdGet]
  ∀ n, (((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) ∧ uniCmd n = UNI_Get) → rpMsgCmd n = RP_None

-- InvFwd, split: each clause below is one conjunct of the source clause.
invariant [InvFwd_pending]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → dirPending

invariant [InvFwd_local]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ dirLocal

invariant [InvFwd_coll]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ collecting

invariant [InvFwd_srcDef]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrcDef

invariant [InvFwd_src]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → pendReqSrc = n

invariant [InvFwd_cmd]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → fwdCmd = uniCmd n

invariant [InvFwd_nakc]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → nakcCmd = NAKC_None

invariant [InvFwd_shwb]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → shwbCmd = SHWB_None

invariant [InvFwd_home]
  ∀ n, ((uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home)) → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

invariant [InvFwdCmd_range]
  fwdCmd = UNI_None ∨ fwdCmd = UNI_Get ∨ fwdCmd = UNI_GetX

-- InvFwdCmd_src, split: each clause below is one conjunct of the source clause.
invariant [InvFwdCmd_src_def]
  fwdCmd ≠ UNI_None → pendReqSrcDef

invariant [InvFwdCmd_src_fwd]
  fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))

invariant [InvPending_iff]
  dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))

-- InvPending_coll, split: each clause below is one conjunct of the source clause.
invariant [InvPending_coll_fwd]
  collecting → fwdCmd = UNI_None

invariant [InvPending_coll_nakc]
  collecting → nakcCmd = NAKC_None

invariant [InvPending_coll_shwb]
  collecting → shwbCmd = SHWB_None

invariant [InvPending_coll_home]
  collecting → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

-- InvPending_nakc, split: each clause below is one conjunct of the source clause.
invariant [InvPending_nakc_shwb]
  nakcCmd = NAKC_Nakc → shwbCmd = SHWB_None

invariant [InvPending_nakc_home]
  nakcCmd = NAKC_Nakc → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

-- InvPending_shwb, split: each clause below is one conjunct of the source clause.
invariant [InvPending_shwb_home]
  shwbCmd ≠ SHWB_None → ¬ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)

invariant [InvPending_shwb_procDef]
  shwbCmd ≠ SHWB_None → shwbProcDef

invariant [InvPending_shwb_procNotHome]
  shwbCmd ≠ SHWB_None → ¬ (shwbProcDef ∧ shwbProc = Home)

-- InvColl, split: each clause below is one conjunct of the source clause.
invariant [InvColl_shrVld]
  collecting → ¬ dirShrVld

invariant [InvColl_invSet]
  collecting → ∃ q, dirInvSet q

invariant [InvColl_fwdHomeDef]
  collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProcDef q

invariant [InvColl_fwdHome]
  collecting → ∀ q, (uniCmd q = UNI_Get ∨ uniCmd q = UNI_GetX) → uniProc q = Home

invariant [InvColl_putXHomeDef]
  collecting → ∀ q, uniCmd q = UNI_PutX → uniProcDef q

invariant [InvColl_putXHome]
  collecting → ∀ q, uniCmd q = UNI_PutX → uniProc q = Home

invariant [InvColl_putXSrcDef]
  collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrcDef

invariant [InvColl_putXSrc]
  collecting → ∀ q, uniCmd q = UNI_PutX → pendReqSrc = q

invariant [InvInvMsg]
  ∀ p, invMsgCmd p ≠ INV_None ↔ (collecting ∧ dirInvSet p)

-- InvExcl_E, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_E_dirty]
  ∀ p, cacheState p = CACHE_E → dirDirty

invariant [InvExcl_E_wb]
  ∀ p, cacheState p = CACHE_E → ¬ wbCmd = WB_Wb

invariant [InvExcl_E_shwb]
  ∀ p, cacheState p = CACHE_E → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_E_homePut]
  ∀ p, cacheState p = CACHE_E → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_E_putX]
  ∀ p, cacheState p = CACHE_E → ∀ q, ¬ uniCmd q = UNI_PutX

invariant [InvExcl_E_excl]
  ∀ p, cacheState p = CACHE_E → ∀ q, q ≠ p → ¬ cacheState q = CACHE_E

-- InvExcl_PutX, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_PutX_dirty]
  ∀ p, uniCmd p = UNI_PutX → dirDirty

invariant [InvExcl_PutX_wb]
  ∀ p, uniCmd p = UNI_PutX → ¬ wbCmd = WB_Wb

invariant [InvExcl_PutX_shwb]
  ∀ p, uniCmd p = UNI_PutX → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_PutX_homePut]
  ∀ p, uniCmd p = UNI_PutX → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_PutX_excl]
  ∀ p, uniCmd p = UNI_PutX → ∀ q, q ≠ p → ¬ uniCmd q = UNI_PutX

-- InvExcl_Wb, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_Wb_dirty]
  wbCmd = WB_Wb → dirDirty

invariant [InvExcl_Wb_shwb]
  wbCmd = WB_Wb → ¬ shwbCmd = SHWB_ShWb

invariant [InvExcl_Wb_homePut]
  wbCmd = WB_Wb → ¬ uniCmd Home = UNI_Put

-- InvExcl_ShWb, split: each clause below is one conjunct of the source clause.
invariant [InvExcl_ShWb_dirty]
  shwbCmd = SHWB_ShWb → dirDirty

invariant [InvExcl_ShWb_homePut]
  shwbCmd = SHWB_ShWb → ¬ uniCmd Home = UNI_Put

invariant [InvExcl_HomePut]
  uniCmd Home = UNI_Put → dirDirty

invariant [InvData_E]
  ∀ p, cacheState p = CACHE_E → cacheData p = currData

invariant [InvData_PutX]
  ∀ p, uniCmd p = UNI_PutX → uniData p = currData

invariant [InvData_Wb]
  wbCmd = WB_Wb → wbData = currData

invariant [InvData_ShWb]
  shwbCmd = SHWB_ShWb → shwbData = currData

invariant [InvData_HomePut]
  uniCmd Home = UNI_Put → uniData Home = currData

invariant [InvData_mem]
  ¬ dirDirty → memData = currData

-- InvData_S, split: each clause below is one conjunct of the source clause.
invariant [InvData_S_coll]
  ∀ p, cacheState p = CACHE_S → collecting → cacheData p = prevData

invariant [InvData_S_noColl]
  ∀ p, cacheState p = CACHE_S → ¬ collecting → cacheData p = currData

-- InvData_Put, split: each clause below is one conjunct of the source clause.
invariant [InvData_Put_coll]
  ∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → collecting → uniData p = prevData

invariant [InvData_Put_noColl]
  ∀ p, (uniCmd p = UNI_Put ∧ ¬ invMarked p) → ¬ collecting → uniData p = currData

invariant [InvShare_S]
  ∀ q, cacheState q = CACHE_S → (¬ dirDirty ∨ collecting ∨ shwbCmd = SHWB_ShWb ∨ uniCmd Home = UNI_Put)

invariant [InvShare_SColl]
  ∀ q, q ≠ Home → (cacheState q = CACHE_S ∧ collecting) → invMsgCmd q = INV_Inv

invariant [InvShare_SNoColl]
  ∀ q, q ≠ Home → (cacheState q = CACHE_S ∧ ¬ collecting) →
    (dirHeadVld ∧ (dirHeadPtrDef ∧ dirHeadPtr = q)) ∨ (dirShrSet q ∧ rpMsgCmd q = RP_None) ∨ (shwbCmd = SHWB_ShWb ∧ (shwbProcDef ∧ shwbProc = q) ∧ rpMsgCmd q = RP_None)

invariant [InvShare_PutColl]
  ∀ q, q ≠ Home → (uniCmd q = UNI_Put ∧ ¬ invMarked q ∧ collecting) → invMsgCmd q = INV_Inv

invariant [InvShare_PutNoColl]
  ∀ q, q ≠ Home → (uniCmd q = UNI_Put ∧ ¬ invMarked q ∧ ¬ collecting) →
    (¬ dirDirty ∧ ((dirHeadVld ∧ (dirHeadPtrDef ∧ dirHeadPtr = q)) ∨ (dirShrSet q ∧ rpMsgCmd q = RP_None))) ∨ (shwbCmd = SHWB_ShWb ∧ (shwbProcDef ∧ shwbProc = q))

-- The model's safety properties, each derived in one state from the given clauses.
derive [TypeOK] from [TypeOK_memData, TypeOK_currData, TypeOK_prevData, TypeOK_cacheData, TypeOK_uniData, TypeOK_wbData, TypeOK_shwbData, TypeOK_shrSet, TypeOK_invSet, TypeOK_uniCmd, TypeOK_fwdCmd]

derive [CacheDataProp] from [InvData_E, InvData_S_coll, InvData_S_noColl]

derive [MemDataProp] from [InvData_mem]

derive [Lemma_1] from [InvExcl_E_dirty, InvExcl_E_wb, InvExcl_E_shwb, InvExcl_E_excl, InvExcl_E_homePut, InvExcl_E_putX]

derive [Lemma_2] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_3] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_4] from [InvInvMsg, InvPending_iff, InvPending_coll_nakc, InvPending_coll_shwb, InvColl_fwdHomeDef, InvColl_fwdHome, InvColl_putXHomeDef, InvColl_putXHome, InvColl_putXSrcDef, InvColl_putXSrc]
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [ReqProgress]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [InvProcUni_none, InvProcUni_getX, InvProcUni_procDef, InvProcUni_procSelf, InvDir_dirtyRemote, InvDir_head_notHome, TypeOK_uniCmd]
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩ n
    tobtain ⟨hU, -, hRp⟩ := hFairN n
    thave h1 : ⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_getX
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave h2 : ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ↝ ⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_procDef h_InvProcUni_procSelf
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        have := Classical.em (s.cacheState (s.uniProc n) = CACHE_E)
        grind
    thave h3 : ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ↝ (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝) by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_procDef h_InvProcUni_procSelf h_InvDir_dirtyRemote h_InvDir_head_notHome
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        have hnh : ¬ n = s.Home := by grind
        by_cases hp : s.dirPending = true
        · grind
        by_cases hd : s.dirDirty = true
        swap
        · grind
        by_cases hl : s.dirLocal = true
        · by_cases he : s.cacheState s.Home = CACHE_E
          · grind
          · grind
        · by_cases hh : s.dirHeadPtrDef = true ∧ s.dirHeadPtr = n
          · grind
          · grind
    thave h4 : ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ by
      tclear * - hNext hRp h_InvProcUni_none
      trevert hNext hRp
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave h2' : ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h2 h1
    thave h12 : (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝) ↝ ⌜ uniCmd n = UNI_None ⌝ by
      trewrite [← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
    thave h3' : ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h3 h12
    thave h4' : ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h4 h3'
    thave hAll : (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ∨ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ∨ ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝) ↝ ⌜ uniCmd n = UNI_None ⌝ by
      trewrite [← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
      · tassumption
      · tassumption
    thave hCover : ⌜ procCmd n ≠ NODE_None ⌝ ⇒ (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ∨ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ∨ ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝) by
      tclear * - h_TypeOK_uniCmd h_InvProcUni_none
      tmonotone
      unveil_temporal
      have := uniCmdU_EnumClass.complete (s.uniCmd n)
      have := rpCmdT_EnumClass.complete (s.rpMsgCmd n)
      grind
    thave hId : ⌜ uniCmd n = UNI_None ⌝ ⇒ ⌜ procCmd n = NODE_None ⌝ by
      tclear * - h_InvProcUni_none
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq hCover hId hAll

set_option maxHeartbeats 400000000 in
set_option veil.smt.trust false in
prove_temporal_by [DirProgress]
  set_option maxHeartbeats 400000000 in
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [InvPending_iff, InvProcUni_none, InvProcUni_procDef, InvProcUni_procSelf, InvFwdCmd_src_fwd, InvInvMsg, InvColl_invSet, InvColl_shrVld, InvHome_inv]
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩
    thave hNk : ⌜ nakcCmd = NAKC_Nakc ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      tclear * - hNext hNakc
      trevert hNext hNakc
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave hSh : ⌜ shwbCmd ≠ SHWB_None ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      tclear * - hNext hShWb
      trevert hNext hShWb
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        have := shwbCmdT_EnumClass.complete s.shwbCmd
        grind
    thave hHP : ∀ h, ⌜ Home = h ∧ (uniCmd h = UNI_Put ∨ uniCmd h = UNI_PutX) ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      tintro h
      tobtain ⟨hU, -, -⟩ := hFairN h
      thave hres : ⌜ Home = h ∧ (uniCmd h = UNI_Put ∨ uniCmd h = UNI_PutX) ⌝ ↝ ⌜ ¬ dirPending ⌝ by
        tclear * - hNext hU h_InvProcUni_none
        trevert hNext hU
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · tmonotone
          unveil_temporal
          casesm* _ ∨ _
          all_goals grind
        · tmonotone
          unveil_temporal
          all_goals grind
        · tmonotone
          unveil_temporal
          all_goals grind
      tassumption
    thave hHome : ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      thave hc : ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ⇒ ∃ h, ⌜ Home = h ∧ (uniCmd h = UNI_Put ∨ uniCmd h = UNI_PutX) ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      tapply leads_to_exists_elim _ _ _ ⟨hHP, hc⟩
    thave hFwS : ∀ s0, ⌜ dirPending ∧ fwdCmd ≠ UNI_None ∧ pendReqSrc = s0 ⌝ ↝ (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ∨ ⌜ ¬ dirPending ⌝) by
      tintro s0
      tobtain ⟨hU, -, -⟩ := hFairN s0
      thave hres : ⌜ dirPending ∧ fwdCmd ≠ UNI_None ∧ pendReqSrc = s0 ⌝ ↝ (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ∨ ⌜ ¬ dirPending ⌝) by
        tclear * - hNext hU h_InvFwdCmd_src_fwd h_InvProcUni_procDef h_InvProcUni_procSelf
        trevert hNext hU
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · tmonotone
          unveil_temporal
          casesm* _ ∨ _
          all_goals grind
        · tmonotone
          unveil_temporal
          all_goals grind
        · tmonotone
          unveil_temporal
          have := Classical.em (s.cacheState (s.uniProc s0) = CACHE_E)
          grind
      tassumption
    thave hFw : ⌜ dirPending ∧ fwdCmd ≠ UNI_None ⌝ ↝ (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ∨ ⌜ ¬ dirPending ⌝) by
      thave hc : ⌜ dirPending ∧ fwdCmd ≠ UNI_None ⌝ ⇒ ∃ s0, ⌜ dirPending ∧ fwdCmd ≠ UNI_None ∧ pendReqSrc = s0 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      tapply leads_to_exists_elim _ _ _ ⟨hFwS, hc⟩
    thave hQd : (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ∨ ⌜ ¬ dirPending ⌝) ↝ ⌜ ¬ dirPending ⌝ by
      trewrite [← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
      · tassumption
      · tapply Lentil.leads_to_refl
    thave hFw' : ⌜ dirPending ∧ fwdCmd ≠ UNI_None ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      tapply Lentil.leads_to_trans hFw hQd
    thave hLat : ∀ k : Nat, ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < ((k : Int) : Int)) ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro k
      by_cases hk : k = 0
      · subst hk
        tclear * - h_InvColl_invSet
        tunfold Lentil.leads_to
        tmonotone
        tintro hF
        tapply Lentil.now_weaken_to_eventually
        tleft
        unveil_temporal
        grind
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        thave hNode : ∀ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝) ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
          tintro r
          tobtain ⟨-, hI, -⟩ := hFairN r
          thave hB : ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝ ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
            tclear * - hNext hI h_InvPending_iff h_InvColl_shrVld h_InvHome_inv
            trevert hNext hI
            trewrite [← Lentil.and_imp]
            tapply Lentil.wf1_original
            tsplit_ands
            · tmonotone
              unveil_temporal
              casesm* _ ∨ _
              all_goals grind
            · tmonotone
              unveil_temporal
              all_goals grind
            · tmonotone
              unveil_temporal
              all_goals grind
          thave hA : ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ↝ (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝ ∨ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝)) by
            tclear * - hNext hI h_InvPending_iff h_InvColl_shrVld h_InvHome_inv
            trevert hNext hI
            trewrite [← Lentil.and_imp]
            tapply Lentil.wf1_original
            tsplit_ands
            · tmonotone
              unveil_temporal
              casesm* _ ∨ _
              all_goals grind
            · tmonotone
              unveil_temporal
              all_goals grind
            · tmonotone
              unveil_temporal
              all_goals grind
          thave hBG : (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝ ∨ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝)) ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
            trewrite [← Lentil.leads_to_or_lhs]
            tsplit_ands
            · tassumption
            · tapply Lentil.leads_to_refl
          thave hA' : ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
            tapply Lentil.leads_to_trans hA hBG
          trewrite [← Lentil.leads_to_or_lhs]
          tsplit_ands
          · tassumption
          · tassumption
        thave hCov : ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ⌝ ⇒ (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝ ∨ ∃ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝)) by
          tclear * - h_InvInvMsg
          tmonotone
          unveil_temporal
          by_cases hx : ∃ r, s.dirInvSet r = true ∧ th.nodeIdx r = ((j : Nat) : Int)
          · obtain ⟨r, hr1, hr2⟩ := hx
            have := invCmdT_EnumClass.complete (s.invMsgCmd r)
            grind
          · grind
        thave hEx : (∃ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝)) ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
          thave hc : (∃ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝)) ⇒ ∃ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝) by
            tclear * -
            tmonotone
            tintro h
            tassumption
          tapply leads_to_exists_elim _ _ _ ⟨hNode, hc⟩
        thave hFjR : ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝ ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
          tapply implies_leads_to
          tclear * -
          tmonotone
          tintro h
          tright
          tassumption
        thave hAll : (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝ ∨ ∃ r, (⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_Inv ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j + 1 : Nat) : Int) : Int)) ∧ (readFrom th).nodeIdx r = ((j : Nat) : Int) ∧ dirInvSet r ∧ invMsgCmd r = INV_InvAck ⌝)) ↝ (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) by
          trewrite [← Lentil.leads_to_or_lhs]
          tsplit_ands
          · tassumption
          · tassumption
        thave hRhs : (⌜ ¬ dirPending ⌝ ∨ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < (((j : Nat) : Int) : Int)) ⌝) ⇒ (⌜ ¬ dirPending ⌝ ∨ ∃ d, ⌞ d < j + 1 ⌟ ∧ ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < ((d : Int) : Int)) ⌝) by
          tclear * -
          tmonotone
          trintro (h | h)
          · tleft
            tassumption
          · tright
            texists j
            tsplit_ands
            · tprove_pure
              omega
            · tassumption
        tapply Lentil.leads_to_conseq hCov hRhs hAll
    thave hColl : ⌜ collecting ⌝ ↝ ⌜ ¬ dirPending ⌝ by
      thave hc : ⌜ collecting ⌝ ⇒ ∃ k : Nat, ⌜ collecting ∧ (∀ q, dirInvSet q → (readFrom th).nodeIdx q < ((k : Int) : Int)) ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        refine ⟨th.numNodes.toNat, ?_⟩
        grind
      tapply leads_to_exists_elim _ _ _ ⟨hLat, hc⟩
    thave hAll : (⌜ collecting ⌝ ∨ ⌜ dirPending ∧ fwdCmd ≠ UNI_None ⌝ ∨ ⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝) ↝ ⌜ ¬ dirPending ⌝ by
      trewrite [← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
      · tassumption
      · tassumption
      · tassumption
    thave hCover : ⌜ dirPending ⌝ ⇒ (⌜ collecting ⌝ ∨ ⌜ dirPending ∧ fwdCmd ≠ UNI_None ⌝ ∨ ⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝) by
      tclear * - h_InvPending_iff
      tmonotone
      unveil_temporal
      grind
    thave hId : ⌜ ¬ dirPending ⌝ ⇒ ⌜ ¬ dirPending ⌝ by
      tclear * -
      tmonotone
      tintro h
      tassumption
    tapply Lentil.leads_to_conseq hCover hId hAll

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [UniProgress]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [InvProcUni_none, InvProcUni_getX, InvProcUni_procDef, InvProcUni_procSelf, InvDir_dirtyRemote, InvDir_head_notHome, TypeOK_uniCmd]
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩ n
    tobtain ⟨hU, -, hRp⟩ := hFairN n
    thave h1 : ⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_getX
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave h2 : ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ↝ ⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_procDef h_InvProcUni_procSelf
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        have := Classical.em (s.cacheState (s.uniProc n) = CACHE_E)
        grind
    thave h3 : ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ↝ (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝) by
      tclear * - hNext hU h_InvProcUni_none h_InvProcUni_procDef h_InvProcUni_procSelf h_InvDir_dirtyRemote h_InvDir_head_notHome
      trevert hNext hU
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        have hnh : ¬ n = s.Home := by grind
        by_cases hp : s.dirPending = true
        · grind
        by_cases hd : s.dirDirty = true
        swap
        · grind
        by_cases hl : s.dirLocal = true
        · by_cases he : s.cacheState s.Home = CACHE_E
          · grind
          · grind
        · by_cases hh : s.dirHeadPtrDef = true ∧ s.dirHeadPtr = n
          · grind
          · grind
    thave h4 : ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ by
      tclear * - hNext hRp h_InvProcUni_none
      trevert hNext hRp
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave h2' : ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h2 h1
    thave h12 : (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝) ↝ ⌜ uniCmd n = UNI_None ⌝ by
      trewrite [← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
    thave h3' : ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h3 h12
    thave h4' : ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝ by
      tapply Lentil.leads_to_trans h4 h3'
    thave hAll : (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ∨ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ∨ ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝) ↝ ⌜ uniCmd n = UNI_None ⌝ by
      trewrite [← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs, ← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
      · tassumption
      · tassumption
    thave hCover : ⌜ uniCmd n ≠ UNI_None ⌝ ⇒ (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ∨ ⌜ (uniCmd n = UNI_GetX ∧ uniProcDef n ∧ uniProc n = Home) ∨ (uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_None) ⌝ ∨ ⌜ uniCmd n = UNI_Get ∧ uniProcDef n ∧ uniProc n = Home ∧ rpMsgCmd n = RP_Replace ⌝) by
      tclear * - h_TypeOK_uniCmd
      tmonotone
      unveil_temporal
      have := uniCmdU_EnumClass.complete (s.uniCmd n)
      have := rpCmdT_EnumClass.complete (s.rpMsgCmd n)
      grind
    thave hId : ⌜ uniCmd n = UNI_None ⌝ ⇒ ⌜ uniCmd n = UNI_None ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq hCover hId hAll

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [InvProgress]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [InvInvMsg, InvPending_iff, InvHome_inv]
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩ n
    tobtain ⟨-, hI, -⟩ := hFairN n
    thave hB : ⌜ invMsgCmd n = INV_InvAck ⌝ ↝ ⌜ invMsgCmd n = INV_None ⌝ by
      tclear * - hNext hI h_InvInvMsg h_InvPending_iff h_InvHome_inv
      trevert hNext hI
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave hA : ⌜ invMsgCmd n = INV_Inv ⌝ ↝ ⌜ invMsgCmd n = INV_InvAck ⌝ by
      tclear * - hNext hI h_InvInvMsg h_InvPending_iff h_InvHome_inv
      trevert hNext hI
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · tmonotone
        unveil_temporal
        casesm* _ ∨ _
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
      · tmonotone
        unveil_temporal
        all_goals grind
    thave hA' : ⌜ invMsgCmd n = INV_Inv ⌝ ↝ ⌜ invMsgCmd n = INV_None ⌝ by
      tapply Lentil.leads_to_trans hA hB
    thave hOr : (⌜ invMsgCmd n = INV_Inv ⌝ ∨ ⌜ invMsgCmd n = INV_InvAck ⌝) ↝ ⌜ invMsgCmd n = INV_None ⌝ by
      trewrite [← Lentil.leads_to_or_lhs]
      tsplit_ands
      · tassumption
      · tassumption
    thave hCover : ⌜ invMsgCmd n ≠ INV_None ⌝ ⇒ (⌜ invMsgCmd n = INV_Inv ⌝ ∨ ⌜ invMsgCmd n = INV_InvAck ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      have := invCmdT_EnumClass.complete (s.invMsgCmd n)
      grind
    thave hId : ⌜ invMsgCmd n = INV_None ⌝ ⇒ ⌜ invMsgCmd n = INV_None ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq hCover hId hOr

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [RpProgress]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩ n
    tobtain ⟨-, -, hRp⟩ := hFairN n
    tclear * - hNext hRp
    trevert hNext hRp
    trewrite [← Lentil.and_imp]
    tapply Lentil.wf1_original
    tsplit_ands
    · tmonotone
      unveil_temporal
      casesm* _ ∨ _
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [WbProgress]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩
    tclear * - hNext hWb
    trevert hNext hWb
    trewrite [← Lentil.and_imp]
    tapply Lentil.wf1_original
    tsplit_ands
    · tmonotone
      unveil_temporal
      casesm* _ ∨ _
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [ShWbProgress]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩
    tclear * - hNext hShWb
    trevert hNext hShWb
    trewrite [← Lentil.and_imp]
    tapply Lentil.wf1_original
    tsplit_ands
    · tmonotone
      unveil_temporal
      casesm* _ ∨ _
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
    · tmonotone
      unveil_temporal
      have := shwbCmdT_EnumClass.complete s.shwbCmd
      grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NakcProgress]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    trintro ⟨hFairN, hNakc, hWb, hShWb⟩
    tclear * - hNext hNakc
    trevert hNext hNakc
    trewrite [← Lentil.and_imp]
    tapply Lentil.wf1_original
    tsplit_ands
    · tmonotone
      unveil_temporal
      casesm* _ ∨ _
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind

end FlashProtocol
