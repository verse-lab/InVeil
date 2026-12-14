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

-- The model's safety properties, each derived in one state from the given clauses above.
derive [TypeOK] from [TypeOK_memData, TypeOK_currData, TypeOK_prevData, TypeOK_cacheData, TypeOK_uniData, TypeOK_wbData, TypeOK_shwbData, TypeOK_shrSet, TypeOK_invSet, TypeOK_uniCmd, TypeOK_fwdCmd]

derive [CacheDataProp] from [InvData_E, InvData_S_coll, InvData_S_noColl]

derive [MemDataProp] from [InvData_mem]

derive [Lemma_1] from [InvExcl_E_dirty, InvExcl_E_wb, InvExcl_E_shwb, InvExcl_E_excl, InvExcl_E_homePut, InvExcl_E_putX]

derive [Lemma_2] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_3] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_4] from [InvInvMsg, InvPending_iff, InvPending_coll_nakc, InvPending_coll_shwb, InvColl_fwdHomeDef, InvColl_fwdHome, InvColl_putXHomeDef, InvColl_putXHome, InvColl_putXSrcDef, InvColl_putXSrc]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module LiveWb
section
veil_temporal_lemma wbStage :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ NI_Wb) |-tl- (⌜ wbCmd = WB_Wb ⌝ ↝ ⌜ wbCmd = WB_None ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, nextSimp, substateSimp]
    exact ⟨_, hk, rfl⟩
end

-- lemma module LiveSimple
section
veil_temporal_lemma nakcStage :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ NI_Nak_Clear) |-tl- (⌜ nakcCmd = NAKC_Nakc ⌝ ↝ ⌜ nakcCmd = NAKC_None ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, nextSimp, substateSimp]
    have h := hk
    first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩)

veil_temporal_lemma rpStage (n : node) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ NI_Replace n) |-tl- (⌜ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ rpMsgCmd n = RP_None ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, nextSimp, substateSimp]
    have h := hk
    first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩)

veil_temporal_lemma shwbStage :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) |-tl- (⌜ shwbCmd ≠ SHWB_None ⌝ ↝ ⌜ shwbCmd = SHWB_None ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred, action_of_pred_simp] at step
    rcases step with step | step
    all_goals simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    simp only [Lentil.enabled, nextSimp, substateSimp]
    rcases shwbCmdT_EnumClass.complete ((χ_rep State.Label.shwbCmd).get (getFrom (e (i + k))).shwbCmd) with h | h | h
    all_goals first
      | exact absurd h hk
      | (left; first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩))
      | (right; first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩))
end

-- lemma module LiveUni1
section
veil_temporal_lemma uniS1 (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) |-tl- (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    rcases hk with h | h | h
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.tl_and, Lentil.action_pred, Lentil.state_pred] at step
    all_goals rcases step with step | step | step | step | step | step | step | step | step | ⟨hH, step | step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    by_cases hH : n = (χ_rep State.Label.Home).get (getFrom (e (i + k))).Home
    · rcases hk with h | h | h
      · refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_; refine ⟨hH, Or.inl ?_⟩
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_; refine ⟨hH, Or.inr ?_⟩
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
    · rcases hk with h | h | h
      · refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma uniS2 (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) |-tl- (⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝ ↝ ⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    obtain ⟨hc, hl⟩ := hk
    rcases hc with h | h
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.tl_and, Lentil.action_pred, Lentil.state_pred] at step
    all_goals rcases step with step | step | step | step | step | step | step | step | step | ⟨hH, step | step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    obtain ⟨hc, hl⟩ := hk
    have hpd := b7 n hc
    have hps := b8 n hc
    by_cases hE : (χ_rep State.Label.cacheState).get (getFrom (e (i + k))).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n) = CACHE_E
    · rcases hc with h | h
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled]
        rw [exists_comm]
        refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
        simp only [nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_
        simp only [Lentil.enabled]
        rw [exists_comm]
        refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
        simp only [nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
    · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
      simp only [Lentil.enabled]
      rw [exists_comm]
      refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
      simp only [nextSimp, substateSimp]
      (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
end

-- lemma module LiveUni2
section
veil_temporal_lemma uniS3 (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) |-tl- (⌜ n ≠ Home ∧ uniProcDef n ∧ uniProc n = Home ∧ (uniCmd n = UNI_GetX ∨ (uniCmd n = UNI_Get ∧ rpMsgCmd n ≠ RP_Replace)) ⌝ ↝ (⌜ uniCmd n = UNI_Nak ∨ uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX ⌝ ∨ ⌜ (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) ∧ ¬ (uniProcDef n ∧ uniProc n = Home) ⌝)) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b11 b12
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    obtain ⟨hn, hpd, hpr, hc⟩ := hk
    rcases hc with h | ⟨h, hrp⟩
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.tl_and, Lentil.action_pred, Lentil.state_pred] at step
    all_goals rcases step with step | step | step | step | step | step | step | step | step | ⟨hH, step | step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    obtain ⟨hn, hpd, hpr, hc⟩ := hk
    by_cases hdp : (χ_rep State.Label.dirPending).get (getFrom (e (i + k))).dirPending = true
    · rcases hc with hc | ⟨hc, hrp⟩
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled, nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
    · by_cases hdd : (χ_rep State.Label.dirDirty).get (getFrom (e (i + k))).dirDirty = true
      · by_cases hdl : (χ_rep State.Label.dirLocal).get (getFrom (e (i + k))).dirLocal = true
        · by_cases hce : (χ_rep State.Label.cacheState).get (getFrom (e (i + k))).cacheState ((χ_rep State.Label.Home).get (getFrom (e (i + k))).Home) = CACHE_E
          · rcases hc with hc | ⟨hc, hrp⟩
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
          · rcases hc with hc | ⟨hc, hrp⟩
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
            · refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
        · by_cases hhp : (χ_rep State.Label.dirHeadPtrDef).get (getFrom (e (i + k))).dirHeadPtrDef = true ∧ (χ_rep State.Label.dirHeadPtr).get (getFrom (e (i + k))).dirHeadPtr = n
          · rcases hc with hc | ⟨hc, hrp⟩
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
            · refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
          · rcases hc with hc | ⟨hc, hrp⟩
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
            · refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
              simp only [Lentil.enabled, nextSimp, substateSimp]
              (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · rcases hc with hc | ⟨hc, hrp⟩
        · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
          simp only [Lentil.enabled, nextSimp, substateSimp]
          (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
        · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
          simp only [Lentil.enabled, nextSimp, substateSimp]
          (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma uniS4 (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ NI_Replace n) |-tl- (⌜ n ≠ Home ∧ uniProcDef n ∧ uniProc n = Home ∧ uniCmd n = UNI_Get ∧ rpMsgCmd n = RP_Replace ⌝ ↝ ⌜ n ≠ Home ∧ uniProcDef n ∧ uniProc n = Home ∧ (uniCmd n = UNI_GetX ∨ (uniCmd n = UNI_Get ∧ rpMsgCmd n ≠ RP_Replace)) ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, nextSimp, substateSimp]
    (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
end

-- lemma module LiveUniC
section
veil_temporal_lemma uniProgress (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·) ∧ 𝒲ℱ NI_Replace n) |-tl- (⌜ uniCmd n ≠ UNI_None ⌝ ↝ ⌜ uniCmd n = UNI_None ⌝) := by
  intro e i ⟨hNext, hI, hW, hR⟩
  have h1 := uniS1 th n e i ⟨hNext, hI, hW⟩
  have h2 := Lentil.leads_to_trans e i (uniS2 th n e i ⟨hNext, hI, hW⟩) h1
  have h12 := Lentil.leads_to_or_lhs' e i h1 h2
  have h3 := Lentil.leads_to_trans e i (uniS3 th n e i ⟨hNext, hI, hW⟩) h12
  have h4 := Lentil.leads_to_trans e i (uniS4 th n e i ⟨hNext, hI, hR⟩) h3
  have hall := Lentil.leads_to_or_lhs' e i h12 (Lentil.leads_to_or_lhs' e i h3 h4)
  refine Lentil.leads_to_conseq_lhs e i ?_ hall
  intro k hk
  have hIk := hI k
  simp only [Lentil.state_pred, Lentil.tl_or] at hk hIk ⊢
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
  clear hNext hI hW hR h1 h2 h12 h3 h4 hall
  have hc := uniCmdU_EnumClass.complete ((χ_rep State.Label.uniCmd).get (getFrom (e (i + k))).uniCmd n)
  have hr := rpCmdT_EnumClass.complete ((χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + k))).rpMsgCmd n)
  grind
end

-- lemma module LiveRank
section
noncomputable def rankSum {α : Type} (idx : α → Int) (N : Int) (w : α → Nat) : Nat :=
  ((List.range N.toNat).map (fun (k : Nat) =>
    @dite Nat (∃ x, idx x = (k : Int)) (Classical.propDecidable _)
      (fun h => w (Classical.choose h)) (fun _ => 0))).sum

noncomputable def invRank {α β : Type} [DecidableEq β] (idx : α → Int) (N : Int) (cInv cAck : β)
    (f : α → β) : Nat :=
  rankSum idx N (fun y => if f y = cInv then 2 else if f y = cAck then 1 else 0)

theorem rank_list_sum_le {l : List Nat} {f g : Nat → Nat} (hle : ∀ k ∈ l, f k ≤ g k) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a (List.mem_cons_self ..)
    have h2 := ih (fun k hk => hle k (List.mem_cons_of_mem _ hk))
    omega

theorem rank_list_sum_lt {l : List Nat} {f g : Nat → Nat} (hle : ∀ k ∈ l, f k ≤ g k)
    (hlt : ∃ k ∈ l, f k < g k) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => obtain ⟨k, hk, _⟩ := hlt; simp at hk
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a (List.mem_cons_self ..)
    have hle' : ∀ k ∈ l, f k ≤ g k := fun k hk => hle k (List.mem_cons_of_mem _ hk)
    obtain ⟨k, hk, hfk⟩ := hlt
    rcases List.mem_cons.mp hk with rfl | hk'
    · have h2 := rank_list_sum_le hle'
      omega
    · have h2 := ih hle' ⟨k, hk', hfk⟩
      omega

theorem rankSum_lt {α : Type} (idx : α → Int) (N : Int) (w w' : α → Nat)
    (hinj : ∀ a b, idx a = idx b → a = b) (hr : ∀ a, 0 ≤ idx a ∧ idx a < N)
    (hle : ∀ a, w' a ≤ w a) (m : α) (hm : w' m < w m) :
    rankSum idx N w' < rankSum idx N w := by
  unfold rankSum
  apply rank_list_sum_lt
  · intro k _
    by_cases h : ∃ x, idx x = (k : Int)
    · rw [dif_pos h, dif_pos h]; exact hle _
    · rw [dif_neg h, dif_neg h]
  · have hm0 := hr m
    refine ⟨(idx m).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · have h : ∃ x, idx x = (((idx m).toNat : Nat) : Int) := ⟨m, by omega⟩
      rw [dif_pos h, dif_pos h]
      have hc : Classical.choose h = m := hinj _ _ (by have := Classical.choose_spec h; omega)
      rw [hc]; exact hm

theorem invRank_step {α β : Type} [DecidableEq β] (idx : α → Int) (N : Int)
    (hinj : ∀ a b, idx a = idx b → a = b) (hr : ∀ a, 0 ≤ idx a ∧ idx a < N)
    (cInv cAck cNone : β) (hIA : cInv ≠ cAck) (hIN : cInv ≠ cNone) (hAN : cAck ≠ cNone)
    (f f' : α → β) (x : α) (hfr : ∀ y, y ≠ x → f' y = f y)
    (hx : (f x = cInv ∧ f' x = cAck) ∨ (f x = cAck ∧ f' x = cNone)) :
    invRank idx N cInv cAck f' < invRank idx N cInv cAck f := by
  unfold invRank
  apply rankSum_lt idx N _ _ hinj hr _ x
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [hIA.symm]
    · rw [h1, h2]; simp [hIA.symm, hIN.symm, hAN.symm]
  · intro y
    by_cases hy : y = x
    · subst hy
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [hIA.symm]
      · rw [h1, h2]; simp [hIA.symm, hIN.symm, hAN.symm]
    · rw [hfr y hy]
end

-- lemma module LiveInv
section
veil_temporal_lemma invAckStage (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Inv n ∨ NI_InvAck n)) |-tl- (⌜ invMsgCmd n = INV_InvAck ⌝ ↝ ⌜ invMsgCmd n = INV_None ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.action_pred] at step
    all_goals rcases step with step | step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    refine Or.inr ?_
    simp only [Lentil.enabled, nextSimp, substateSimp]
    (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma invInvStage (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Inv n ∨ NI_InvAck n)) |-tl- (⌜ invMsgCmd n = INV_Inv ⌝ ↝ ⌜ invMsgCmd n = INV_InvAck ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.action_pred] at step
    all_goals rcases step with step | step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    refine Or.inl ?_
    simp only [Lentil.enabled, nextSimp, substateSimp]
    (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma invProgress (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Inv n ∨ NI_InvAck n)) |-tl- (⌜ invMsgCmd n ≠ INV_None ⌝ ↝ ⌜ invMsgCmd n = INV_None ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  have hA := invAckStage th n e i ⟨hNext, hI, hW⟩
  have hI2 := Lentil.leads_to_trans e i (invInvStage th n e i ⟨hNext, hI, hW⟩) hA
  have hall := Lentil.leads_to_or_lhs' e i hI2 hA
  refine Lentil.leads_to_conseq_lhs e i ?_ hall
  intro k hk
  simp only [Lentil.state_pred, Lentil.tl_or] at hk ⊢
  clear hNext hI hW hA hI2 hall
  have hc := invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + k))).invMsgCmd n)
  grind
end

-- lemma module LiveDir1
section
veil_temporal_lemma nakcDir :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ NI_Nak_Clear) |-tl- (⌜ nakcCmd = NAKC_Nakc ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, nextSimp, substateSimp]
    (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma shwbDir :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) |-tl- (⌜ shwbCmd ≠ SHWB_None ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i ⟨hNext, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.later, Lentil.state_pred]
    simp only [Lentil.action_pred, action_of_pred_simp] at step
    rcases step with step | step
    all_goals simp only [Lentil.action_pred] at step
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    simp only [Lentil.state_pred] at hk
    clear hNext hW
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    simp only [Lentil.enabled, nextSimp, substateSimp]
    rcases shwbCmdT_EnumClass.complete ((χ_rep State.Label.shwbCmd).get (getFrom (e (i + k))).shwbCmd) with h | h | h
    all_goals first
      | exact absurd h hk
      | (left; first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩))
      | (right; first | exact ⟨_, h, rfl⟩ | (split_ifs <;> exact ⟨_, h, rfl⟩))

veil_temporal_lemma homeDir (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) |-tl- (⌜ n = Home ∧ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX) ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.later, Lentil.state_pred]
    obtain ⟨hn, hc⟩ := hk
    rcases hc with h | h
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.tl_and, Lentil.action_pred, Lentil.state_pred] at step
    all_goals rcases step with step | step | step | step | step | step | step | step | step | ⟨hH, step | step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    obtain ⟨hn, hc⟩ := hk
    refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
    rcases hc with h | h
    · refine ⟨hn, Or.inl ?_⟩
      simp only [Lentil.enabled, nextSimp, substateSimp]; (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
    · refine ⟨hn, Or.inr ?_⟩
      simp only [Lentil.enabled, nextSimp, substateSimp]; (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma homeDirAll :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ (∀ n, 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·))) |-tl- (⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i ⟨hNext, hI, hW⟩
  have hn := fun n => homeDir th n e i ⟨hNext, hI, hW n⟩
  refine Lentil.leads_to_conseq_lhs e i ?_ (Lentil.leads_to_exists_lhs' e i hn)
  intro k hk
  simp only [Lentil.state_pred, Lentil.tl_exists] at hk ⊢
  exact ⟨_, rfl, hk⟩

veil_temporal_lemma fwdDir (n : node) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) |-tl- (⌜ fwdCmd ≠ UNI_None ∧ pendReqSrc = n ⌝ ↝ (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝)) := by
  intro e i ⟨hNext, hI, hW⟩
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b12
    simp only [Lentil.later, Lentil.tl_or, Lentil.state_pred]
    obtain ⟨hf, hs⟩ := hk
    have hb := b11 hf
    rw [hs] at hb
    clear b11
    obtain ⟨hc, hl⟩ := hb
    rcases hc with h | h
    all_goals simp only [action_of_pred_simp] at step
    all_goals simp only [Lentil.tl_or, Lentil.tl_and, Lentil.action_pred, Lentil.state_pred] at step
    all_goals rcases step with step | step | step | step | step | step | step | step | step | ⟨hH, step | step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩ | ⟨dst, step⟩
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b2 b3 b4 b5 b6 b9 b10 b12
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    obtain ⟨hf, hs⟩ := hk
    have hb := b11 hf
    rw [hs] at hb
    obtain ⟨hc, hl⟩ := hb
    have hpd := b7 n hc
    have hps := b8 n hc
    clear b7 b8 b11
    by_cases hE : (χ_rep State.Label.cacheState).get (getFrom (e (i + k))).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n) = CACHE_E
    · rcases hc with h | h
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
        simp only [Lentil.enabled]
        rw [exists_comm]
        refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
        simp only [nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
      · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_
        simp only [Lentil.enabled]
        rw [exists_comm]
        refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
        simp only [nextSimp, substateSimp]
        (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)
    · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inl ?_
      simp only [Lentil.enabled]
      rw [exists_comm]
      refine ⟨(χ_rep State.Label.uniProc).get (getFrom (e (i + k))).uniProc n, ?_⟩
      simp only [nextSimp, substateSimp]
      (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind)

veil_temporal_lemma fwdDirAll :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ (∀ n, 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·))) |-tl- (⌜ fwdCmd ≠ UNI_None ⌝ ↝ (⌜ nakcCmd = NAKC_Nakc ⌝ ∨ ⌜ shwbCmd ≠ SHWB_None ⌝ ∨ ⌜ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX ⌝)) := by
  intro e i ⟨hNext, hI, hW⟩
  have hn := fun n => fwdDir th n e i ⟨hNext, hI, hW n⟩
  refine Lentil.leads_to_conseq_lhs e i ?_ (Lentil.leads_to_exists_lhs' e i hn)
  intro k hk
  simp only [Lentil.state_pred, Lentil.tl_exists] at hk ⊢
  exact ⟨_, hk, rfl⟩
end

-- lemma module LiveColl
section
veil_temporal_lemma collStageQ (q : node) (r : Nat) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ ⌞ (∀ a, 0 ≤ nodeIdx a ∧ nodeIdx a < numNodes) ∧ (∀ a b, nodeIdx a = nodeIdx b → a = b) ⌟ ∧ 𝒲ℱ (NI_Inv q ∨ NI_InvAck q)) |-tl-
    (⌜ collecting ∧ invRank nodeIdx numNodes INV_Inv INV_InvAck invMsgCmd = r ∧ invMsgCmd q ≠ INV_None ⌝ ↝ (⌜ ¬ dirPending ⌝ ∨ ∃ d, ⌞ d < r ⌟ ∧ ⌜ collecting ∧ invRank nodeIdx numNodes INV_Inv INV_InvAck invMsgCmd = d ⌝)) := by
  intro e i ⟨hNext, hI, hFin, hW⟩
  simp only [Lentil.pure_pred, Lentil.state_pred] at hFin
  obtain ⟨hrange, hinj⟩ := hFin
  refine Lentil.wf1_original' _ _ e i ?_ hNext hW
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨hk, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.tl_exists, Lentil.tl_and, Lentil.pure_pred, Lentil.state_pred]
    obtain ⟨hcoll, hrank, hq⟩ := hk
    simp only [Lentil.action_pred, NextStep, NextTr] at step
    obtain ⟨label, step⟩ := step
    cases label
    case NI_Inv x =>
      all_goals simp only [nextSimp, substateSimp] at step
      all_goals generalize e (i + k + 1) = s' at step ⊢
      all_goals (try split_ifs at step)
      all_goals (repeat (obtain ⟨hg, step⟩ := step))
      all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
      all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
      all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
      all_goals (refine Or.inr (Or.inr ⟨_, ?_, ?_, rfl⟩); (rw [← hrank]; exact invRank_step _ _ hinj hrange _ _ invCmdT_EnumClass.INV_None (by grind) (by grind) (by grind) _ _ x (fun y hy => by grind) (by grind)); grind)
    case NI_InvAck x =>
      all_goals simp only [nextSimp, substateSimp] at step
      all_goals generalize e (i + k + 1) = s' at step ⊢
      all_goals (try split_ifs at step)
      all_goals (repeat (obtain ⟨hg, step⟩ := step))
      all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
      all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
      all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
      all_goals first | (refine Or.inr (Or.inl ?_); grind) | (refine Or.inr (Or.inr ⟨_, ?_, ?_, rfl⟩); (rw [← hrank]; exact invRank_step _ _ hinj hrange _ _ invCmdT_EnumClass.INV_None (by grind) (by grind) (by grind) _ _ x (fun y hy => by grind) (by grind)); grind)
    all_goals simp only [nextSimp, substateSimp] at step
    all_goals generalize e (i + k + 1) = s' at step ⊢
    all_goals (try split_ifs at step)
    all_goals (repeat (obtain ⟨hg, step⟩ := step))
    all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
    all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
    all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
    all_goals grind
  · rintro k ⟨hk, -, step⟩
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    simp only [Lentil.later, Lentil.tl_or, Lentil.tl_exists, Lentil.tl_and, Lentil.pure_pred, Lentil.state_pred]
    obtain ⟨hcoll, hrank, hq⟩ := hk
    simp only [action_of_pred_simp] at step
    simp only [Lentil.tl_or, Lentil.action_pred] at step
    rcases step with step | step
    · all_goals simp only [nextSimp, substateSimp] at step
      all_goals generalize e (i + k + 1) = s' at step ⊢
      all_goals (try split_ifs at step)
      all_goals (repeat (obtain ⟨hg, step⟩ := step))
      all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
      all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
      all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
      all_goals (refine Or.inr ⟨_, ?_, ?_, rfl⟩; (rw [← hrank]; exact invRank_step _ _ hinj hrange _ _ invCmdT_EnumClass.INV_None (by grind) (by grind) (by grind) _ _ q (fun y hy => by grind) (by grind)); grind)
    · all_goals simp only [nextSimp, substateSimp] at step
      all_goals generalize e (i + k + 1) = s' at step ⊢
      all_goals (try split_ifs at step)
      all_goals (repeat (obtain ⟨hg, step⟩ := step))
      all_goals simp -failIfUnchanged only [IsSubStateOf.getFrom_setIn_idempotent]
      all_goals (open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.Home).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.procCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMarked).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheState).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.cacheData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirPending).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirLocal).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirDirty).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtr).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirHeadPtrDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrVld).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirShrSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSet).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.dirInvSetUndef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.memData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.uniData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.invMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.rpMsgCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.wbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbProcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.shwbData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.nakcCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.currData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.prevData).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqSrcDef).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.pendReqCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.collecting).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdCmd).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.fwdSrcDef).get_setSingle (by infer_instance_for_iterated_prod)] at ⊢)
      all_goals (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain] at ⊢)
      all_goals first | (refine Or.inl ?_; grind) | (refine Or.inr ⟨_, ?_, ?_, rfl⟩; (rw [← hrank]; exact invRank_step _ _ hinj hrange _ _ invCmdT_EnumClass.INV_None (by grind) (by grind) (by grind) _ _ q (fun y hy => by grind) (by grind)); grind)
  · intro k hk
    have hIk := hI k
    simp only [Lentil.state_pred] at hk hIk
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
    clear hNext hI hW
    clear b1 b5 b6 b7 b8 b9 b10 b11 b12
    obtain ⟨hcoll, hrank, hq⟩ := hk
    simp only [Lentil.tl_enabled, Lentil.state_pred, action_of_pred_simp]
    rcases invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + k))).invMsgCmd q) with h | h | h
    all_goals first
      | exact absurd h hq
      | (refine Or.inl ?_; simp only [Lentil.enabled, nextSimp, substateSimp]; (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind))
      | (refine Or.inr ?_; simp only [Lentil.enabled, nextSimp, substateSimp]; (try split_ifs) <;> (simp only [exists_and_left, exists_eq', and_true] <;> grind))

veil_temporal_lemma collStage (r : Nat) :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ ⌞ (∀ a, 0 ≤ nodeIdx a ∧ nodeIdx a < numNodes) ∧ (∀ a b, nodeIdx a = nodeIdx b → a = b) ⌟ ∧ (∀ q, 𝒲ℱ (NI_Inv q ∨ NI_InvAck q))) |-tl-
    (⌜ collecting ∧ invRank nodeIdx numNodes INV_Inv INV_InvAck invMsgCmd = r ⌝ ↝ (⌜ ¬ dirPending ⌝ ∨ ∃ d, ⌞ d < r ⌟ ∧ ⌜ collecting ∧ invRank nodeIdx numNodes INV_Inv INV_InvAck invMsgCmd = d ⌝)) := by
  intro e i ⟨hNext, hI, hFin, hF⟩
  have hq := fun q => collStageQ th q r e i ⟨hNext, hI, hFin, hF q⟩
  refine Lentil.leads_to_conseq_lhs e i ?_ (Lentil.leads_to_exists_lhs' e i hq)
  intro k hk
  have hIk := hI k
  simp only [Lentil.state_pred, Lentil.tl_exists] at hk hIk ⊢
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
  obtain ⟨hcoll, hrank⟩ := hk
  obtain ⟨q, hq'⟩ := b12 hcoll
  exact ⟨q, hcoll, hrank, (b3 q).mpr ⟨hcoll, hq'⟩⟩

veil_temporal_lemma collProgress :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ ⌞ (∀ a, 0 ≤ nodeIdx a ∧ nodeIdx a < numNodes) ∧ (∀ a b, nodeIdx a = nodeIdx b → a = b) ⌟ ∧ (∀ q, 𝒲ℱ (NI_Inv q ∨ NI_InvAck q))) |-tl- (⌜ collecting ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i h
  have hS := fun r => collStage th r e i h
  have hLat := Lentil.leads_to_lattice (show WellFounded (fun a b : Nat => a < b) from Nat.lt_wfRel.wf) _ _ e i hS
  refine Lentil.leads_to_conseq_lhs e i ?_ (Lentil.leads_to_exists_lhs' e i hLat)
  intro k hk
  simp only [Lentil.state_pred, Lentil.tl_exists] at hk ⊢
  exact ⟨_, hk, rfl⟩
end

-- lemma module LiveDirC
section
veil_temporal_lemma dirProgress :
    (□ ⟨NextStep⟩ ∧ □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
      invMsgCmd Home = INV_None ∧
      (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
      (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
      (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
      (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
      (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
      (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
      (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
      (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
      (collecting → ∃ q, dirInvSet q) ⌝ ∧ ⌞ (∀ a, 0 ≤ nodeIdx a ∧ nodeIdx a < numNodes) ∧ (∀ a b, nodeIdx a = nodeIdx b → a = b) ⌟ ∧ (∀ n, 𝒲ℱ (NI_Nak n ∨ NI_Local_Get_Nak n ∨ NI_Local_Get_Get n ∨ NI_Local_Get_Put n ∨ NI_Local_GetX_Nak n ∨ NI_Local_GetX_GetX n ∨ NI_Local_GetX_PutX n ∨ NI_Remote_Put n ∨ NI_Remote_PutX n ∨ (⌜ n = Home ⌝ ∧ (NI_Local_Put ∨ NI_Local_PutXAcksDone)) ∨ NI_Remote_Nak n · ∨ NI_Remote_Get_Put n · ∨ NI_Remote_GetX_PutX n ·)) ∧ (∀ q, 𝒲ℱ (NI_Inv q ∨ NI_InvAck q)) ∧ 𝒲ℱ NI_Nak_Clear ∧ 𝒲ℱ (NI_FAck ∨ NI_ShWb)) |-tl- (⌜ dirPending ⌝ ↝ ⌜ ¬ dirPending ⌝) := by
  intro e i ⟨hNext, hI, hFin, hG, hIG, hNC, hFS⟩
  have h1 := nakcDir th e i ⟨hNext, hNC⟩
  have h2 := shwbDir th e i ⟨hNext, hFS⟩
  have h3 := homeDirAll th e i ⟨hNext, hI, hG⟩
  have h4 := fwdDirAll th e i ⟨hNext, hI, hG⟩
  have h5 := collProgress th e i ⟨hNext, hI, hFin, hIG⟩
  have hQ4 := Lentil.leads_to_or_lhs' e i h1 (Lentil.leads_to_or_lhs' e i h2 h3)
  have h4' := Lentil.leads_to_trans e i h4 hQ4
  have hall := Lentil.leads_to_or_lhs' e i h5 (Lentil.leads_to_or_lhs' e i h4' hQ4)
  refine Lentil.leads_to_conseq_lhs e i ?_ hall
  intro k hk
  have hIk := hI k
  simp only [Lentil.state_pred, Lentil.tl_or] at hk hIk ⊢
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hIk
  clear hNext hI hFin hG hIG hNC hFS h1 h2 h3 h4 h5 hQ4 h4' hall
  grind
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [ReqProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair n
    obtain ⟨hF1, -, -, -⟩ := hFair
    obtain ⟨hG, -, hR⟩ := hF1 n
    have hB : [tlfml| □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
        invMsgCmd Home = INV_None ∧
        (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
        (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
        (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
        (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
        (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
        (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
        (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
        (collecting → ∃ q, dirInvSet q) ⌝] e i := by
      intro k
      have hIall := hInv k
      simp only [Lentil.state_pred, Invariants] at hIall
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_TypeOK_uniCmd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvHome_inv, -, -, -, -, c_InvDir_head_notHome, -, -, -, c_InvDir_dirtyRemote, -, -, -, -, -, -, c_InvProcUni_none, -, c_InvProcUni_getX, -, -, c_InvProcUni_procDef, c_InvProcUni_procSelf, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvFwdCmd_src_fwd, c_InvPending_iff, -, -, -, -, -, -, -, -, -, -, c_InvColl_invSet, -, -, -, -, -, -, c_InvInvMsg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hIall
      simp only [invSimp] at c_TypeOK_uniCmd c_InvHome_inv c_InvInvMsg c_InvPending_iff c_InvProcUni_none c_InvProcUni_getX c_InvProcUni_procDef c_InvProcUni_procSelf c_InvDir_dirtyRemote c_InvDir_head_notHome c_InvFwdCmd_src_fwd c_InvColl_invSet
      simp only [Lentil.state_pred]
      first | exact ⟨c_TypeOK_uniCmd, c_InvHome_inv, c_InvInvMsg, c_InvPending_iff, c_InvProcUni_none, c_InvProcUni_getX, c_InvProcUni_procDef, c_InvProcUni_procSelf, c_InvDir_dirtyRemote, c_InvDir_head_notHome, c_InvFwdCmd_src_fwd, c_InvColl_invSet⟩ | grind
    have hU := uniProgress th n e i ⟨hNext, hB, hG, hR⟩
    refine Lentil.leads_to_conseq e i ?_ ?_ hU
    · intro k hk
      have hBk := hB k
      simp only [Lentil.state_pred] at hk hBk ⊢
      grind
    · intro k hk
      have hBk := hB k
      simp only [Lentil.state_pred] at hk hBk ⊢
      grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [DirProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    obtain ⟨hF1, hNC, -, hFS⟩ := hFair
    have hB : [tlfml| □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
        invMsgCmd Home = INV_None ∧
        (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
        (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
        (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
        (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
        (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
        (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
        (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
        (collecting → ∃ q, dirInvSet q) ⌝] e i := by
      intro k
      have hIall := hInv k
      simp only [Lentil.state_pred, Invariants] at hIall
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_TypeOK_uniCmd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvHome_inv, -, -, -, -, c_InvDir_head_notHome, -, -, -, c_InvDir_dirtyRemote, -, -, -, -, -, -, c_InvProcUni_none, -, c_InvProcUni_getX, -, -, c_InvProcUni_procDef, c_InvProcUni_procSelf, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvFwdCmd_src_fwd, c_InvPending_iff, -, -, -, -, -, -, -, -, -, -, c_InvColl_invSet, -, -, -, -, -, -, c_InvInvMsg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hIall
      simp only [invSimp] at c_TypeOK_uniCmd c_InvHome_inv c_InvInvMsg c_InvPending_iff c_InvProcUni_none c_InvProcUni_getX c_InvProcUni_procDef c_InvProcUni_procSelf c_InvDir_dirtyRemote c_InvDir_head_notHome c_InvFwdCmd_src_fwd c_InvColl_invSet
      simp only [Lentil.state_pred]
      first | exact ⟨c_TypeOK_uniCmd, c_InvHome_inv, c_InvInvMsg, c_InvPending_iff, c_InvProcUni_none, c_InvProcUni_getX, c_InvProcUni_procDef, c_InvProcUni_procSelf, c_InvDir_dirtyRemote, c_InvDir_head_notHome, c_InvFwdCmd_src_fwd, c_InvColl_invSet⟩ | grind
    have hFin : [tlfml| ⌞ (∀ a, 0 ≤ nodeIdx a ∧ nodeIdx a < numNodes) ∧ (∀ a b, nodeIdx a = nodeIdx b → a = b) ⌟] e i := by
      have h := hass
      simp only [Assumptions, invSimp] at h
      simp only [Lentil.pure_pred, Lentil.state_pred]
      exact ⟨h.2.2.1, h.2.2.2⟩
    exact dirProgress th e i ⟨hNext, hB, hFin,
      fun n => by obtain ⟨h, -, -⟩ := hF1 n; exact h,
      fun q => by obtain ⟨-, h, -⟩ := hF1 q; exact h, hNC, hFS⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [UniProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair n
    obtain ⟨hF1, -, -, -⟩ := hFair
    obtain ⟨hG, -, hR⟩ := hF1 n
    have hB : [tlfml| □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
        invMsgCmd Home = INV_None ∧
        (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
        (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
        (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
        (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
        (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
        (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
        (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
        (collecting → ∃ q, dirInvSet q) ⌝] e i := by
      intro k
      have hIall := hInv k
      simp only [Lentil.state_pred, Invariants] at hIall
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_TypeOK_uniCmd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvHome_inv, -, -, -, -, c_InvDir_head_notHome, -, -, -, c_InvDir_dirtyRemote, -, -, -, -, -, -, c_InvProcUni_none, -, c_InvProcUni_getX, -, -, c_InvProcUni_procDef, c_InvProcUni_procSelf, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvFwdCmd_src_fwd, c_InvPending_iff, -, -, -, -, -, -, -, -, -, -, c_InvColl_invSet, -, -, -, -, -, -, c_InvInvMsg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hIall
      simp only [invSimp] at c_TypeOK_uniCmd c_InvHome_inv c_InvInvMsg c_InvPending_iff c_InvProcUni_none c_InvProcUni_getX c_InvProcUni_procDef c_InvProcUni_procSelf c_InvDir_dirtyRemote c_InvDir_head_notHome c_InvFwdCmd_src_fwd c_InvColl_invSet
      simp only [Lentil.state_pred]
      first | exact ⟨c_TypeOK_uniCmd, c_InvHome_inv, c_InvInvMsg, c_InvPending_iff, c_InvProcUni_none, c_InvProcUni_getX, c_InvProcUni_procDef, c_InvProcUni_procSelf, c_InvDir_dirtyRemote, c_InvDir_head_notHome, c_InvFwdCmd_src_fwd, c_InvColl_invSet⟩ | grind
    exact uniProgress th n e i ⟨hNext, hB, hG, hR⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [InvProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair n
    obtain ⟨hF1, -, -, -⟩ := hFair
    obtain ⟨-, hW, -⟩ := hF1 n
    have hB : [tlfml| □ ⌜ (∀ x, uniCmd x ≠ UNI_Undef) ∧
        invMsgCmd Home = INV_None ∧
        (∀ x, invMsgCmd x ≠ INV_None ↔ (collecting ∧ dirInvSet x)) ∧
        (dirPending ↔ (collecting ∨ fwdCmd ≠ UNI_None ∨ nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ (uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX))) ∧
        (∀ x, (procCmd x = NODE_None ↔ uniCmd x = UNI_None)) ∧
        (∀ x, (uniCmd x = UNI_GetX ∨ uniCmd x = UNI_PutX) → procCmd x = NODE_GetX) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → uniProcDef x) ∧
        (∀ x, (uniCmd x = UNI_Get ∨ uniCmd x = UNI_GetX) → ¬ (uniProcDef x ∧ uniProc x = x)) ∧
        (dirDirty ∧ ¬ dirLocal → dirHeadVld) ∧
        (dirHeadVld → ¬ (dirHeadPtrDef ∧ dirHeadPtr = Home)) ∧
        (fwdCmd ≠ UNI_None → ((uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ ¬ (uniProcDef pendReqSrc ∧ uniProc pendReqSrc = Home))) ∧
        (collecting → ∃ q, dirInvSet q) ⌝] e i := by
      intro k
      have hIall := hInv k
      simp only [Lentil.state_pred, Invariants] at hIall
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_TypeOK_uniCmd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvHome_inv, -, -, -, -, c_InvDir_head_notHome, -, -, -, c_InvDir_dirtyRemote, -, -, -, -, -, -, c_InvProcUni_none, -, c_InvProcUni_getX, -, -, c_InvProcUni_procDef, c_InvProcUni_procSelf, -, -, -, -, -, -, -, -, -, -, -, -, -, c_InvFwdCmd_src_fwd, c_InvPending_iff, -, -, -, -, -, -, -, -, -, -, c_InvColl_invSet, -, -, -, -, -, -, c_InvInvMsg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hIall
      simp only [invSimp] at c_TypeOK_uniCmd c_InvHome_inv c_InvInvMsg c_InvPending_iff c_InvProcUni_none c_InvProcUni_getX c_InvProcUni_procDef c_InvProcUni_procSelf c_InvDir_dirtyRemote c_InvDir_head_notHome c_InvFwdCmd_src_fwd c_InvColl_invSet
      simp only [Lentil.state_pred]
      first | exact ⟨c_TypeOK_uniCmd, c_InvHome_inv, c_InvInvMsg, c_InvPending_iff, c_InvProcUni_none, c_InvProcUni_getX, c_InvProcUni_procDef, c_InvProcUni_procSelf, c_InvDir_dirtyRemote, c_InvDir_head_notHome, c_InvFwdCmd_src_fwd, c_InvColl_invSet⟩ | grind
    exact invProgress th n e i ⟨hNext, hB, hW⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [RpProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair n
    obtain ⟨hF1, -, -, -⟩ := hFair
    obtain ⟨-, -, hW⟩ := hF1 n
    exact rpStage th n e i ⟨hNext, hW⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [WbProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    obtain ⟨-, -, hW, -⟩ := hFair
    exact wbStage th e i ⟨hNext, hW⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [ShWbProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    obtain ⟨-, -, -, hW⟩ := hFair
    exact shwbStage th e i ⟨hNext, hW⟩

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NakcProgress]
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    obtain ⟨-, hW, -, -⟩ := hFair
    exact nakcStage th e i ⟨hNext, hW⟩

end FlashProtocol
