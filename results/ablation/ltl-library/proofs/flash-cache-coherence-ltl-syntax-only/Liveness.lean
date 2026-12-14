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

-- lemma module FlashRank
section
theorem flash_rank_reaches_zero (r : Nat → Nat) (k : Nat)
    (hmono : ∀ t, k ≤ t → 0 < r t → r (t + 1) ≤ r t)
    (hprog : ∀ t, k ≤ t → 0 < r t → (∀ d, r (t + d) = r t) → False) :
    ∃ d, r (k + d) = 0 := by
  by_contra hne
  have hpos : ∀ t, k ≤ t → 0 < r t := by
    intro t ht
    have h0 : r t ≠ 0 := fun h0 => hne ⟨t - k, by rw [Nat.add_sub_cancel' ht]; exact h0⟩
    omega
  have hle : ∀ t, k ≤ t → ∀ d, r (t + d) ≤ r t := by
    intro t ht d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hmono (t + d) (by omega) (hpos _ (by omega))
      rw [← Nat.add_assoc]
      omega
  have key : ∀ v t, k ≤ t → r t = v → False := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro t ht hv
      by_cases hc : ∀ d, r (t + d) = r t
      · exact hprog t ht (hpos t ht) hc
      · simp only [not_forall] at hc
        obtain ⟨d, hd⟩ := hc
        have h2 := hle t ht d
        exact ih (r (t + d)) (by omega) (t + d) (by omega) rfl
  exact key (r k) k (Nat.le_refl k) rfl

theorem flash_eventually_const_or_drop (r : Nat → Nat) (t : Nat) (hc : ∀ d, r (t + d) = r t) (d : Nat) :
    r (t + d + 1) = r (t + d) := by
  have h1 := hc (d + 1)
  have h2 := hc d
  rw [← Nat.add_assoc] at h1
  omega
end

-- lemma module FlashFinite
section
theorem flash_finite_bound {α : Type} (idx : α → Int) (N : Int)
    (hrange : ∀ a, 0 ≤ idx a ∧ idx a < N) (hinj : ∀ a b, idx a = idx b → a = b)
    (f : α → Nat) : ∃ B, ∀ a, f a ≤ B := by
  classical
  have key : ∀ m : Nat, ∃ B, ∀ a, idx a < (m : Int) → f a ≤ B := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun a h => ?_⟩
      have := (hrange a).1
      omega
    | succ m ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hex : ∃ a0, idx a0 = (m : Int)
      · obtain ⟨a0, ha0⟩ := hex
        refine ⟨max B (f a0), fun a ha => ?_⟩
        by_cases hlt : idx a < (m : Int)
        · exact Nat.le_trans (hB a hlt) (Nat.le_max_left _ _)
        · have h1 : idx a = idx a0 := by omega
          have h2 : a = a0 := hinj a a0 h1
          subst h2
          exact Nat.le_max_right _ _
      · refine ⟨B, fun a ha => ?_⟩
        by_cases hlt : idx a < (m : Int)
        · exact hB a hlt
        · exact absurd ⟨a, by omega⟩ hex
  obtain ⟨B, hB⟩ := key N.toNat
  exact ⟨B, fun a => hB a (by have := hrange a; omega)⟩

theorem flash_eventually_all {α : Type} (idx : α → Int) (N : Int)
    (hrange : ∀ a, 0 ≤ idx a ∧ idx a < N) (hinj : ∀ a b, idx a = idx b → a = b)
    (P : α → Nat → Prop) (h : ∀ a, ∃ t, ∀ d, t ≤ d → P a d) : ∃ T, ∀ a, P a T := by
  classical
  obtain ⟨B, hB⟩ := flash_finite_bound idx N hrange hinj (fun a => Classical.choose (h a))
  exact ⟨B, fun a => Classical.choose_spec (h a) B (hB a)⟩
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

-- The model's safety properties, each derived in a single state from the given clauses.
derive [TypeOK] from [TypeOK_memData, TypeOK_currData, TypeOK_prevData, TypeOK_cacheData, TypeOK_uniData, TypeOK_wbData, TypeOK_shwbData, TypeOK_shrSet, TypeOK_invSet, TypeOK_uniCmd, TypeOK_fwdCmd]

derive [CacheDataProp] from [InvData_E, InvData_S_coll, InvData_S_noColl]

derive [MemDataProp] from [InvData_mem]

derive [Lemma_1] from [InvExcl_E_dirty, InvExcl_E_wb, InvExcl_E_shwb, InvExcl_E_excl, InvExcl_E_homePut, InvExcl_E_putX]

derive [Lemma_2] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_3] from [InvFwd_pending, InvFwd_local, InvFwd_srcDef, InvFwd_src, InvFwd_cmd]

derive [Lemma_4] from [InvInvMsg, InvPending_iff, InvPending_coll_nakc, InvPending_coll_shwb, InvColl_fwdHomeDef, InvColl_fwdHome, InvColl_putXHomeDef, InvColl_putXHome, InvColl_putXSrcDef, InvColl_putXSrc]
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 50000000 in
set_option veil.smt.trust false in
prove_temporal_by [ReqProgress]
  set_option maxHeartbeats 50000000 in
    intro hFair
    simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
    intro n k hP
    have hWFD := (hFair.1 n).1
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFD
    have hWFR := (hFair.1 n).2.2
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred] at hWFR
    clear hFair hInit
    have hS : ∀ t, (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ≠ UNI_None → ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ∧ (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n ∧ ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)) ∨ (NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)))) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1)))) ∨ NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) := by
      intro t hU
      clear hWFD hWFR hP
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_none] at c0
      clear hI
      have hn := hNext t
      simp only [Lentil.action_pred] at hn
      unfold NextStep at hn
      obtain ⟨label, hl⟩ := hn
      unfold NextTr at hl
      cases label
      case Store src d =>
        left
        have h2 := Store.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src d th _ _ hl
        simp only [Store.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote src c =>
        by_cases hsn : src = n
        · subst hsn
          exfalso
          have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
          simp only [PI_Remote.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
          simp only [PI_Remote.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Get_Get =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exfalso
          have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Get_Put =>
        left
        have h2 := PI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_GetX_GetX =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exfalso
          have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_GetX_PutX =>
        left
        have h2 := PI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_PutX dst =>
        left
        have h2 := PI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [PI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_PutX =>
        left
        have h2 := PI_Local_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_Replace src =>
        by_cases hsn : src = n
        · subst hsn
          exfalso
          have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [PI_Remote_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [PI_Remote_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Replace =>
        left
        have h2 := PI_Local_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Nak dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inl hl))
        · left
          have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Nak_Clear =>
        left
        have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Nak_Clear.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Get_Nak src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inl hl)))
        · left
          have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Get_Get src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hl))))
        · left
          have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Get_Put src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hl)))))
        · left
          have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Nak src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst, hl⟩))))))))))))
        · left
          have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Get_Put src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst, hl⟩)))))))))))))
        · left
          have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_Nak src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
        · left
          have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_GetX src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))
        · left
          have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_PutX src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))
        · left
          have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_GetX_PutX src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨dst, hl⟩))))))))))))))
        · left
          have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Put =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsn, Or.inl hl⟩)))))))))))
        · left
          have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Put dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))))
        · left
          have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_PutXAcksDone =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsn, Or.inr hl⟩)))))))))))
        · left
          have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_PutXAcksDone.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_PutX dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))))
        · left
          have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Inv dst =>
        left
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_InvAck src =>
        left
        have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_InvAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Wb =>
        left
        have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Wb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_FAck =>
        left
        have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_FAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_ShWb =>
        left
        have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_ShWb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Replace src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inr hl)
        · left
          have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case stutter =>
        left
        have h2 := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [stutter.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
    have hU2 : ∀ t, (NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)))) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1)))) → 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) := by
      intro t hD hpos
      clear hWFD hWFR hP hS
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvDir_dirtyRemote] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvDir_head_notHome] at c1
      clear hI
      clear hNext hInv
      rcases hD with h | h | h | h | h | h | h | h | h | ⟨hH, h | h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩
      · have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Remote_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
        simp only [NI_Local_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
        simp only [NI_Local_PutXAcksDone.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
    have hU3 : ∀ t, NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≤ (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ∧ ((if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4 → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) := by
      intro t hd
      clear hWFD hWFR hP hS hU2 hNext hInv
      have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
      simp only [NI_Replace.ext.tr] at h2
      simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
      simp only [funext_iff] at h2
      (try split_ifs at h2) <;> grind
    have hU1 : ∀ t, 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≤ (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) := by
      intro t hpos
      have hU : (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ≠ UNI_None := by
        intro h
        simp [h] at hpos
      rcases hS t hU with ⟨e1, e2, e3, e4, e5⟩ | hD | hR
      · rw [e1, e2, e3, e4, e5]
      · exact Nat.le_of_lt (hU2 t hD hpos)
      · exact (hU3 t hR).1
    have hU5 : ∀ t, (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4 → ∃ s', NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
      intro t h4
      clear hWFD hWFR hP hS hU1 hU2 hU3 hNext hInv
      have hR : (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace := by grind
      clear h4
      show Transition.enabled _ th _
      rw [NI_Replace.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
      simp only [NI_Replace.ext.enabled]
      grind
    have hU4 : ∀ t, 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≠ 4 → ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s')) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') := by
      intro t hpos h4
      clear hWFD hWFR hP hS hU1 hU2 hU3 hU5 hNext
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [TypeOK_uniCmd] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_procDef] at c1
      have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_procSelf] at c2
      have c3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_getX] at c3
      clear hI
      clear hInv
      rcases uniCmdU_EnumClass.complete ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n) with h | h | h | h | h | h | h
      · exfalso; grind
      · exfalso; simp [h] at hpos
      · by_cases hh : (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · have hR : (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n ≠ RP_Replace := by
            intro hR
            apply h4
            grind
          clear hpos h4
          by_cases cP : (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
              simp only [NI_Local_Get_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inl hs')⟩
          · by_cases cD : (χ_rep State.Label.dirDirty).get (getFrom (e (i + t)) : State χ).dirDirty = true
            · by_cases cL : (χ_rep State.Label.dirLocal).get (getFrom (e (i + t)) : State χ).dirLocal = true
              · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = CACHE_E
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Put.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inl hs')))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inl hs')⟩
              · by_cases cH : (χ_rep State.Label.dirHeadPtrDef).get (getFrom (e (i + t)) : State χ).dirHeadPtrDef = true ∧ (χ_rep State.Label.dirHeadPtr).get (getFrom (e (i + t)) : State χ).dirHeadPtr = n
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inl hs')⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Get.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Get.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inl hs'))⟩
            · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                show Transition.enabled _ th _
                rw [NI_Local_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                simp only [NI_Local_Get_Put.ext.enabled]
                grind
              exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inl hs')))⟩
        · clear hpos h4
          by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = CACHE_E
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Get_Put.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩)))))))))))⟩
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
      · by_cases hh : (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · clear hpos h4
          by_cases cP : (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
              simp only [NI_Local_GetX_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
          · by_cases cD : (χ_rep State.Label.dirDirty).get (getFrom (e (i + t)) : State χ).dirDirty = true
            · by_cases cL : (χ_rep State.Label.dirLocal).get (getFrom (e (i + t)) : State χ).dirLocal = true
              · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = CACHE_E
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_PutX.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
              · by_cases cH : (χ_rep State.Label.dirHeadPtrDef).get (getFrom (e (i + t)) : State χ).dirHeadPtrDef = true ∧ (χ_rep State.Label.dirHeadPtr).get (getFrom (e (i + t)) : State χ).dirHeadPtr = n
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_GetX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_GetX.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))⟩
            · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                show Transition.enabled _ th _
                rw [NI_Local_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                simp only [NI_Local_GetX_PutX.ext.enabled]
                grind
              exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))⟩
        · clear hpos h4
          by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = CACHE_E
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_GetX_PutX.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, hs'⟩))))))))))))⟩
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
      · clear hpos h4
        by_cases hH : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Local_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_Local_Put.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH, Or.inl hs'⟩)))))))))⟩
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Remote_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
            simp only [NI_Remote_Put.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))))⟩
      · clear hpos h4
        by_cases hH : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Local_PutXAcksDone.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_Local_PutXAcksDone.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH, Or.inr hs'⟩)))))))))⟩
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Remote_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
            simp only [NI_Remote_PutX.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))))⟩
      · clear hpos h4
        obtain ⟨s', hs'⟩ : ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
          show Transition.enabled _ th _
          rw [NI_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
          simp only [NI_Nak.ext.enabled]
          grind
        exact ⟨s', Or.inl hs'⟩
    have hzero := flash_rank_reaches_zero (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) k
      (fun t _ hpos => hU1 t hpos)
      (fun t _ hpos hc => by
        try simp only [] at hc
        try simp only [] at hpos
        by_cases h4 : (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4
        · obtain ⟨d, hd⟩ := hWFR t (fun d => by
            have := hU5 (t + d) (by rw [hc d]; exact h4)
            simpa only [← Nat.add_assoc] using this)
          have hlt := (hU3 (t + d) (by simpa only [← Nat.add_assoc] using hd)).2 (by rw [hc d]; exact h4)
          have heq := flash_eventually_const_or_drop (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) t hc d
          try simp only [] at heq
          try simp only [← Nat.add_assoc] at hlt
          try simp only [← Nat.add_assoc] at heq
          omega
        · obtain ⟨d, hd⟩ := hWFD t (fun d => by
            have := hU4 (t + d) (by rw [hc d]; exact hpos) (by rw [hc d]; exact h4)
            simpa only [← Nat.add_assoc] using this)
          have hlt := hU2 (t + d) (by simpa only [← Nat.add_assoc] using hd) (by rw [hc d]; exact hpos)
          have heq := flash_eventually_const_or_drop (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) t hc d
          try simp only [] at heq
          try simp only [← Nat.add_assoc] at hlt
          try simp only [← Nat.add_assoc] at heq
          omega)
    obtain ⟨d, hd⟩ := hzero
    clear hS hU1 hU2 hU3 hU4 hU5 hWFD hWFR hNext
    refine ⟨d, ?_⟩
    have hI := hInv (k + d)
    have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [InvProcUni_none] at c0
    clear hI hInv
    try simp only [] at hd
    simp only [← Nat.add_assoc] at hd c0
    grind

set_option maxHeartbeats 50000000 in
set_option veil.smt.trust false in
prove_temporal_by [DirProgress]
  set_option maxHeartbeats 50000000 in
    intro hFair
    simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
    intro k hP
    have hA := hass
    unfold Assumptions at hA
    simp only [node_finite_range, node_finite_injective] at hA
    have hRange := hA.2.2.1
    have hInj := hA.2.2.2
    clear hA
    have hIP : ∀ (n : node) (k : ℕ), (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + k)) : State χ).invMsgCmd n ≠ INV_None → ∃ k_1, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + k + k_1)) : State χ).invMsgCmd n = INV_None := by
      intro n k hP
      have hWF := (hFair.1 n).2.1
      simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
      -- InvAck never becomes Inv again.
      have hstep : ∀ t, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n = INV_InvAck → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n ≠ INV_Inv := by
        intro t hAck
        have hI := hInv (t)
        have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvHome_inv] at c0
        have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvInvMsg] at c1
        have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvPending_iff] at c2
        clear hI
        have hn := hNext t
        simp only [Lentil.action_pred] at hn
        unfold NextStep at hn
        obtain ⟨label, hl⟩ := hn
        unfold NextTr at hl
        cases label
        case Store src d =>
          have h2 := Store.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src d th _ _ hl
          simp only [Store.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Remote src c =>
          have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
          simp only [PI_Remote.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_Get_Get =>
          have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_Get_Put =>
          have h2 := PI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_GetX_GetX =>
          have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_GetX_PutX =>
          have h2 := PI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Remote_PutX dst =>
          have h2 := PI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [PI_Remote_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_PutX =>
          have h2 := PI_Local_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Remote_Replace src =>
          have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [PI_Remote_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case PI_Local_Replace =>
          have h2 := PI_Local_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Nak dst =>
          have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Nak_Clear =>
          have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Nak_Clear.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_Get_Nak src =>
          have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_Get_Get src =>
          have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_Get_Put src =>
          have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Remote_Nak src dst =>
          have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Remote_Get_Put src dst =>
          have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_GetX_Nak src =>
          have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_GetX_GetX src =>
          have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_GetX_PutX src =>
          have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Remote_GetX_PutX src dst =>
          have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_Put =>
          have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Remote_Put dst =>
          have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Local_PutXAcksDone =>
          have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_PutXAcksDone.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Remote_PutX dst =>
          have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Inv dst =>
          have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Inv.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_InvAck src =>
          have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_InvAck.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Wb =>
          have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Wb.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_FAck =>
          have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_FAck.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_ShWb =>
          have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_ShWb.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case NI_Replace src =>
          have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
        case stutter =>
          have h2 := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [stutter.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          grind
      -- The fair group is enabled while the message is pending.
      have hen : ∀ t, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n ≠ INV_None →
          ∃ s', NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_InvAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
        intro t hv
        have hI := hInv (t)
        have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvHome_inv] at c0
        have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvInvMsg] at c1
        have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [InvPending_iff] at c2
        clear hI
        rw [exists_or]
        rcases invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n) with h | h | h
        · exact absurd h hv
        · left
          show Transition.enabled _ th _
          rw [NI_Inv.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
          simp only [NI_Inv.ext.enabled]
          grind
        · right
          show Transition.enabled _ th _
          rw [NI_InvAck.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
          simp only [NI_InvAck.ext.enabled]
          grind
      -- Effects of the fair group.
      have hInvEff : ∀ t, NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n = INV_InvAck := by
        intro t hd
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      have hInvPre : ∀ t, NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n = INV_Inv := by
        intro t hd
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      have hAckEff : ∀ t, NI_InvAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n = INV_None := by
        intro t hd
        have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
        simp only [NI_InvAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      -- Main argument.
      by_contra hne
      simp only [not_exists] at hne
      have hne' : ∀ t, k ≤ t → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n ≠ INV_None := by
        intro t ht
        have := hne (t - k)
        rwa [show i + k + (t - k) = i + t by omega] at this
      obtain ⟨d1, hd1⟩ := hWF k (fun d => by
        have := hen (k + d) (hne' (k + d) (by omega))
        simpa only [← Nat.add_assoc] using this)
      rcases hd1 with hd1 | hd1
      · have hpost := hInvEff (k + d1) (by simpa only [← Nat.add_assoc] using hd1)
        have hpersist : ∀ m, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + (k + d1 + 1 + m))) : State χ).invMsgCmd n = INV_InvAck := by
          intro m
          induction m with
          | zero => simpa only [Nat.add_zero, ← Nat.add_assoc] using hpost
          | succ m ih =>
            have h1 := hstep (k + d1 + 1 + m) (by simpa only [← Nat.add_assoc] using ih)
            have h2 := hne' (k + d1 + 1 + m + 1) (by omega)
            rcases invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + (k + d1 + 1 + (m + 1)))) : State χ).invMsgCmd n) with h | h | h
            · exact absurd (by simpa only [← Nat.add_assoc] using h) h2
            · exact absurd (by simpa only [← Nat.add_assoc] using h) h1
            · exact h
        obtain ⟨d2, hd2⟩ := hWF (k + d1 + 1) (fun d => by
          have := hen (k + d1 + 1 + d) (hne' _ (by omega))
          simpa only [← Nat.add_assoc] using this)
        rcases hd2 with hd2 | hd2
        · have h3 := hInvPre (k + d1 + 1 + d2) (by simpa only [← Nat.add_assoc] using hd2)
          have h4 := hpersist d2
          simp only [← Nat.add_assoc] at h3 h4
          rw [h4] at h3
          grind
        · have h3 := hAckEff (k + d1 + 1 + d2) (by simpa only [← Nat.add_assoc] using hd2)
          exact hne' (k + d1 + 1 + d2 + 1) (by omega) (by simpa only [← Nat.add_assoc] using h3)
      · have h3 := hAckEff (k + d1) (by simpa only [← Nat.add_assoc] using hd1)
        exact hne' (k + d1 + 1) (by omega) (by simpa only [← Nat.add_assoc] using h3)
    have hM : ∀ t, (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true → (χ_rep State.Label.dirPending).get (getFrom (e (i + t + 1)) : State χ).dirPending = true →
        ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ ((χ_rep State.Label.nakcCmd).get (getFrom (e (i + t)) : State χ).nakcCmd = NAKC_Nakc → (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t + 1)) : State χ).nakcCmd = NAKC_Nakc) ∧ ((χ_rep State.Label.shwbCmd).get (getFrom (e (i + t)) : State χ).shwbCmd ≠ SHWB_None → (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t + 1)) : State χ).shwbCmd ≠ SHWB_None) ∧ (((χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = UNI_PutX) → ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = UNI_PutX)) ∧
        ((χ_rep State.Label.fwdCmd).get (getFrom (e (i + t)) : State χ).fwdCmd ≠ UNI_None → (χ_rep State.Label.fwdCmd).get (getFrom (e (i + t + 1)) : State χ).fwdCmd ≠ UNI_None ∨ (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t + 1)) : State χ).nakcCmd = NAKC_Nakc ∨ (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t + 1)) : State χ).shwbCmd ≠ SHWB_None ∨ ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = UNI_PutX)) ∧ ((χ_rep State.Label.pendReqSrc).get (getFrom (e (i + t + 1)) : State χ).pendReqSrc) = ((χ_rep State.Label.pendReqSrc).get (getFrom (e (i + t)) : State χ).pendReqSrc) ∧
        ((χ_rep State.Label.collecting).get (getFrom (e (i + t)) : State χ).collecting = true → (χ_rep State.Label.collecting).get (getFrom (e (i + t + 1)) : State χ).collecting = true) ∧ ((χ_rep State.Label.collecting).get (getFrom (e (i + t)) : State χ).collecting = true → ∀ q, (χ_rep State.Label.dirInvSet).get (getFrom (e (i + t + 1)) : State χ).dirInvSet q = true → (χ_rep State.Label.dirInvSet).get (getFrom (e (i + t)) : State χ).dirInvSet q = true) := by
      intro t hd0 hd1
      clear hIP hP hFair hRange hInj
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvPending_coll_shwb] at c0
      clear hI
      have hn := hNext t
      simp only [Lentil.action_pred] at hn
      unfold NextStep at hn
      obtain ⟨label, hl⟩ := hn
      unfold NextTr at hl
      cases label
      case Store src d =>
        have h2 := Store.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src d th _ _ hl
        simp only [Store.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote src c =>
        have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
        simp only [PI_Remote.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_Get_Get =>
        have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_Get_Put =>
        have h2 := PI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_GetX_GetX =>
        have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_GetX_PutX =>
        have h2 := PI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_PutX dst =>
        have h2 := PI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [PI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_PutX =>
        have h2 := PI_Local_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_Replace src =>
        have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [PI_Remote_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_Replace =>
        have h2 := PI_Local_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Nak dst =>
        have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Nak_Clear =>
        have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Nak_Clear.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Get_Nak src =>
        have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Get_Get src =>
        have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Get_Put src =>
        have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Remote_Nak src dst =>
        have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Remote_Get_Put src dst =>
        have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_GetX_Nak src =>
        have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_GetX_GetX src =>
        have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_GetX_PutX src =>
        have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Remote_GetX_PutX src dst =>
        have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Put =>
        have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Local_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Remote_Put dst =>
        have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Remote_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_PutXAcksDone =>
        have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Local_PutXAcksDone.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Remote_PutX dst =>
        have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Inv dst =>
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_InvAck src =>
        have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_InvAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Wb =>
        have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Wb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_FAck =>
        have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_FAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_ShWb =>
        have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_ShWb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Replace src =>
        have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case stutter =>
        have h2 := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [stutter.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
    by_contra hne
    simp only [not_exists, not_not] at hne
    have hDP : ∀ t, k ≤ t → (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true := by
      intro t ht
      have := hne (t - k)
      rwa [show i + k + (t - k) = i + t by omega] at this
    clear hne
    have hWFC := hFair.2.1
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFC
    have hWFS := hFair.2.2.2
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFS
    have hTC : ∀ t, k ≤ t → (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t)) : State χ).nakcCmd = NAKC_Nakc → False := by
      intro t ht hc
      clear hIP hRange hInj hWFS hFair hNext hInv
      have hper : ∀ d, (χ_rep State.Label.nakcCmd).get (getFrom (e (i + (t + d))) : State χ).nakcCmd = NAKC_Nakc := by
        intro d
        induction d with
        | zero => simpa only [Nat.add_zero] using hc
        | succ d ih =>
          have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
          have := hm.2.1 ih
          simpa only [← Nat.add_assoc] using this
      clear hM
      obtain ⟨d, hd⟩ := hWFC t (fun d => by
        have hn := hper d
        have : ∃ s', NI_Nak_Clear.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' := by
          show Transition.enabled _ th _
          rw [NI_Nak_Clear.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
          simp only [NI_Nak_Clear.ext.enabled]
          grind
        simpa only [← Nat.add_assoc] using this)
      have heff : ¬ (χ_rep State.Label.dirPending).get (getFrom (e (i + t + d + 1)) : State χ).dirPending = true := by
        have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
        simp only [NI_Nak_Clear.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      exact heff (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
    have hTS : ∀ t, k ≤ t → (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t)) : State χ).shwbCmd ≠ SHWB_None → False := by
      intro t ht hc
      clear hIP hRange hInj hWFC hTC hFair hNext hInv
      have hper : ∀ d, (χ_rep State.Label.shwbCmd).get (getFrom (e (i + (t + d))) : State χ).shwbCmd ≠ SHWB_None := by
        intro d
        induction d with
        | zero => simpa only [Nat.add_zero] using hc
        | succ d ih =>
          have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
          have := hm.2.2.1 ih
          simpa only [← Nat.add_assoc] using this
      clear hM
      obtain ⟨d, hd⟩ := hWFS t (fun d => by
        have hn := hper d
        have : ∃ s', NI_FAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' ∨ NI_ShWb.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' := by
          rw [exists_or]
          rcases shwbCmdT_EnumClass.complete ((χ_rep State.Label.shwbCmd).get (getFrom (e (i + (t + d))) : State χ).shwbCmd) with h | h | h
          · exact absurd h hn
          · right
            show Transition.enabled _ th _
            rw [NI_ShWb.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_ShWb.ext.enabled]
            grind
          · left
            show Transition.enabled _ th _
            rw [NI_FAck.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_FAck.ext.enabled]
            grind
        simpa only [← Nat.add_assoc] using this)
      have heff : ¬ (χ_rep State.Label.dirPending).get (getFrom (e (i + t + d + 1)) : State χ).dirPending = true := by
        rcases hd with hd | hd
        · have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
          simp only [NI_FAck.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
          simp only [NI_ShWb.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      exact heff (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
    have hTH : ∀ t, k ≤ t → ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = UNI_PutX) → False := by
      intro t ht hc
      clear hIP hRange hInj hWFC hWFS hTC hTS hNext hInv
      obtain ⟨h0, hh0⟩ : ∃ h0, h0 = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) := ⟨_, rfl⟩
      have hper : ∀ d, ((χ_rep State.Label.uniCmd).get (getFrom (e (i + (t + d))) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + (t + d))) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) = UNI_PutX) ∧ ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) = h0 := by
        intro d
        induction d with
        | zero => exact ⟨by simpa only [Nat.add_zero] using hc, by simpa only [Nat.add_zero] using hh0.symm⟩
        | succ d ih =>
          have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
          have e1 := hm.1
          have e2 := hm.2.2.2.1 ih.1
          have e3 := ih.2
          refine ⟨by simpa only [← Nat.add_assoc] using e2, ?_⟩
          simp only [← Nat.add_assoc] at e1 e3 ⊢
          rw [e1]
          exact e3
      clear hM
      have hWFH := (hFair.1 h0).1
      simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFH
      clear hFair
      obtain ⟨d, hd⟩ := hWFH t (fun d => by
        obtain ⟨hp, hh⟩ := hper d
        have : ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 th (e (i + (t + d))) s' ∨ (h0 = ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s')) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 dst th (e (i + (t + d))) s') ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 dst th (e (i + (t + d))) s') ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ h0 dst th (e (i + (t + d))) s') := by
          rcases hp with hp | hp
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
              simp only [NI_Local_Put.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh.symm, Or.inl hs'⟩)))))))))⟩
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_PutXAcksDone.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
              simp only [NI_Local_PutXAcksDone.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh.symm, Or.inr hs'⟩)))))))))⟩
        simpa only [← Nat.add_assoc] using this)
      obtain ⟨hp, hh⟩ := hper d
      simp only [← Nat.add_assoc] at hp hh
      clear hper hWFH
      have heff : ¬ (χ_rep State.Label.dirPending).get (getFrom (e (i + t + d + 1)) : State χ).dirPending = true := by
        rcases hd with h | h | h | h | h | h | h | h | h | ⟨hH, h | h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩
        · have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_Get_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_GetX_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Local_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Remote_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 th _ _ h
          simp only [NI_Remote_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
          simp only [NI_Local_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
          simp only [NI_Local_PutXAcksDone.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 dst th _ _ h
          simp only [NI_Remote_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 dst th _ _ h
          simp only [NI_Remote_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 dst th _ _ h
          simp only [NI_Remote_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      exact heff (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
    have hFW : ∀ t, k ≤ t → (χ_rep State.Label.fwdCmd).get (getFrom (e (i + t)) : State χ).fwdCmd ≠ UNI_None → False := by
      intro t ht hf
      clear hIP hRange hInj hWFC hWFS hNext
      by_cases hex : ∃ d, (χ_rep State.Label.nakcCmd).get (getFrom (e (i + (t + d))) : State χ).nakcCmd = NAKC_Nakc ∨ (χ_rep State.Label.shwbCmd).get (getFrom (e (i + (t + d))) : State χ).shwbCmd ≠ SHWB_None ∨ ((χ_rep State.Label.uniCmd).get (getFrom (e (i + (t + d))) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + (t + d))) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) = UNI_PutX)
      · obtain ⟨d, hc | hc | hc⟩ := hex
        · exact hTC (t + d) (by omega) hc
        · exact hTS (t + d) (by omega) hc
        · exact hTH (t + d) (by omega) hc
      · simp only [not_exists, not_or] at hex
        clear hTC hTS hTH
        obtain ⟨src, hsrc⟩ : ∃ src, src = ((χ_rep State.Label.pendReqSrc).get (getFrom (e (i + t)) : State χ).pendReqSrc) := ⟨_, rfl⟩
        have hper : ∀ d, (χ_rep State.Label.fwdCmd).get (getFrom (e (i + (t + d))) : State χ).fwdCmd ≠ UNI_None ∧ ((χ_rep State.Label.pendReqSrc).get (getFrom (e (i + (t + d))) : State χ).pendReqSrc) = src := by
          intro d
          induction d with
          | zero => exact ⟨by simpa only [Nat.add_zero] using hf, by simpa only [Nat.add_zero] using hsrc.symm⟩
          | succ d ih =>
            have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
            have h5 := hm.2.2.2.2.1 ih.1
            have h6 := hm.2.2.2.2.2.1
            have hx := hex (d + 1)
            have e3 := ih.2
            clear hm
            simp only [← Nat.add_assoc] at h5 h6 hx e3 ⊢
            refine ⟨?_, ?_⟩
            · rcases h5 with h5 | h5 | h5 | h5 | h5
              · exact h5
              · exact absurd h5 hx.1
              · exact absurd h5 hx.2.1
              · exact absurd h5 hx.2.2.1
              · exact absurd h5 hx.2.2.2
            · rw [h6]
              exact e3
        clear hM hDP
        have hWFF := (hFair.1 src).1
        simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFF
        clear hFair
        obtain ⟨d, hd⟩ := hWFF t (fun d => by
          obtain ⟨hf', hs'⟩ := hper d
          have hI := hInv (t + d)
          have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvFwdCmd_src_fwd] at c0
          have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvProcUni_procDef] at c1
          have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvProcUni_procSelf] at c2
          clear hI
          have hreq := c0 hf'
          rw [hs'] at hreq
          have : ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src th (e (i + (t + d))) s' ∨ (src = ((χ_rep State.Label.Home).get (getFrom (e (i + (t + d))) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s' ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + (t + d))) s')) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src dst th (e (i + (t + d))) s') ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src dst th (e (i + (t + d))) s') ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src dst th (e (i + (t + d))) s') := by
            rcases hreq.1 with hg | hg
            · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + (t + d))) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) = CACHE_E
              · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) th (e (i + (t + d))) s' := by
                  show Transition.enabled _ th _
                  rw [NI_Remote_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src)]
                  simp only [NI_Remote_Get_Put.ext.enabled]
                  grind
                exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩)))))))))))⟩
              · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) th (e (i + (t + d))) s' := by
                  show Transition.enabled _ th _
                  rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src)]
                  simp only [NI_Remote_Nak.ext.enabled]
                  grind
                exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
            · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + (t + d))) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) = CACHE_E
              · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) th (e (i + (t + d))) s' := by
                  show Transition.enabled _ th _
                  rw [NI_Remote_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src)]
                  simp only [NI_Remote_GetX_PutX.ext.enabled]
                  grind
                exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, hs'⟩))))))))))))⟩
              · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src) th (e (i + (t + d))) s' := by
                  show Transition.enabled _ th _
                  rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ src ((χ_rep State.Label.uniProc).get (getFrom (e (i + (t + d))) : State χ).uniProc src)]
                  simp only [NI_Remote_Nak.ext.enabled]
                  grind
                exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
          simpa only [← Nat.add_assoc] using this)
        have hres : (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t + d + 1)) : State χ).nakcCmd = NAKC_Nakc ∨ (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t + d + 1)) : State χ).shwbCmd ≠ SHWB_None ∨ ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t + d + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + d + 1)) : State χ).Home) = UNI_Put ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + d + 1)) : State χ).uniCmd ((χ_rep State.Label.Home).get (getFrom (e (i + t + d + 1)) : State χ).Home) = UNI_PutX) := by
          obtain ⟨hf', hs'⟩ := hper d
          have hI := hInv (t + d)
          have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvFwdCmd_src_fwd] at c0
          clear hI
          clear hInv hper hex
          have hreq := c0 hf'
          rw [hs'] at hreq
          simp only [← Nat.add_assoc] at hreq
          clear c0 hf' hs'
          rcases hd with h | h | h | h | h | h | h | h | h | ⟨hH, h | h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩
          · have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Nak.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_Get_Nak.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_Get_Get.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_Get_Put.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_GetX_Nak.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_GetX_GetX.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Local_GetX_PutX.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Remote_Put.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ h
            simp only [NI_Remote_PutX.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
            simp only [NI_Local_Put.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
            simp only [NI_Local_PutXAcksDone.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ h
            simp only [NI_Remote_Nak.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ h
            simp only [NI_Remote_Get_Put.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
          · have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ h
            simp only [NI_Remote_GetX_PutX.ext.tr] at h2
            simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
            simp only [funext_iff] at h2
            (try split_ifs at h2) <;> grind
        have hx := hex (d + 1)
        simp only [← Nat.add_assoc] at hx
        rcases hres with h | h | h | h
        · exact hx.1 h
        · exact hx.2.1 h
        · exact hx.2.2.1 h
        · exact hx.2.2.2 h
    have hCL : ∀ t, k ≤ t → (χ_rep State.Label.collecting).get (getFrom (e (i + t)) : State χ).collecting = true → False := by
      intro t ht hcol
      clear hFair hWFC hWFS hTC hTS hTH hFW hNext
      have hcolp : ∀ d, (χ_rep State.Label.collecting).get (getFrom (e (i + (t + d))) : State χ).collecting = true := by
        intro d
        induction d with
        | zero => simpa only [Nat.add_zero] using hcol
        | succ d ih =>
          have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
          have := hm.2.2.2.2.2.2.1 ih
          simpa only [← Nat.add_assoc] using this
      have hshr : ∀ d q, (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + (d + 1)))) : State χ).dirInvSet q = true → (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + d))) : State χ).dirInvSet q = true := by
        intro d q hq
        have hm := hM (t + d) (hDP (t + d) (by omega)) (by simpa only [← Nat.add_assoc] using hDP (t + d + 1) (by omega))
        exact hm.2.2.2.2.2.2.2 (hcolp d) q (by simpa only [← Nat.add_assoc] using hq)
      clear hM hDP
      have hmono : ∀ d1 d2, d1 ≤ d2 → ∀ q, (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + d2))) : State χ).dirInvSet q = true → (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + d1))) : State χ).dirInvSet q = true := by
        intro d1 d2 hle q
        induction d2 with
        | zero =>
          intro h
          have h0 : d1 = 0 := by omega
          subst h0
          exact h
        | succ d2 ih =>
          intro h
          by_cases heq : d1 = d2 + 1
          · subst heq
            exact h
          · exact ih (by omega) (hshr d2 q h)
      have hev : ∀ q, ∃ tq, ∀ d, tq ≤ d → ¬ (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + d))) : State χ).dirInvSet q = true := by
        intro q
        by_cases hq : (χ_rep State.Label.dirInvSet).get (getFrom (e (i + t)) : State χ).dirInvSet q = true
        · have hI := hInv t
          have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvInvMsg] at c0
          clear hI
          have hne : (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd q ≠ INV_None := by grind
          obtain ⟨d0, hd0⟩ := hIP q t hne
          refine ⟨d0, fun d hd hx => ?_⟩
          have hx0 := hmono d0 d hd q hx
          have hI := hInv (t + d0)
          have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [InvInvMsg] at c1
          clear hI
          have hc := hcolp d0
          clear hInv hIP hcolp hshr hmono
          simp only [← Nat.add_assoc] at hx0 hc c1
          grind
        · refine ⟨0, fun d _ hx => hq ?_⟩
          have := hmono 0 d (Nat.zero_le _) q hx
          simpa only [Nat.add_zero] using this
      obtain ⟨T, hT⟩ := flash_eventually_all _ _ hRange hInj (fun q d => ¬ (χ_rep State.Label.dirInvSet).get (getFrom (e (i + (t + d))) : State χ).dirInvSet q = true) hev
      have hI := hInv (t + T)
      have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvColl_invSet] at c2
      obtain ⟨q, hq⟩ := c2 (hcolp T)
      exact hT q hq
    have hI := hInv k
    have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [InvPending_iff] at c0
    clear hI
    rcases c0.1 hP with h | h | h | h | h
    · exact hCL k (Nat.le_refl k) h
    · exact hFW k (Nat.le_refl k) h
    · exact hTC k (Nat.le_refl k) h
    · exact hTS k (Nat.le_refl k) h
    · exact hTH k (Nat.le_refl k) h

set_option maxHeartbeats 50000000 in
set_option veil.smt.trust false in
prove_temporal_by [UniProgress]
  set_option maxHeartbeats 50000000 in
    intro hFair
    simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
    intro n k hP
    have hWFD := (hFair.1 n).1
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or, Lentil.tl_and] at hWFD
    have hWFR := (hFair.1 n).2.2
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred] at hWFR
    clear hFair hInit
    have hS : ∀ t, (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ≠ UNI_None → ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ∧ (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n ∧ ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)) ∨ (NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)))) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1)))) ∨ NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) := by
      intro t hU
      clear hWFD hWFR hP
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_none] at c0
      clear hI
      have hn := hNext t
      simp only [Lentil.action_pred] at hn
      unfold NextStep at hn
      obtain ⟨label, hl⟩ := hn
      unfold NextTr at hl
      cases label
      case Store src d =>
        left
        have h2 := Store.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src d th _ _ hl
        simp only [Store.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote src c =>
        by_cases hsn : src = n
        · subst hsn
          exfalso
          have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
          simp only [PI_Remote.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
          simp only [PI_Remote.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Get_Get =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exfalso
          have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Get_Put =>
        left
        have h2 := PI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_GetX_GetX =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exfalso
          have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [PI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_GetX_PutX =>
        left
        have h2 := PI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_PutX dst =>
        left
        have h2 := PI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [PI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Local_PutX =>
        left
        have h2 := PI_Local_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case PI_Remote_Replace src =>
        by_cases hsn : src = n
        · subst hsn
          exfalso
          have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [PI_Remote_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
        · left
          have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [PI_Remote_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case PI_Local_Replace =>
        left
        have h2 := PI_Local_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Nak dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inl hl))
        · left
          have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Nak_Clear =>
        left
        have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Nak_Clear.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Local_Get_Nak src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inl hl)))
        · left
          have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Get_Get src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hl))))
        · left
          have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Get.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Get_Put src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hl)))))
        · left
          have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Nak src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst, hl⟩))))))))))))
        · left
          have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Get_Put src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst, hl⟩)))))))))))))
        · left
          have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_Get_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_Nak src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
        · left
          have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_Nak.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_GetX src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))
        · left
          have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_GetX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_GetX_PutX src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))
        · left
          have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Local_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_GetX_PutX src dst =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨dst, hl⟩))))))))))))))
        · left
          have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
          simp only [NI_Remote_GetX_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_Put =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsn, Or.inl hl⟩)))))))))))
        · left
          have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_Put dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))))
        · left
          have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_Put.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Local_PutXAcksDone =>
        by_cases hsn : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsn, Or.inr hl⟩)))))))))))
        · left
          have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
          simp only [NI_Local_PutXAcksDone.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Remote_PutX dst =>
        by_cases hsn : dst = n
        · subst hsn
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))))))
        · left
          have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
          simp only [NI_Remote_PutX.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case NI_Inv dst =>
        left
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_InvAck src =>
        left
        have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_InvAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Wb =>
        left
        have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Wb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_FAck =>
        left
        have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_FAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_ShWb =>
        left
        have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_ShWb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      case NI_Replace src =>
        by_cases hsn : src = n
        · subst hsn
          exact Or.inr (Or.inr hl)
        · left
          have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
          simp only [NI_Replace.ext.tr] at h2
          simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
          simp only [funext_iff] at h2
          (try split_ifs at h2) <;> grind
      case stutter =>
        left
        have h2 := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [stutter.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
    have hU2 : ∀ t, (NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)))) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1))) ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) (e (i + t + 1)))) → 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) := by
      intro t hD hpos
      clear hWFD hWFR hP hS
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvDir_dirtyRemote] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvDir_head_notHome] at c1
      clear hI
      clear hNext hInv
      rcases hD with h | h | h | h | h | h | h | h | h | ⟨hH, h | h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩ | ⟨dst, h⟩
      · have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Remote_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ h
        simp only [NI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
        simp only [NI_Local_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ h
        simp only [NI_Local_PutXAcksDone.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
      · have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n dst th _ _ h
        simp only [NI_Remote_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        (try split_ifs at h2) <;> grind
    have hU3 : ∀ t, NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≤ (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ∧ ((if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4 → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) := by
      intro t hd
      clear hWFD hWFR hP hS hU2 hNext hInv
      have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
      simp only [NI_Replace.ext.tr] at h2
      simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
      simp only [funext_iff] at h2
      (try split_ifs at h2) <;> grind
    have hU1 : ∀ t, 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t + 1)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t + 1)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t + 1)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t + 1)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≤ (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) := by
      intro t hpos
      have hU : (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n ≠ UNI_None := by
        intro h
        simp [h] at hpos
      rcases hS t hU with ⟨e1, e2, e3, e4, e5⟩ | hD | hR
      · rw [e1, e2, e3, e4, e5]
      · exact Nat.le_of_lt (hU2 t hD hpos)
      · exact (hU3 t hR).1
    have hU5 : ∀ t, (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4 → ∃ s', NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
      intro t h4
      clear hWFD hWFR hP hS hU1 hU2 hU3 hNext hInv
      have hR : (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace := by grind
      clear h4
      show Transition.enabled _ th _
      rw [NI_Replace.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
      simp only [NI_Replace.ext.enabled]
      grind
    have hU4 : ∀ t, 0 < (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) → (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) ≠ 4 → ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ (n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) ∧ (NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' ∨ NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s')) ∨ (∃ dst, NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') ∨ (∃ dst, NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') ∨ (∃ dst, NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n dst th (e (i + t)) s') := by
      intro t hpos h4
      clear hWFD hWFR hP hS hU1 hU2 hU3 hU5 hNext
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [TypeOK_uniCmd] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_procDef] at c1
      have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_procSelf] at c2
      have c3 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvProcUni_getX] at c3
      clear hI
      clear hInv
      rcases uniCmdU_EnumClass.complete ((χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n) with h | h | h | h | h | h | h
      · exfalso; grind
      · exfalso; simp [h] at hpos
      · by_cases hh : (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · have hR : (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n ≠ RP_Replace := by
            intro hR
            apply h4
            grind
          clear hpos h4
          by_cases cP : (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
              simp only [NI_Local_Get_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inl hs')⟩
          · by_cases cD : (χ_rep State.Label.dirDirty).get (getFrom (e (i + t)) : State χ).dirDirty = true
            · by_cases cL : (χ_rep State.Label.dirLocal).get (getFrom (e (i + t)) : State χ).dirLocal = true
              · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = CACHE_E
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Put.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inl hs')))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inl hs')⟩
              · by_cases cH : (χ_rep State.Label.dirHeadPtrDef).get (getFrom (e (i + t)) : State χ).dirHeadPtrDef = true ∧ (χ_rep State.Label.dirHeadPtr).get (getFrom (e (i + t)) : State χ).dirHeadPtr = n
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inl hs')⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Get.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_Get_Get.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_Get_Get.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inl hs'))⟩
            · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                show Transition.enabled _ th _
                rw [NI_Local_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                simp only [NI_Local_Get_Put.ext.enabled]
                grind
              exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inl hs')))⟩
        · clear hpos h4
          by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = CACHE_E
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Get_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Get_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Get_Put.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩)))))))))))⟩
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
      · by_cases hh : (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · clear hpos h4
          by_cases cP : (χ_rep State.Label.dirPending).get (getFrom (e (i + t)) : State χ).dirPending = true
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
              simp only [NI_Local_GetX_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
          · by_cases cD : (χ_rep State.Label.dirDirty).get (getFrom (e (i + t)) : State χ).dirDirty = true
            · by_cases cL : (χ_rep State.Label.dirLocal).get (getFrom (e (i + t)) : State χ).dirLocal = true
              · by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) = CACHE_E
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_PutX.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
              · by_cases cH : (χ_rep State.Label.dirHeadPtrDef).get (getFrom (e (i + t)) : State χ).dirHeadPtrDef = true ∧ (χ_rep State.Label.dirHeadPtr).get (getFrom (e (i + t)) : State χ).dirHeadPtr = n
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_Nak.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
                · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_GetX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                    show Transition.enabled _ th _
                    rw [NI_Local_GetX_GetX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                    simp only [NI_Local_GetX_GetX.ext.enabled]
                    grind
                  exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))⟩
            · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
                show Transition.enabled _ th _
                rw [NI_Local_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
                simp only [NI_Local_GetX_PutX.ext.enabled]
                grind
              exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))⟩
        · clear hpos h4
          by_cases cE : (χ_rep State.Label.cacheState).get (getFrom (e (i + t)) : State χ).cacheState ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = CACHE_E
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_GetX_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_GetX_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_GetX_PutX.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, hs'⟩))))))))))))⟩
          · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) th (e (i + t)) s' := by
              show Transition.enabled _ th _
              rw [NI_Remote_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n)]
              simp only [NI_Remote_Nak.ext.enabled]
              grind
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs'⟩))))))))))⟩
      · clear hpos h4
        by_cases hH : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Local_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_Local_Put.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH, Or.inl hs'⟩)))))))))⟩
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_Put.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Remote_Put.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
            simp only [NI_Remote_Put.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))))⟩
      · clear hpos h4
        by_cases hH : n = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home)
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Local_PutXAcksDone.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Local_PutXAcksDone.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
            simp only [NI_Local_PutXAcksDone.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hH, Or.inr hs'⟩)))))))))⟩
        · obtain ⟨s', hs'⟩ : ∃ s', NI_Remote_PutX.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
            show Transition.enabled _ th _
            rw [NI_Remote_PutX.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
            simp only [NI_Remote_PutX.ext.enabled]
            grind
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))))))⟩
      · clear hpos h4
        obtain ⟨s', hs'⟩ : ∃ s', NI_Nak.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
          show Transition.enabled _ th _
          rw [NI_Nak.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
          simp only [NI_Nak.ext.enabled]
          grind
        exact ⟨s', Or.inl hs'⟩
    have hzero := flash_rank_reaches_zero (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) k
      (fun t _ hpos => hU1 t hpos)
      (fun t _ hpos hc => by
        try simp only [] at hc
        try simp only [] at hpos
        by_cases h4 : (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1) = 4
        · obtain ⟨d, hd⟩ := hWFR t (fun d => by
            have := hU5 (t + d) (by rw [hc d]; exact h4)
            simpa only [← Nat.add_assoc] using this)
          have hlt := (hU3 (t + d) (by simpa only [← Nat.add_assoc] using hd)).2 (by rw [hc d]; exact h4)
          have heq := flash_eventually_const_or_drop (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) t hc d
          try simp only [] at heq
          try simp only [← Nat.add_assoc] at hlt
          try simp only [← Nat.add_assoc] at heq
          omega
        · obtain ⟨d, hd⟩ := hWFD t (fun d => by
            have := hU4 (t + d) (by rw [hc d]; exact hpos) (by rw [hc d]; exact h4)
            simpa only [← Nat.add_assoc] using this)
          have hlt := hU2 (t + d) (by simpa only [← Nat.add_assoc] using hd) (by rw [hc d]; exact hpos)
          have heq := flash_eventually_const_or_drop (fun t => (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_None then (0 : ℕ) else if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∨ (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_GetX then (if (χ_rep State.Label.uniProcDef).get (getFrom (e (i + t)) : State χ).uniProcDef n = true ∧ ((χ_rep State.Label.uniProc).get (getFrom (e (i + t)) : State χ).uniProc n) = ((χ_rep State.Label.Home).get (getFrom (e (i + t)) : State χ).Home) then (if (χ_rep State.Label.uniCmd).get (getFrom (e (i + t)) : State χ).uniCmd n = UNI_Get ∧ (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n = RP_Replace then 4 else 3) else 2) else 1)) t hc d
          try simp only [] at heq
          try simp only [← Nat.add_assoc] at hlt
          try simp only [← Nat.add_assoc] at heq
          omega)
    obtain ⟨d, hd⟩ := hzero
    clear hS hU1 hU2 hU3 hU4 hU5 hWFD hWFR hNext hInv
    refine ⟨d, ?_⟩
    try simp only [] at hd
    rw [← Nat.add_assoc] at hd
    by_contra hne
    grind

set_option maxHeartbeats 50000000 in
set_option veil.smt.trust false in
prove_temporal_by [InvProgress]
  set_option maxHeartbeats 50000000 in
    intro hFair
    simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
    intro n k hP
    have hWF := (hFair.1 n).2.1
    simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
    -- InvAck never becomes Inv again.
    have hstep : ∀ t, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n = INV_InvAck → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n ≠ INV_Inv := by
      intro t hAck
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvHome_inv] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvInvMsg] at c1
      have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvPending_iff] at c2
      clear hI
      have hn := hNext t
      simp only [Lentil.action_pred] at hn
      unfold NextStep at hn
      obtain ⟨label, hl⟩ := hn
      unfold NextTr at hl
      cases label
      case Store src d =>
        have h2 := Store.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src d th _ _ hl
        simp only [Store.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Remote src c =>
        have h2 := PI_Remote.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src c th _ _ hl
        simp only [PI_Remote.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_Get_Get =>
        have h2 := PI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_Get_Put =>
        have h2 := PI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_GetX_GetX =>
        have h2 := PI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_GetX_PutX =>
        have h2 := PI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Remote_PutX dst =>
        have h2 := PI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [PI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_PutX =>
        have h2 := PI_Local_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Remote_Replace src =>
        have h2 := PI_Remote_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [PI_Remote_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case PI_Local_Replace =>
        have h2 := PI_Local_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [PI_Local_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Nak dst =>
        have h2 := NI_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Nak_Clear =>
        have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Nak_Clear.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_Get_Nak src =>
        have h2 := NI_Local_Get_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_Get_Get src =>
        have h2 := NI_Local_Get_Get.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Get.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_Get_Put src =>
        have h2 := NI_Local_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Remote_Nak src dst =>
        have h2 := NI_Remote_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Remote_Get_Put src dst =>
        have h2 := NI_Remote_Get_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_Get_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_GetX_Nak src =>
        have h2 := NI_Local_GetX_Nak.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_Nak.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_GetX_GetX src =>
        have h2 := NI_Local_GetX_GetX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_GetX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_GetX_PutX src =>
        have h2 := NI_Local_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Local_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Remote_GetX_PutX src dst =>
        have h2 := NI_Remote_GetX_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst th _ _ hl
        simp only [NI_Remote_GetX_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_Put =>
        have h2 := NI_Local_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Local_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Remote_Put dst =>
        have h2 := NI_Remote_Put.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Remote_Put.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Local_PutXAcksDone =>
        have h2 := NI_Local_PutXAcksDone.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Local_PutXAcksDone.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Remote_PutX dst =>
        have h2 := NI_Remote_PutX.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Remote_PutX.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Inv dst =>
        have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst th _ _ hl
        simp only [NI_Inv.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_InvAck src =>
        have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_InvAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Wb =>
        have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_Wb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_FAck =>
        have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_FAck.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_ShWb =>
        have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [NI_ShWb.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case NI_Replace src =>
        have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ src th _ _ hl
        simp only [NI_Replace.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
      case stutter =>
        have h2 := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hl
        simp only [stutter.ext.tr] at h2
        simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
        simp only [funext_iff] at h2
        grind
    -- The fair group is enabled while the message is pending.
    have hen : ∀ t, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n ≠ INV_None →
        ∃ s', NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' ∨ NI_InvAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
      intro t hv
      have hI := hInv (t)
      have c0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvHome_inv] at c0
      have c1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvInvMsg] at c1
      have c2 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [InvPending_iff] at c2
      clear hI
      rw [exists_or]
      rcases invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n) with h | h | h
      · exact absurd h hv
      · left
        show Transition.enabled _ th _
        rw [NI_Inv.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
        simp only [NI_Inv.ext.enabled]
        grind
      · right
        show Transition.enabled _ th _
        rw [NI_InvAck.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
        simp only [NI_InvAck.ext.enabled]
        grind
    -- Effects of the fair group.
    have hInvEff : ∀ t, NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n = INV_InvAck := by
      intro t hd
      have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
      simp only [NI_Inv.ext.tr] at h2
      simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
      simp only [funext_iff] at h2
      grind
    have hInvPre : ∀ t, NI_Inv.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n = INV_Inv := by
      intro t hd
      have h2 := NI_Inv.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
      simp only [NI_Inv.ext.tr] at h2
      simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
      simp only [funext_iff] at h2
      grind
    have hAckEff : ∀ t, NI_InvAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t + 1)) : State χ).invMsgCmd n = INV_None := by
      intro t hd
      have h2 := NI_InvAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
      simp only [NI_InvAck.ext.tr] at h2
      simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
      simp only [funext_iff] at h2
      grind
    -- Main argument.
    by_contra hne
    simp only [not_exists] at hne
    have hne' : ∀ t, k ≤ t → (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + t)) : State χ).invMsgCmd n ≠ INV_None := by
      intro t ht
      have := hne (t - k)
      rwa [show i + k + (t - k) = i + t by omega] at this
    obtain ⟨d1, hd1⟩ := hWF k (fun d => by
      have := hen (k + d) (hne' (k + d) (by omega))
      simpa only [← Nat.add_assoc] using this)
    rcases hd1 with hd1 | hd1
    · have hpost := hInvEff (k + d1) (by simpa only [← Nat.add_assoc] using hd1)
      have hpersist : ∀ m, (χ_rep State.Label.invMsgCmd).get (getFrom (e (i + (k + d1 + 1 + m))) : State χ).invMsgCmd n = INV_InvAck := by
        intro m
        induction m with
        | zero => simpa only [Nat.add_zero, ← Nat.add_assoc] using hpost
        | succ m ih =>
          have h1 := hstep (k + d1 + 1 + m) (by simpa only [← Nat.add_assoc] using ih)
          have h2 := hne' (k + d1 + 1 + m + 1) (by omega)
          rcases invCmdT_EnumClass.complete ((χ_rep State.Label.invMsgCmd).get (getFrom (e (i + (k + d1 + 1 + (m + 1)))) : State χ).invMsgCmd n) with h | h | h
          · exact absurd (by simpa only [← Nat.add_assoc] using h) h2
          · exact absurd (by simpa only [← Nat.add_assoc] using h) h1
          · exact h
      obtain ⟨d2, hd2⟩ := hWF (k + d1 + 1) (fun d => by
        have := hen (k + d1 + 1 + d) (hne' _ (by omega))
        simpa only [← Nat.add_assoc] using this)
      rcases hd2 with hd2 | hd2
      · have h3 := hInvPre (k + d1 + 1 + d2) (by simpa only [← Nat.add_assoc] using hd2)
        have h4 := hpersist d2
        simp only [← Nat.add_assoc] at h3 h4
        rw [h4] at h3
        grind
      · have h3 := hAckEff (k + d1 + 1 + d2) (by simpa only [← Nat.add_assoc] using hd2)
        exact hne' (k + d1 + 1 + d2 + 1) (by omega) (by simpa only [← Nat.add_assoc] using h3)
    · have h3 := hAckEff (k + d1) (by simpa only [← Nat.add_assoc] using hd1)
      exact hne' (k + d1 + 1) (by omega) (by simpa only [← Nat.add_assoc] using h3)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [RpProgress]
  intro hFair
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
  intro n k hP
  have hWF := (hFair.1 n).2.2
  simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
  have hen : ∀ t, (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n ≠ RP_None → ∃ s', NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) s' := by
    intro t hv
    rcases rpCmdT_EnumClass.complete ((χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t)) : State χ).rpMsgCmd n) with h | h
    · exact absurd h hv
    · show Transition.enabled _ th _
      rw [NI_Replace.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n]
      simp only [NI_Replace.ext.enabled]
      grind
  have hEff0 : ∀ t, NI_Replace.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ n th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.rpMsgCmd).get (getFrom (e (i + t + 1)) : State χ).rpMsgCmd n = RP_None := by
    intro t hd
    have h2 := NI_Replace.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ n th _ _ hd
    simp only [NI_Replace.ext.tr] at h2
    simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
    simp only [funext_iff] at h2
    grind
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨d, hd⟩ := hWF k (fun d => by
    have := hen (k + d) (by simpa only [← Nat.add_assoc] using hne d)
    simpa only [← Nat.add_assoc] using this)
  exact hne (d + 1) (by simpa only [← Nat.add_assoc] using hEff0 (k + d) (by simpa only [← Nat.add_assoc] using hd))

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [WbProgress]
  intro hFair
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
  intro k hP
  have hWF := hFair.2.2.1
  simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
  have hen : ∀ t, (χ_rep State.Label.wbCmd).get (getFrom (e (i + t)) : State χ).wbCmd ≠ WB_None → ∃ s', NI_Wb.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
    intro t hv
    rcases wbCmdT_EnumClass.complete ((χ_rep State.Label.wbCmd).get (getFrom (e (i + t)) : State χ).wbCmd) with h | h
    · exact absurd h hv
    · show Transition.enabled _ th _
      rw [NI_Wb.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
      simp only [NI_Wb.ext.enabled]
      grind
  have hEff0 : ∀ t, NI_Wb.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.wbCmd).get (getFrom (e (i + t + 1)) : State χ).wbCmd = WB_None := by
    intro t hd
    have h2 := NI_Wb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
    simp only [NI_Wb.ext.tr] at h2
    simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
    simp only [funext_iff] at h2
    grind
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨d, hd⟩ := hWF k (fun d => by
    have := hen (k + d) (by simpa only [← Nat.add_assoc] using hne d)
    simpa only [← Nat.add_assoc] using this)
  exact hne (d + 1) (by simpa only [← Nat.add_assoc] using hEff0 (k + d) (by simpa only [← Nat.add_assoc] using hd))

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [ShWbProgress]
  intro hFair
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
  intro k hP
  have hWF := hFair.2.2.2
  simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
  have hen : ∀ t, (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t)) : State χ).shwbCmd ≠ SHWB_None → ∃ s', NI_FAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' ∨ NI_ShWb.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
    intro t hv
    rw [exists_or]
    rcases shwbCmdT_EnumClass.complete ((χ_rep State.Label.shwbCmd).get (getFrom (e (i + t)) : State χ).shwbCmd) with h | h | h
    · exact absurd h hv
    · right
      show Transition.enabled _ th _
      rw [NI_ShWb.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
      simp only [NI_ShWb.ext.enabled]
      grind
    · left
      show Transition.enabled _ th _
      rw [NI_FAck.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
      simp only [NI_FAck.ext.enabled]
      grind
  have hEff0 : ∀ t, NI_FAck.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t + 1)) : State χ).shwbCmd = SHWB_None := by
    intro t hd
    have h2 := NI_FAck.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
    simp only [NI_FAck.ext.tr] at h2
    simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
    simp only [funext_iff] at h2
    grind
  have hEff1 : ∀ t, NI_ShWb.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.shwbCmd).get (getFrom (e (i + t + 1)) : State χ).shwbCmd = SHWB_None := by
    intro t hd
    have h2 := NI_ShWb.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
    simp only [NI_ShWb.ext.tr] at h2
    simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
    simp only [funext_iff] at h2
    grind
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨d, hd⟩ := hWF k (fun d => by
    have := hen (k + d) (by simpa only [← Nat.add_assoc] using hne d)
    simpa only [← Nat.add_assoc] using this)
  rcases hd with hd | hd
  · exact hne (d + 1) (by simpa only [← Nat.add_assoc] using hEff0 (k + d) (by simpa only [← Nat.add_assoc] using hd))
  · exact hne (d + 1) (by simpa only [← Nat.add_assoc] using hEff1 (k + d) (by simpa only [← Nat.add_assoc] using hd))

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NakcProgress]
  intro hFair
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.state_pred, Lentil.tl_and, Lentil.tl_forall] at hFair ⊢
  intro k hP
  have hWF := hFair.2.1
  simp only [Lentil.weak_fairness, Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.enabled, Lentil.state_pred, Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or] at hWF
  have hen : ∀ t, (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t)) : State χ).nakcCmd ≠ NAKC_None → ∃ s', NI_Nak_Clear.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) s' := by
    intro t hv
    rcases nakcCmdT_EnumClass.complete ((χ_rep State.Label.nakcCmd).get (getFrom (e (i + t)) : State χ).nakcCmd) with h | h
    · exact absurd h hv
    · show Transition.enabled _ th _
      rw [NI_Nak_Clear.ext.enabled_derived_eq ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ]
      simp only [NI_Nak_Clear.ext.enabled]
      grind
  have hEff0 : ∀ t, NI_Nak_Clear.ext.tr ρ σ node data nodeCmd cacheMode uniCmdU invCmdT rpCmdT wbCmdT shwbCmdT nakcCmdT reqCmd χ th (e (i + t)) (e (i + t + 1)) → (χ_rep State.Label.nakcCmd).get (getFrom (e (i + t + 1)) : State χ).nakcCmd = NAKC_None := by
    intro t hd
    have h2 := NI_Nak_Clear.ext.tr_abstract _ _ _ _ _ _ _ _ _ _ _ _ _ _ th _ _ hd
    simp only [NI_Nak_Clear.ext.tr] at h2
    simp +instances only [nextSimp, substateSimp, State.mk.injEq] at h2
    simp only [funext_iff] at h2
    grind
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨d, hd⟩ := hWF k (fun d => by
    have := hen (k + d) (by simpa only [← Nat.add_assoc] using hne d)
    simpa only [← Nat.add_assoc] using this)
  exact hne (d + 1) (by simpa only [← Nat.add_assoc] using hEff0 (k + d) (by simpa only [← Nat.add_assoc] using hd))

end FlashProtocol
