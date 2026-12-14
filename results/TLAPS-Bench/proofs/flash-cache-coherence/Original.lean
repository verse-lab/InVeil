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
import VeilChain
import ShrinkVCPremises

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

-- Inductive invariant for FlashProtocol (FLASH cache coherence, FlashWithMutex).
-- Every clause below was first checked against all reachable states of the
-- 3-node / 2-data instances (both undefNode = Home and undefNode ≠ Home) with an
-- explicit-state simulator.
--
-- Structure (components):
--   uni  : representation of the per-node unicast message slot and processor command
--   data : data values (TypeOK pieces, CacheDataProp / MemDataProp pieces)
--   tok  : the exclusive-ownership token (E line, PutX, Wb, ShWb, Put to Home) is unique
--   dir  : directory representation (head pointer, sharer set, Local/Dirty)
--   pend : the single pending directory transaction (forward, NakC, ShWb/FAck, Put(X) to Home, collecting)
--   coll : invalidation collection
--   shr  : every shared copy (or unmarked Put) is tracked by the directory

-- ===================== uni: message slot representation =====================
-- components: uni
invariant [uni_not_undef] ∀ n, uniCmd n ≠ UNI_Undef
-- A node has a uni message exactly while its processor waits for a request.
-- components: uni
invariant [uni_none_iff_proc_none] ∀ n, (uniCmd n = UNI_None ↔ procCmd n = NODE_None)
-- components: uni
invariant [uni_get_proc] ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_Put) → procCmd n = NODE_Get
-- NI_Remote_PutX requires procCmd = GetX: a PutX always answers a GetX.
-- components: uni
invariant [uni_getx_proc] ∀ n, (uniCmd n = UNI_GetX ∨ uniCmd n = UNI_PutX) → procCmd n = NODE_GetX
-- Forwarding copies dirHeadPtrDef into uniProcDef; it is always defined.
-- components: uni
invariant [uni_def_iff] ∀ n, (uniCmd n ≠ UNI_None ↔ uniProcDef n)
-- components: uni
invariant [uni_proc_not_self] ∀ n, uniCmd n ≠ UNI_None → uniProc n ≠ n
-- components: uni
invariant [invMarked_get] ∀ n, invMarked n → procCmd n = NODE_Get
-- PI_Remote requires CACHE_I; only the reply changes the line of a waiting node.
-- components: uni
invariant [remote_pending_cache_I] ∀ n, n ≠ Home → procCmd n ≠ NODE_None → cacheState n = CACHE_I
-- components: uni, dir
invariant [home_pending_cache_I] procCmd Home ≠ NODE_None → cacheState Home = CACHE_I
-- Home's own requests are always forwarded to the (remote) owner.
-- components: uni, dir
invariant [home_req_forwarded] (uniCmd Home = UNI_Get ∨ uniCmd Home = UNI_GetX) → uniProc Home ≠ Home

-- ===================== data =====================
-- components: data
invariant [mem_isData] isData memData
-- components: data
invariant [curr_isData] isData currData
-- components: data
invariant [prev_isData] isData prevData
-- components: data
invariant [cache_I_undef] ∀ n, cacheState n = CACHE_I → cacheData n = Undef
-- components: data
invariant [cache_nonI_isData] ∀ n, cacheState n ≠ CACHE_I → isData (cacheData n)
-- components: data, uni
invariant [uni_data_undef] ∀ n, (uniCmd n ≠ UNI_Put ∧ uniCmd n ≠ UNI_PutX) → uniData n = Undef
-- components: data, uni
invariant [uni_data_isData] ∀ n, (uniCmd n = UNI_Put ∨ uniCmd n = UNI_PutX) → isData (uniData n)
-- components: data
invariant [wb_data_undef] wbCmd = WB_None → wbData = Undef
-- The write-back carries the owner's (current) data.
-- components: data, tok
invariant [wb_data_curr] wbCmd = WB_Wb → wbData = currData
-- components: data
invariant [shwb_data_undef] shwbCmd ≠ SHWB_ShWb → shwbData = Undef
-- components: data, tok
invariant [shwb_data_curr] shwbCmd = SHWB_ShWb → shwbData = currData
-- components: dir
invariant [shrset_def] ¬ dirShrSetUndef
-- components: dir
invariant [invset_def] ¬ dirInvSetUndef
-- components: pend
invariant [fwd_cmd_type] fwdCmd = UNI_None ∨ fwdCmd = UNI_Get ∨ fwdCmd = UNI_GetX

derive [TypeOK] from [mem_isData, curr_isData, prev_isData, cache_I_undef, cache_nonI_isData, uni_data_undef, uni_data_isData, wb_data_undef, wb_data_curr, shwb_data_undef, shwb_data_curr, shrset_def, invset_def, uni_not_undef, fwd_cmd_type]

-- CacheDataProp, split.
-- components: data, tok
invariant [cdp_E] ∀ n, cacheState n = CACHE_E → cacheData n = currData
-- components: data, coll
invariant [cdp_S_coll] ∀ n, cacheState n = CACHE_S → collecting → cacheData n = prevData
-- components: data, shr, coll
invariant [cdp_S_ncoll] ∀ n, cacheState n = CACHE_S → ¬ collecting → cacheData n = currData

derive [CacheDataProp] from [cdp_E, cdp_S_coll, cdp_S_ncoll]

-- A PutX carries the current data (no E line exists while it is in flight).
-- components: data, tok
invariant [putx_data_curr] ∀ n, uniCmd n = UNI_PutX → uniData n = currData
-- An unmarked Put carries the data its receiver must hold as a sharer.
-- components: data, shr, coll
invariant [put_data_ncoll] ∀ n, uniCmd n = UNI_Put → ¬ invMarked n → ¬ collecting → uniData n = currData
-- components: data, coll
invariant [put_data_coll] ∀ n, uniCmd n = UNI_Put → ¬ invMarked n → collecting → uniData n = prevData
-- A Put to Home (forwarded Get) carries the owner's data; NI_Local_Put writes it to memory.
-- components: data, tok
invariant [putH_data_curr] uniCmd Home = UNI_Put → uniData Home = currData

-- ===================== tok: exclusive ownership token =====================
-- components: tok
invariant [E_dirty] ∀ n, cacheState n = CACHE_E → dirDirty
-- components: tok
invariant [E_no_wb] ∀ n, cacheState n = CACHE_E → wbCmd ≠ WB_Wb
-- components: tok
invariant [E_no_shwb] ∀ n, cacheState n = CACHE_E → shwbCmd ≠ SHWB_ShWb
-- components: tok
invariant [E_unique] ∀ n m, cacheState n = CACHE_E → cacheState m = CACHE_E → n = m
-- components: tok
invariant [E_no_putH] ∀ n, cacheState n = CACHE_E → uniCmd Home ≠ UNI_Put
-- components: tok
invariant [E_no_putx] ∀ n m, cacheState n = CACHE_E → uniCmd m ≠ UNI_PutX

derive [Lemma_1] from [E_dirty, E_no_wb, E_no_shwb, E_unique, E_no_putH, E_no_putx]

-- components: tok
invariant [putx_dirty] ∀ n, uniCmd n = UNI_PutX → dirDirty
-- components: tok
invariant [putx_unique] ∀ n m, uniCmd n = UNI_PutX → uniCmd m = UNI_PutX → n = m
-- components: tok
invariant [putx_no_wb] ∀ n, uniCmd n = UNI_PutX → wbCmd ≠ WB_Wb
-- components: tok
invariant [putx_no_shwb] ∀ n, uniCmd n = UNI_PutX → shwbCmd ≠ SHWB_ShWb
-- components: tok
invariant [putx_no_putH] ∀ n, uniCmd n = UNI_PutX → uniCmd Home ≠ UNI_Put
-- components: tok
invariant [wb_dirty] wbCmd = WB_Wb → dirDirty
-- components: tok
invariant [wb_no_shwb] wbCmd = WB_Wb → shwbCmd ≠ SHWB_ShWb
-- components: tok
invariant [wb_no_putH] wbCmd = WB_Wb → uniCmd Home ≠ UNI_Put
-- components: tok
invariant [shwb_dirty] shwbCmd = SHWB_ShWb → dirDirty
-- components: tok
invariant [shwb_no_putH] shwbCmd = SHWB_ShWb → uniCmd Home ≠ UNI_Put
-- components: tok
invariant [putH_dirty] uniCmd Home = UNI_Put → dirDirty

-- ===================== dir: directory representation =====================
-- components: dir
invariant [headvld_def] dirHeadVld → dirHeadPtrDef
-- NI_FAck sets the pointer only while Dirty, when the head is valid.
-- components: dir
invariant [headdef_vld] dirHeadPtrDef → dirHeadVld
-- components: dir
invariant [headptr_not_home] dirHeadPtrDef → dirHeadPtr ≠ Home
-- components: dir
invariant [shrset_vld] ∀ n, dirShrSet n → dirShrVld
-- components: dir
invariant [shrset_not_home] ¬ dirShrSet Home
-- components: dir, coll
invariant [invset_not_home] ¬ dirInvSet Home
-- components: dir
invariant [shrvld_headvld] dirShrVld → dirHeadVld
-- components: dir
invariant [dirty_not_shrvld] dirDirty → ¬ dirShrVld
-- Dirty and Local: Home holds the exclusive copy.
-- components: dir, tok
invariant [dirty_local_home_E] dirDirty → dirLocal → cacheState Home = CACHE_E
-- components: dir
invariant [home_nonI_local] cacheState Home ≠ CACHE_I → dirLocal
-- Dirty and remote: the head pointer names the owner, so forwarding has a defined target.
-- components: dir
invariant [dirty_nonlocal_headvld] dirDirty → ¬ dirLocal → dirHeadVld

-- ===================== pend: the pending transaction =====================
-- components: pend
invariant [pending_srcdef] dirPending → pendReqSrcDef
-- components: pend
invariant [nakc_pending] nakcCmd = NAKC_Nakc → dirPending
-- components: pend
invariant [shwb_pending] shwbCmd ≠ SHWB_None → dirPending
-- components: pend, coll
invariant [coll_pending] collecting → dirPending
-- components: pend
invariant [fwd_pending] fwdCmd ≠ UNI_None → dirPending
-- components: pend
invariant [putH_pending] uniCmd Home = UNI_Put → dirPending
-- components: pend
invariant [putxH_pending] uniCmd Home = UNI_PutX → dirPending
-- components: pend
invariant [pending_some] dirPending → (nakcCmd = NAKC_Nakc ∨ shwbCmd ≠ SHWB_None ∨ collecting ∨ fwdCmd ≠ UNI_None ∨ uniCmd Home = UNI_Put ∨ uniCmd Home = UNI_PutX)
-- At most one stage of the pending transaction is in flight.
-- components: pend
invariant [nakc_excl] nakcCmd = NAKC_Nakc → (shwbCmd = SHWB_None ∧ ¬ collecting ∧ fwdCmd = UNI_None ∧ uniCmd Home ≠ UNI_Put ∧ uniCmd Home ≠ UNI_PutX)
-- components: pend
invariant [shwb_excl] shwbCmd ≠ SHWB_None → (¬ collecting ∧ fwdCmd = UNI_None ∧ uniCmd Home ≠ UNI_Put ∧ uniCmd Home ≠ UNI_PutX)
-- components: pend, coll
invariant [coll_excl] collecting → (fwdCmd = UNI_None ∧ uniCmd Home ≠ UNI_Put ∧ uniCmd Home ≠ UNI_PutX)
-- components: pend
invariant [fwd_excl] fwdCmd ≠ UNI_None → (uniCmd Home ≠ UNI_Put ∧ uniCmd Home ≠ UNI_PutX)
-- A forwarded request (Get/GetX not addressed to Home) is the pending transaction.
-- components: pend
invariant [fwd_req_pending] ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProc n ≠ Home → dirPending
-- components: pend
invariant [fwd_req_nonlocal] ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProc n ≠ Home → ¬ dirLocal
-- components: pend
invariant [fwd_req_src] ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProc n ≠ Home → (pendReqSrcDef ∧ pendReqSrc = n)
-- components: pend
invariant [fwd_req_cmd] ∀ n, (uniCmd n = UNI_Get ∨ uniCmd n = UNI_GetX) → uniProc n ≠ Home → fwdCmd = uniCmd n
-- components: pend
invariant [fwd_cmd_req] fwdCmd ≠ UNI_None → (pendReqSrcDef ∧ (uniCmd pendReqSrc = UNI_Get ∨ uniCmd pendReqSrc = UNI_GetX) ∧ uniProc pendReqSrc ≠ Home)

derive [Lemma_2] from [fwd_req_pending, fwd_req_nonlocal, fwd_req_src, fwd_req_cmd]
derive [Lemma_3] from [fwd_req_pending, fwd_req_nonlocal, fwd_req_src, fwd_req_cmd]

-- components: pend
invariant [shwb_proc] shwbCmd ≠ SHWB_None → (shwbProcDef ∧ shwbProc ≠ Home ∧ pendReqSrcDef ∧ pendReqSrc = shwbProc)
-- components: pend, dir
invariant [shwb_not_local] shwbCmd ≠ SHWB_None → ¬ dirLocal

-- ===================== coll: invalidation collection =====================
-- components: coll
invariant [inv_not_home] invMsgCmd Home = INV_None
-- components: coll
invariant [inv_coll] ∀ n, invMsgCmd n ≠ INV_None → collecting
-- components: coll
invariant [inv_invset] ∀ n, invMsgCmd n ≠ INV_None → dirInvSet n
-- components: coll
invariant [coll_invset_inv] ∀ n, collecting → dirInvSet n → invMsgCmd n ≠ INV_None
-- While collecting, a shared copy is one still to be invalidated.
-- components: coll, shr
invariant [coll_S_inv] ∀ n, collecting → cacheState n = CACHE_S → invMsgCmd n = INV_Inv
-- components: coll, shr
invariant [coll_put_inv] ∀ n, collecting → uniCmd n = UNI_Put → (invMsgCmd n = INV_Inv ∨ invMarked n)
-- components: coll, dir
invariant [coll_not_shrvld] collecting → ¬ dirShrVld
-- components: coll, tok
invariant [putx_coll] ∀ n, uniCmd n = UNI_PutX → collecting → (uniProc n = Home ∧ pendReqSrcDef ∧ pendReqSrc = n)
-- Liveness helper (DirProgress): an active collection still has a node to hear from, so the
-- last InvAck is always ahead. The invalidation set is non-empty when collection starts
-- (the head, or a sharer other than the requester, is in it).
-- components: coll, dir
invariant [coll_nonempty] collecting → ∃ n, dirInvSet n

derive [Lemma_4] from [inv_coll, coll_pending, nakc_excl, shwb_excl, coll_excl, fwd_req_cmd, uni_def_iff, putx_coll]

-- ===================== shr: sharer tracking =====================
-- Outside collection, a remote shared copy is recorded in the directory (sharer set or
-- head pointer), or is the requester of an in-flight ShWb.
-- components: shr, dir
invariant [S_tracked] ∀ n, n ≠ Home → cacheState n = CACHE_S → ¬ collecting →
  ((dirShrVld ∧ dirShrSet n) ∨ (dirHeadVld ∧ dirHeadPtrDef ∧ dirHeadPtr = n) ∨ (shwbCmd = SHWB_ShWb ∧ shwbProc = n))
-- components: shr, dir
invariant [put_tracked] ∀ n, n ≠ Home → uniCmd n = UNI_Put → ¬ invMarked n → ¬ collecting →
  ((dirShrVld ∧ dirShrSet n) ∨ (dirHeadVld ∧ dirHeadPtrDef ∧ dirHeadPtr = n) ∨ (shwbCmd = SHWB_ShWb ∧ shwbProc = n))
-- An old Replace can only be pending at a shared node that is the head (it got the line as owner).
-- components: shr, dir
invariant [rp_S_head] ∀ n, rpMsgCmd n = RP_Replace → cacheState n = CACHE_S → ¬ collecting → (dirHeadPtrDef ∧ dirHeadPtr = n)
-- components: shr
invariant [put_no_rp] ∀ n, uniCmd n = UNI_Put → rpMsgCmd n = RP_None
-- CTI (NI_Remote_Get_Put / put_no_rp): forwarded Get whose requester still has a Replace
-- pending. NI_Local_Get_Get requires no Replace, and none starts while the request waits.
-- components: shr, pend
invariant [fwd_get_no_rp] ∀ n, uniCmd n = UNI_Get → uniProc n ≠ Home → rpMsgCmd n = RP_None
-- components: shr
invariant [rp_not_home] rpMsgCmd Home = RP_None
-- No shared copy coexists with an exclusive token outside collection.
-- components: shr, tok
invariant [E_not_S] ∀ n m, cacheState n = CACHE_E → cacheState m = CACHE_S → collecting
-- components: shr, tok
invariant [E_put_marked] ∀ n m, cacheState n = CACHE_E → uniCmd m = UNI_Put → ¬ collecting → invMarked m
-- components: shr, tok
invariant [putx_put_marked] ∀ n m, uniCmd n = UNI_PutX → uniCmd m = UNI_Put → ¬ collecting → invMarked m
-- components: shr, tok
invariant [putx_no_S] ∀ n m, uniCmd n = UNI_PutX → cacheState m = CACHE_S → collecting
-- components: shr, tok
invariant [wb_no_S] ∀ m, wbCmd = WB_Wb → cacheState m = CACHE_S → collecting
-- components: shr, tok
invariant [wb_put_marked] ∀ m, wbCmd = WB_Wb → uniCmd m = UNI_Put → ¬ collecting → invMarked m
-- components: shr, tok
invariant [fack_no_S] ∀ m, shwbCmd = SHWB_FAck → cacheState m ≠ CACHE_S
-- components: shr, tok
invariant [fack_put_marked] ∀ m, shwbCmd = SHWB_FAck → uniCmd m = UNI_Put → invMarked m
-- An FAck's requester holds the token (PutX, E or a Wb), or it was written back.
-- components: shr, tok
invariant [fack_token] shwbCmd = SHWB_FAck → (uniCmd shwbProc = UNI_PutX ∨ cacheState shwbProc = CACHE_E ∨ wbCmd = WB_Wb ∨ ¬ dirDirty)
-- A remote exclusive owner is the head, or the FAck naming it is in flight.
-- components: shr, tok, dir
invariant [remote_E_head] ∀ n, n ≠ Home → cacheState n = CACHE_E → ((dirHeadPtrDef ∧ dirHeadPtr = n) ∨ (shwbCmd = SHWB_FAck ∧ shwbProc = n))
-- components: shr, tok, dir
invariant [putx_head] ∀ n, n ≠ Home → uniCmd n = UNI_PutX → ((dirHeadPtrDef ∧ dirHeadPtr = n) ∨ (shwbCmd = SHWB_FAck ∧ shwbProc = n))
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module InvRankLemmas
section
noncomputable def invRank {node : Type} (numNodes : ℤ) (nodeIdx : node → ℤ) (s : node → Bool) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun i => ∃ n, nodeIdx n = (i : ℤ) ∧ s n = true)
    (fun _ => Classical.propDecidable _) (Finset.range numNodes.toNat))

theorem invRank_mem_aux {node : Type} (numNodes : ℤ) (nodeIdx : node → ℤ) (s : node → Bool) (i : ℕ) :
    i ∈ (@Finset.filter ℕ (fun i => ∃ n, nodeIdx n = (i : ℤ) ∧ s n = true)
      (fun _ => Classical.propDecidable _) (Finset.range numNodes.toNat)) ↔
    (i < numNodes.toNat ∧ ∃ n, nodeIdx n = (i : ℤ) ∧ s n = true) := by
  rw [@Finset.mem_filter ℕ (fun i => ∃ n, nodeIdx n = (i : ℤ) ∧ s n = true)
      (fun _ => Classical.propDecidable _) (Finset.range numNodes.toNat) i, Finset.mem_range]

theorem invRank_congr {node : Type} (numNodes : ℤ) (nodeIdx : node → ℤ) (s s' : node → Bool)
    (h : ∀ x, s x = s' x) : invRank numNodes nodeIdx s' = invRank numNodes nodeIdx s := by
  have : s = s' := funext h
  subst this
  rfl

theorem invRank_lt_of_sub {node : Type} (numNodes : ℤ) (nodeIdx : node → ℤ)
    (hrange : ∀ n, 0 ≤ nodeIdx n ∧ nodeIdx n < numNodes)
    (hinj : ∀ n1 n2, nodeIdx n1 = nodeIdx n2 → n1 = n2)
    (s s' : node → Bool) (src : node) (hsrc : s src = true) (hs'src : s' src = false)
    (hsub : ∀ x, s' x = true → s x = true) :
    invRank numNodes nodeIdx s' < invRank numNodes nodeIdx s := by
  unfold invRank
  apply Finset.card_lt_card
  have hnn := (hrange src).1
  have hlt := (hrange src).2
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(nodeIdx src).toNat, ?_, ?_⟩
    · rw [invRank_mem_aux]
      refine ⟨by omega, src, by omega, hsrc⟩
    · rw [invRank_mem_aux]
      rintro ⟨_, n, hn, hsn⟩
      have : n = src := hinj _ _ (by omega)
      subst this
      rw [hs'src] at hsn
      exact absurd hsn (by simp)
  · intro i hi
    rw [invRank_mem_aux] at hi ⊢
    obtain ⟨h1, n, hn, hsn⟩ := hi
    exact ⟨h1, n, hn, hsub n hsn⟩

theorem invRank_lt {node : Type} [DecidableEq node] (numNodes : ℤ) (nodeIdx : node → ℤ)
    (hrange : ∀ n, 0 ≤ nodeIdx n ∧ nodeIdx n < numNodes)
    (hinj : ∀ n1 n2, nodeIdx n1 = nodeIdx n2 → n1 = n2)
    (s s' : node → Bool) (src : node) (hsrc : s src = true)
    (h : ∀ x, (if src = x then false else s x) = s' x) :
    invRank numNodes nodeIdx s' < invRank numNodes nodeIdx s := by
  apply invRank_lt_of_sub numNodes nodeIdx hrange hinj s s' src hsrc
  · have := h src
    simpa using this.symm
  · intro x hx
    have := h x
    by_cases hx' : src = x
    · rw [if_pos hx'] at this
      rw [← this] at hx
      exact absurd hx (by simp)
    · rw [if_neg hx'] at this
      rw [this]
      exact hx
end

#shrink_vc_premises "results/TLAPS-Bench/proofs/flash-cache-coherence/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end FlashProtocol
