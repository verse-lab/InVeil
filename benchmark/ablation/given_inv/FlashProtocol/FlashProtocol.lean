import VeilRefinement.Frontend

/-! Revised translation of `FlashWithMutex.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/
veil module FlashProtocol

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end FlashProtocol
