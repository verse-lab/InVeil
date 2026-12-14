-- The source instance drops cache and channel data while retaining the control fields.
refinement_map Refinement {
  sorts node := node
  theory_map th => { ptrNone := th.ptrNone, inNode := th.inNode }
  state_map c => {
    cache := fun n => if c.cacheModeOf n = GermanDataConcrete.cacheMode_EnumClass.I then GermanControlConcrete.controlCacheMode_EnumClass.I else if c.cacheModeOf n = GermanDataConcrete.cacheMode_EnumClass.S then GermanControlConcrete.controlCacheMode_EnumClass.S else GermanControlConcrete.controlCacheMode_EnumClass.E
    chan1 := fun n => if c.chan1Cmd n = GermanDataConcrete.requestMsg_EnumClass.EmptyReq then GermanControlConcrete.controlRequestMsg_EnumClass.EmptyReq else if c.chan1Cmd n = GermanDataConcrete.requestMsg_EnumClass.ReqS then GermanControlConcrete.controlRequestMsg_EnumClass.ReqS else GermanControlConcrete.controlRequestMsg_EnumClass.ReqE
    chan2 := fun n => if c.chan2Cmd n = GermanDataConcrete.responseMsg_EnumClass.EmptyResp then GermanControlConcrete.controlResponseMsg_EnumClass.EmptyResp else if c.chan2Cmd n = GermanDataConcrete.responseMsg_EnumClass.Invalidate then GermanControlConcrete.controlResponseMsg_EnumClass.Invalidate else if c.chan2Cmd n = GermanDataConcrete.responseMsg_EnumClass.GntS then GermanControlConcrete.controlResponseMsg_EnumClass.GntS else GermanControlConcrete.controlResponseMsg_EnumClass.GntE
    chan3 := fun n => if c.chan3Cmd n = GermanDataConcrete.ackMsg_EnumClass.EmptyAck then GermanControlConcrete.controlAckMsg_EnumClass.EmptyAck else GermanControlConcrete.controlAckMsg_EnumClass.InvAck
    curCmd := if c.curCmd = GermanDataConcrete.requestMsg_EnumClass.EmptyReq then GermanControlConcrete.controlRequestMsg_EnumClass.EmptyReq else if c.curCmd = GermanDataConcrete.requestMsg_EnumClass.ReqS then GermanControlConcrete.controlRequestMsg_EnumClass.ReqS else GermanControlConcrete.controlRequestMsg_EnumClass.ReqE
    invSet := c.invSet
    shrSet := c.shrSet
    exGntd := c.exGntd
    curPtr := c.curPtr
    ptrValid := c.ptrValid
  }
}
