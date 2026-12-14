CONSTANTS InVeilIndexLimit, InVeilGenerationLimit, InVeilChannelCapacity

InVeilIndices == 0..InVeilIndexLimit

InVeilInit ==
  /\ sender_array = [i \in InVeilIndices |-> Bot]
  /\ receiver_array = [i \in InVeilIndices |-> Bot]
  /\ sender_i = 0
  /\ sender_gen_i = 0
  /\ receiver_i = 0
  /\ sender_bit = FALSE
  /\ receiver_bit = FALSE
  /\ data_chan = <<>>
  /\ ack_chan = <<>>

InVeil_ReceiverValuesFromSender ==
  \A i \in InVeilIndices :
    receiver_array[i] # Bot => receiver_array[i] = sender_array[i]

InVeilSendData == Len(data_chan) < InVeilChannelCapacity /\ SenderSendData
InVeilSendAck == Len(ack_chan) < InVeilChannelCapacity /\ ReceiverSendAck

InVeilNext ==
  \/ \E v \in DataValue : sender_gen_i < InVeilGenerationLimit /\ GenerateData(v)
  \/ InVeilSendData
  \/ SenderReceiveAck
  \/ ReceiverReceiveData
  \/ InVeilSendAck
  \/ \E i \in 1..Len(data_chan) : DataMsgDrop(i)
  \/ \E i \in 1..Len(ack_chan) : AckMsgDrop(i)

InVeilSafety == InVeilInit /\ [][InVeilNext]_vars

InVeilSpec ==
  /\ InVeilSafety
  /\ WF_vars(InVeilSendData)
  /\ WF_vars(InVeilSendAck)
  /\ SF_vars(ReceiverReceiveData)
  /\ SF_vars(SenderReceiveAck)

InVeilDataDelivery ==
  \A i \in InVeilIndices :
    (sender_array[i] # Bot) ~> (receiver_array[i] # Bot)
