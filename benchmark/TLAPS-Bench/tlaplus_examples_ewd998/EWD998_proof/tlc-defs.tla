RefinementDepth == TLCGet("level") <= 7
DetectorSafetySpec == TD!Init /\ [][TD!Next]_<<active, pending, terminationDetected>>
