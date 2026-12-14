---- MODULE BufferedHistory ----
EXTENDS BufferedSmt

VARIABLE prev
HistoryInit == Init /\ prev = vars
HistoryNext == Next /\ prev' = vars
HistoryVars == <<vars, prev>>
HistorySpec == HistoryInit /\ [][HistoryNext]_HistoryVars

Previous == INSTANCE BufferedSmt WITH
    dirty <- prev[1],
    length <- prev[2],
    curr <- prev[3],
    lo <- prev[4],
    buff <- prev[5],
    diskPos <- prev[6],
    file_content <- prev[7],
    file_pointer <- prev[8]

HistoryStateTypes == PortStateTypes /\ Previous!PortStateTypes /\ prev = <<prev[1], prev[2], prev[3], prev[4], prev[5], prev[6], prev[7], prev[8]>>

PairFlushBuffer ==
    /\ prev[1]
    /\ LET len == Min(prev[2] - prev[4], BuffSz) IN
        /\ IF len > 0
           THEN LET diskPosA == prev[4] IN
            /\ file_content = WriteToFile(prev[7], diskPosA, ArraySlice(prev[5], 0, len))
            /\ file_pointer = diskPosA + len
            /\ diskPos = prev[4] + len
           ELSE
            (diskPos = prev[6] /\ file_pointer = prev[8] /\ file_content = prev[7])
        /\ dirty = FALSE
    /\ (length = prev[2] /\ curr = prev[3] /\ lo = prev[4] /\ buff = prev[5])

PairFillBuffer ==
    LET diskPosA == lo IN
    /\ buff = MkArray(BuffSz, [i \in 0..BuffSz |->
            LET fileOffset == diskPosA + i IN
            IF fileOffset < ArrayLen(prev[7])
            THEN ArrayGet(prev[7], fileOffset)
            ELSE ArbitrarySymbol])
    /\ file_pointer = Min(diskPosA + BuffSz, ArrayLen(prev[7]))
    /\ diskPos = Min(diskPosA + BuffSz, ArrayLen(prev[7]))

PairSeek(pos) ==
    /\ curr = pos
    /\ IF pos < prev[4] \/ pos >= (prev[4] + BuffSz) THEN
        /\ ~prev[1]
        /\ lo = (pos \div BuffSz) * BuffSz
        /\ PairFillBuffer
       ELSE
        (lo = prev[4] /\ diskPos = prev[6] /\ file_pointer = prev[8] /\ buff = prev[5])
    /\ (dirty = prev[1] /\ length = prev[2] /\ file_content = prev[7])

PairWrite1(byte) ==
    /\ prev[3] + 1 <= MaxOffset
    /\ Previous!Inv2
    /\ buff = ArraySet(prev[5], prev[3] - prev[4], byte)
    /\ curr = prev[3] + 1
    /\ dirty = TRUE
    /\ length = Max(prev[2], curr)
    /\ (lo = prev[4] /\ diskPos = prev[6] /\ file_pointer = prev[8] /\ file_content = prev[7])

PairRead1(byte) ==
    /\ Previous!Inv2
    /\ prev[3] < prev[2]
    /\ byte = ArrayGet(prev[5], prev[3] - prev[4])
    /\ curr = prev[3] + 1
    /\ (lo = prev[4] /\ diskPos = prev[6] /\ buff = prev[5] /\ file_pointer = prev[8] /\ dirty = prev[1] /\ file_content = prev[7] /\ length = prev[2])

PairWriteAtMost(data) ==
    LET
        numWriteableWithoutSeeking == Min(ArrayLen(data), prev[4] + BuffSz - prev[3])
        buffOff == prev[3] - prev[4]
    IN
    /\ Previous!Inv2
    /\ prev[3] + numWriteableWithoutSeeking <= MaxOffset
    /\ buff = ArrayConcat(ArrayConcat(
            ArraySlice(prev[5], 0, buffOff),
            ArraySlice(data, 0, numWriteableWithoutSeeking)),
            ArraySlice(prev[5], buffOff + numWriteableWithoutSeeking, ArrayLen(prev[5])))
    /\ dirty = TRUE
    /\ curr = prev[3] + numWriteableWithoutSeeking
    /\ length = Max(prev[2], curr)
    /\ (lo = prev[4] /\ diskPos = prev[6] /\ file_content = prev[7] /\ file_pointer = prev[8])

PairRead(data) ==
    LET numReadableWithoutSeeking == Min(prev[4] + BuffSz, prev[2]) - prev[3] IN
    /\ Previous!Inv2
    /\ numReadableWithoutSeeking >= 0
    /\ LET
            numToRead == Min(ArrayLen(data), numReadableWithoutSeeking)
            buffOff == prev[3] - prev[4]
       IN
        /\ data = ArraySlice(prev[5], buffOff, buffOff + numToRead)
        /\ curr = prev[3] + numToRead
    /\ (buff = prev[5] /\ dirty = prev[1] /\ diskPos = prev[6] /\ file_content = prev[7] /\ file_pointer = prev[8] /\ length = prev[2] /\ lo = prev[4])

ProjectedSeek(new_offset) ==
    /\ new_offset \in Offset
    /\ curr = new_offset
    /\ (LogicalFileContent = Previous!LogicalFileContent)

ProjectedWrite(data) ==
    /\ prev[3] + ArrayLen(data) <= MaxOffset
    /\ LogicalFileContent = WriteToFile(Previous!LogicalFileContent, prev[3], data)
    /\ curr = prev[3] + ArrayLen(data)

ProjectedRead(output) ==
    /\ output = ArraySlice(Previous!LogicalFileContent, prev[3], Min(prev[3] + ArrayLen(output), ArrayLen(Previous!LogicalFileContent)))
    /\ curr = prev[3] + ArrayLen(output)
    /\ (LogicalFileContent = Previous!LogicalFileContent)

HistoryFlushBufferCorrect == prev = vars \/ (PairFlushBuffer => <<curr, LogicalFileContent>> = <<prev[3], Previous!LogicalFileContent>>)
HistorySeekCorrect == prev = vars \/ (\A offset \in Offset: PairSeek(offset) => ProjectedSeek(offset))
HistorySeekEstablishesInv2 == prev = vars \/ (\A offset \in Offset: PairSeek(offset) => Inv2)
HistoryWrite1Correct == prev = vars \/ (\A symbol \in SymbolOrArbitrary: PairWrite1(symbol) => ProjectedWrite(SeqToArray(<<symbol>>)))
HistoryRead1Correct == prev = vars \/ (\A symbol \in SymbolOrArbitrary: PairRead1(symbol) => ProjectedRead(SeqToArray(<<symbol>>)))
HistoryWriteAtMostCorrect == prev = vars \/ (\A len \in 1..MaxOffset: \A data \in Array(SymbolOrArbitrary, len): PairWriteAtMost(data) => \E written \in 1..len: ProjectedWrite(ArraySlice(data, 0, written)))
HistoryReadCorrect == prev = vars \/ (\A len \in 1..MaxOffset: \A data \in Array(SymbolOrArbitrary, len): PairRead(data) => ProjectedRead(data))
====
