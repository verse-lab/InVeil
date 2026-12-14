-- The process IDs and program-counter labels are fixed by the source.
theorem executableAssumptions :
    Assumptions (ρ := Theory proc_IndT pcT_IndT rankT_IndT)
      proc_IndT pcT_IndT rankT_IndT {} := by
  trivial
