-- Both carriers are enums declared by the protocol. There are no theory bindings.
theorem executableAssumptions :
    Assumptions (ρ := Theory proc_IndT pcT_IndT) proc_IndT pcT_IndT {} := by
  trivial
