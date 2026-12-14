# SlateDB WAL

| Model | What changes | Proof |
| --- | --- | --- |
| [Original](Original.lean) | Start from the write-ahead log protocol and its four safety properties. | [Original actions cannot throw](Safety.lean#L16) |
| [V2](V2.lean) | Track the latest manifest and WAL entry as ghost state. | [Ghost extension](Steps/GhostLastV2.lean) and [coupling invariant](Steps/LastCoupling2.lean) |
| [V3](V3.lean) | Read the tracked values directly. | [Simulation](Steps/ReadLast.lean) and [safety transfer](Safety.lean) |

The proof uses v0 → v2 → v3. Version numbers identify models, so an adjacent pair of models need not have consecutive numbers.

## Follow one proof

[The predecessor lemma](Steps/LastCoupling2.lean#L43) says that whenever a
manifest key exists below a bound, the protocol picks an existing key below
that bound. A deletion can remove the previous choice. The proof starts from
any surviving key below the bound and looks for a larger one. Each improvement
reduces the gap to the bound, so the search terminates.

The [deletion](Steps/LastCoupling2.lean#L303), [epoch claim](Steps/LastCoupling2.lean#L614) and [snapshot commit](Steps/LastCoupling2.lean#L921) proofs use this lemma. In each case the lemma applies
to the updated map. The number in each proof name selects an execution path
through that action.

[HeadCorrect](V3.lean#L1383) proves the full invariant for reachable v3 states.
[SlateDBSafety](Safety.lean#L56) uses it to recover the four safety properties
of the original protocol. [The final step](Safety.lean#L75) uses these properties
to prove that none of the 22 original actions can throw.


## Find a coupling theorem

| Action and path | Property |
| --- | --- |
| [DeleteManifest · path0](Steps/LastCoupling2.lean#L73) | [cpl_preceding](Steps/LastCoupling2.lean#L302) |
| [ClaimEpoch · path1](Steps/LastCoupling2.lean#L310) | [cpl_preceding](Steps/LastCoupling2.lean#L580) |
| [CommitSnapshot · path1](Steps/LastCoupling2.lean#L621) | [cpl_preceding](Steps/LastCoupling2.lean#L893) |
| [initializer · path0](Steps/LastCoupling2.lean#L930) | [cpl_lastM](Steps/LastCoupling2.lean#L1018) |
| [DeleteManifest · path0](Steps/LastCoupling2.lean#L1031) | [cpl_lastM](Steps/LastCoupling2.lean#L1205) |
| [ClaimEpoch · path1](Steps/LastCoupling2.lean#L1217) | [cpl_lastM](Steps/LastCoupling2.lean#L1457) |
| [CommitSnapshot · path1](Steps/LastCoupling2.lean#L1492) | [cpl_lastM](Steps/LastCoupling2.lean#L1734) |
| [WriteFenceWalEntry · path1](Steps/LastCoupling2.lean#L1769) | [cpl_lastW](Steps/LastCoupling2.lean#L2009) |
| [AppendEntryToWAL · path1](Steps/LastCoupling2.lean#L2043) | [cpl_lastW](Steps/LastCoupling2.lean#L2286) |
| [ClaimEpoch · path1](Steps/LastCoupling2.lean#L2322) | [cpl_m_keys](Steps/LastCoupling2.lean#L2592) |
| [CommitSnapshot · path1](Steps/LastCoupling2.lean#L2659) | [cpl_m_keys](Steps/LastCoupling2.lean#L2931) |

[The final induction](Steps/LastCoupling2.lean#L2995) proves all 22 clauses
together. The annotated theorems handle 11 individual cases. The checker
proves the remaining cases automatically.
