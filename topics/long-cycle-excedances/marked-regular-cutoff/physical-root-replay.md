# Original root lists below the physical entrance

At cutoff $k=50$, for each $251\le n\le649$, the quotients of $E_{n,50}$ and $E_{n+1,50}$ by their common zero have simple, strictly interlacing negative roots. The two original rows weakly interlace. The native Lean 4.33.1 proof of `RepositoryQuotientAudit.PhysicalLedgerCutoff50.original_interlacing_in_ranges` passed stock kernel replay. These 399 pairs are disjoint from the earlier all-angle occupation bands and from the lower aspect-thirteen result, which begins at $n=650$ for this cutoff. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

The signed input has 753 phase windows. Its 39 generated Lean sources and proof objects matched the retained archive and passed stock kernel replay. The original transfer used the ten occupation slabs numbered 170, 171, 173, 175, 177, 178, 180, 181, 182 and 185. Each of 12 blocks compiled from its signed windows, angular placements and eligible slabs. Lean separately checked that the size list is exactly the consecutive integers from 251 through 649. A generic list-append lemma composes the block theorems. The earlier generated case split failed to elaborate when reduction reached a concrete list element.

| Checked input or output | Value |
|---|---|
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Signed archive SHA-256 | `56cadff478c3a793bd6d79904075557cb023bc75e84f39beed4e84e81f9d3cc9` |
| Final source SHA-256 | `2bd77912cea76757fd4ac003d2893c713d843f5152d0d2ed1c6040c1257c36d3` |
| Native arm64 proof object SHA-256 | `a3713c64ae64f9d68fc99b8c7f3953cea01ff25f75a91d4578f4734f70dc3889` |
| Axioms of both exported declarations | `propext`, `Classical.choice`, `Quot.sound` |

With the pinned dependencies on the Lean search path, the native final commands were `lean -DwarningAsError=true -o PhysicalLedgerCutoff50RootLists.olean PhysicalLedgerCutoff50RootLists.lean` and `leanchecker --verbose PhysicalLedgerCutoff50RootLists`. Both returned zero. The fresh-project hosted reproduction uses the authenticated inputs listed in the manifest. [Root-list workflow](../../../.github/workflows/long-cycle-physical-root-batches.yml) · [Archive manifest](physical-root-batches.json) · [Original root-list generator](generate_physical_join.py)

The individual theorem contributes to the all-cutoff formalization in issue 4. The complete conjecture still has partial Lean coverage.
