# Shared edges and residual demands of type 3 owners

**Partial theorem.** In a finite simple graph fix a maximum packing of edge-disjoint triangles, called owners. Delete the edges of all owners outside the [units](../packing-units/units.md) to obtain $R$. An owner outside the units has type 3 if all its vertices are adjacent in $R$ to a common tip.

* [Shared edges](localization/localization.md). Every three-owner demand among type 3 owners has two positions whose opposite spokes are packed in four-clique units opposite shared edges.
* [Unique decomposition](rounding/argument.md). The union of any number of type 3 owners has a unique triangle decomposition. Prescribe one edge per owner arbitrarily. For $r\le6$ owners the remaining triangles need at most $\lfloor r/2\rfloor$ purchases. The last case uses an [exchange on eight vertices](rounding/six.md).
* [Additive rounding](rounding/rounding.md). Counting odd request totals separately preserves the rounding gain on disjoint copies.

[Seven-owner obstruction](fixed-seven/README.md). A legal choice can cost four extra edges while another on the same packing costs zero. Gluing copies along an unused edge gives 2-connected examples exceeding half the number of owners by an unbounded amount.

If all owners outside units have type 3, [Tuza's inequality](https://doi.org/10.1007/BF01787705) holds when the graph joining owners in common surviving three-owner demands after the [pair prescriptions](../frontiers/transport/proof.md) has components of order at most six. [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) remains open.

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the arguments, computations and independent agent-assisted reviews of [localization](localization/review/review.md), [uniqueness](localization/review/trade.md), [six owners](rounding/check.md) and [rounding](rounding/last-review.md). No priority claim.

## Reproduction

Use Bash, Python 3.10 or later with assertions enabled, and a C++17 compiler. Run `bash verify.sh` here. Expect six example records and a final `PASS`. The [suite](verify.sh) checks the [small enumeration](rounding/test.log), [C++ counts](rounding/strong.log), [sample systems](rounding/examples.log), [orbit](rounding/orbit.log) and [independent classification](rounding/check_six.log). A star marks the vertex opposite a prescribed edge. A demand integer uses one bit per edge in the [enumerator](rounding/strong.cpp). The seven-owner systems are abstract examples only.
