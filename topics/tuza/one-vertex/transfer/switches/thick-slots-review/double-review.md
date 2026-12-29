# Review of the argument allowing two branches at a root

Agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. I checked [the branch argument](../branches/branches.md) using the setup and the two conclusions of [the propagation lemma](../adjacent/propagation.md) and Lemma 1 of [the path test](../adjacent/paths.md). The reviewed draft has SHA-256 digest `78dbbe937475d20ab4477594df50538be2ad6d455acdae11745d9e965f2d3956`.

**Verdict.** The argument passes. The assumption limiting a root to one back is unnecessary. I found one wording issue about which heads receive switches, detailed below. The result remains conditional on the two-head packing and rank assumptions. It gives the stated transfer for head girth at least six, or for triangle-free heads satisfying the two propagation conclusions. It leaves the unrestricted transfer and Tuza's conjecture open. I did not check a Lean or Rocq proof.

## Mathematical checks

1. **Ends and growth.** A path of $`k`$ contacts uses exactly $`2(k-1)`$ leg occurrences on its traversed thin owners. The remaining two occurrences may repeat only a front, since a back or free leg forces a matching label. Thus a weak gain with no front or with exactly one front occurrence is genuine. Without a front and without a back, a gain would augment the native packing. Every new active tip has its matching label in the tree being processed. Previously activated tips therefore cannot recur. Two backs in a root gain have distinct tips even if they occur on one matching label.

2. **Forced choices.** A contact using an active front at $`R`$ in a different original surplus tree has ordinary label $`RS`$. Every choice on that label needs a packed leg at $`R`$. A back is impossible. A thin owner there would have degree two in the original incidence tree and would put the matching label at $`R`$ in that tree as well. The only remaining possibility after deleting choices with inactive fronts is the unique active front at $`R`$. Its head determines the choice. For a singleton binary gain apply this at both tips. Even the original choices have no thin leg, so the label was isolated. This argument needs the original trees to stay fixed.

3. **Cycle account.** Repeated edges for different slots and different forced labels are essential. Each forced label is counted once even if several gains use it. Each child belongs to exactly one root component and saves its forced input label. Buying the spokes and switching every active head in the component buys all its active fronts. Choices that were discarded stay covered by inactive purchases or those switches. The excess over the thin allowance is at most $`h+r+u-d\le a`$. Sharing a tree between several root witnesses causes no duplication of this saving.

   In the reviewed introduction, the sentence restricting switches to heads shared by several thick owners is more restrictive than the purchase rule in Section 3. A cycle can occur with all active heads distinct, as in test `cycle pp` below. One may delete that sentence or spend the same one unit directly on the sole active front at each head of active degree one. The latter rule preserves all covering obligations there since the base remains purchased.

4. **Tree account.** A binary weak gain with distinct endpoint labels gives distinct middle edges. The resulting walk has no immediate reversal, hence cannot repeat a vertex in the auxiliary tree. In particular the roots are distinct, and the gain cannot repeat a front. A singleton uses two distinct slots at the same head and hence two distinct roots. Every binary constraint thus has a genuine witness. If a feasible branch selection exists, buying the unselected fronts pays the omitted child labels on those branches. The selected branches contain exactly one initial slot per root and one further slot for each selected child. This pays the extra labels. Deleting choices with paid fronts can only eliminate weak gains in a fixed tree, allowing Lemma 1.

5. **Implications.** Each arc has its reverse complement. Between successive arcs the two projected slot edges at the intermediate root come from different branches. The joined walk therefore has no immediate reversal and cannot revisit a vertex. This proves acyclicity. If the mandatory closure contained complementary choices, one mandatory path concatenated with the reverse complement of the other would end at a forbidden choice. Otherwise a sink among undecided choices can be added safely. An outgoing arc to a rejected choice would already have forced rejection of this sink by the reverse complementary arc. Arcs to undecided choices are absent by the sink condition. Closure is preserved at each step.

6. **Conflicting path.** The starting and ending unary witnesses, when real, use the complementary branches at the endpoints. For a zero-arc path these are distinct branches of one root, with at most one formal branch. The extended walk still has no immediate reversal. It uses each vertex at most once. A singleton witness lies off the projected walk, but its unique surviving choice fixes both slots and hence its one possible constraint. Repeating it would revisit the shared head. It cannot appear as a unary or a longer binary witness. All witnesses used in the augmentation therefore belong to distinct original trees. Exactly one front is specified in each real branch along the path. Following parent chains from these fronts introduces no duplicated children. Each traversed slot contributes its back to its activation and its front to its child or terminal witness. Matching labels rule out coincident free legs. For $`p`$ roots, $`b`$ real branches and $`j`$ children, the path has $`p-1`$ binary witnesses and $`b-2(p-1)`$ unary witnesses. The resulting $`b+j+1`$ gains against $`b+j`$ slots give $`q+1`$ disjoint triangles as claimed.

## Concrete tests

Run [double.py](double.py) with Python 3.10 or later and assertions enabled.

```sh
python3 -B double.py
```

The standalone script checks **38 graphs**. It reconstructs all triangles and the thin incidence trees, checks the prescribed gains and their unique surviving choices, and enumerates branch selections directly. In 22 instances the rank hypotheses hold. The constructed cover has exactly $`2q`$ edges and meets every triangle. The other 16 graphs deliberately give incompatible branch constraints. In each one the script verifies a packing of $`q+1`$ edge-disjoint triangles in $`F`$. These last graphs fail the rank premise. They test the contradiction step.

For each double root the native owners include $`abL`$ and $`hbR`$, with $`LR`$ a matching edge. The contact $`bLR`$ uses two backs. A child on the right uses the further owners $`hcU,gcT`$, ordinary label $`RU`$ and matching label $`UT`$. The choices $`hRU,cUT`$ activate the slot at $`T`$. Two pendant owners at each designated front make it thick. In the mixed tests a free leg $`bL`$ replaces the first left owner and its decorations, giving that first root a formal left choice.

Connect the right end of one root to the left end of the next by identifying their front heads and using a singleton ordinary contact (`s`), or by using a three-label path with two thin owners and a central matching contact (`p`). A terminal free leg at the last right branch gives a unary constraint. The conflict tests add a unary at the first left branch or use the formal choice there. Cyclic tests connect the last right to the first left. Half the instances add a second choice to every ordinary gain label. Both legs of each additional choice are inactive fronts. The checker confirms that removing those choices leaves precisely the intended paths.

All these graphs have head girth at least six and no alternate exterior tips on their bases. Each triangle in $`F`$ uses two legs. There are $`2q`$ or $`2q+1`$ legs in the valid examples, and $`2q+2`$ in the deliberate conflict examples. This gives the matching upper bounds on the packing ranks in $`F`$. In $`(F-M)+xU`$ every ordinary contact blocks the native realizations of two bases sharing a head. At most one can be taken through $`x`$. Only one leg of an owner ever appears on ordinary contacts in these examples, so edge-disjoint contacts charge disjoint pairs of bases. This proves the other required rank bound. The checker verifies the properties used in these counts.

Selected runs follow. The string `spsp` uses five roots in an open chain, with one child per root. The empty string runs a one-root chain and includes the zero-arc case.

| Mode | Links | Extra choices | $`q`$ | Verified certificate |
|---|---|---|---:|---|
| tree | spsp | yes | 103 | Cover of size 206, all left branches selected |
| forced | spsp | yes | 95 | Cover of size 190, first root has one branch, all right branches selected |
| cycle | pp | no | 24 | Cover of size 48 with six active slots at six distinct heads |
| cycle | psps | yes | 84 | Cover of size 168 with 10 spoke purchases |
| conflict | empty | no | 12 | Packing of size 13 with two unary witnesses |
| formal | empty | no | 8 | Packing of size 9 with one unary witness |
| conflict | spsp | yes | 108 | Packing of size 109 |
| formal | spsp | yes | 100 | Packing of size 101 |

These tests exercise the branch mechanism. They do not replace the general proof or test nontrivial propagation chains on alternate bases.
