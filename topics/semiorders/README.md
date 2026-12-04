# Descents of linear extensions of semiorders

[Original question by Per Alexandersson](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#semiorderEulerianZeros) · [Dated statement](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/dcd4ee96401863a8b84236df2554f399226b5821/tex-source/realRootedOpenProblems.tex#L497-L533) · [Research issue](https://github.com/ProgramComputer/open-math-research/issues/439)

Label unit intervals by increasing left endpoint. An interval precedes another if it ends strictly before the other begins. Write $W_P(t)$ for the sum of $t^{\mathrm{des}(w)}$ over all linear extensions, using ordinary descents of labels.

**Partial theorem.** If the largest antichain has size at most three, then $W_P$ has only real zeros. For a connected incomparability graph the zeros are simple and negative, and deleting either endpoint gives strict interlacing. If removing one comparability gives a semiorder $P'$ with the same label order and width still at most three, then for every $0\le\lambda\le1$ the following polynomial has only real zeros.

$$
(1-\lambda)W_P(t)+\lambda W_{P'}(t).
$$

The original questions are open beyond this width bound. In particular the argument does not cover a transition from width three to four.

[Proof and exact coefficient certificates](width-three.md) · [Independent agent-assisted review](review.md) · [Verification record](verification.md)

**🟨 Partial · Lean 4.36.0** checks the [conditional endpoint induction](../../shared/lean/Endpoint.lean). The combinatorial interpretation, determinant inequalities and weighted interpolation remain outside Lean.
