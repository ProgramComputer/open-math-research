# Strongly Koszul balanced arrays and ribbon Schur positivity

For arbitrary hereditary allowed supports on the labeled rows, the quota-graded balanced-array algebra is strongly Koszul over any field. Under the specialization by its weighted quota counts, each ribbon Schur function is a formal multigraded character with nonnegative integer coefficients in the individual cell weights. For a common uniform cap and unit weights, the result also gives nonnegative coefficients in the binomial basis of the variable row count.

The result concerns labeled arrays and applies to the ribbon minors of their quota sequence. General straight and skew minors remain open. The original real-rootedness conjecture for all row counts also remains open. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays)

[Hereditary row restrictions can break log-concavity](limitations/README.md), even at unit weights with identical row supports and with a pure flag family. These examples delimit the ribbon positivity argument for the uniform-cap problem.

**Review.** The [independent agent-assisted review of the cap algebra](algebra-review.md) checks its degree-one colons and Segre quotient. The [independent end-to-end agent-assisted review](review.md) accepts the hereditary-family, ribbon, and binomial-basis claims. Its digest identifies the pre-publication proof. The published text standardizes the mathematical formatting and describes the character explicitly as formal and multigraded.

**Formal verification.** ⬜ None.

- [Proof](proof.md)
- [Manuscript PDF](paper.pdf) and [LaTeX source](paper.tex)
- [Sources and relation to prior work](literature.md)

Build the standalone manuscript with Tectonic from this directory.

~~~sh
tectonic paper.tex
~~~

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/koszul-ribbons/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
