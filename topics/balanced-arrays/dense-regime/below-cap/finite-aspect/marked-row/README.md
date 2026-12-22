# Signs of balanced arrays from one marked row

With one million rows, 250,000 columns and row cap 127,000, **all 508,000 roots are simple and negative**. The marked-row argument in this paper isolates the first 505,661 by absolute value. The last 95 follow from row deficits. These tests leave 2,244 roots. The mixed-phase extension adds 809 through index 506,470. The centered and phase-order arguments certify the remaining 1,435 roots. [Proof and independent review of the complete instance](complete-instance/README.md) · [Marked-row proof](paper.pdf) · [Extension through quota 506,470](mixed-phase/README.md) · [LaTeX source](paper.tex) · [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays)

Per Alexandersson asks for real-rootedness at every height $n\ge0$, dimension $d\ge1$ and cap $1\le r\le d$. The [uniform eventual theorem](../../../../eventual-all/README.md) supplies no explicit height.

## Finite sign test

Choose uniformly among feasible labeled binary arrays with $n$ rows, $d$ columns, common column sum $K$ and row sums at most $r$. Write $a_K$ for their number and $P(z)=\sum_K a_K z^K$. Let $e(n,K)$ be the probability that a row is saturated, conditional on a zero in a specified column. The marked row has a size distribution that can be bounded by ordinary binomial distributions truncated at the cap. Removing the marked row gives a recursion, so all the certificate calculations use one-dimensional probabilities.

Four consecutive log decrements involve the five quotas from $k-2$ through $k+2$. Suppose $1\le r<d$, $n\ge10^6$, $n/4\le d\le n/2$, $1/8\le k/n\le7/8$, and the required margins are feasible through $k+2$. If $l\le e(n,k-2)$ and $e(n,k+2)\le h<1$ with $4d(h-l)\le1-h$ and $l\ge0$, then at $v_k=\sqrt{a_{k-1}/a_{k+1}}$ the sign of $P(-v_k)$ is $(-1)^k$. The open and closed disks both contain exactly $k$ roots. The manuscript also gives a sharper test using the seven central coefficient bounds.

For the example above, 270 blocks satisfy the variation bound and 51 more single quotas satisfy the sharper test, following the initial interval through 504,158. The previous disk and row-deficit tests gave 502,482 simple negative roots. These bounds account for 3,274 additional roots. Tracking each step as the columns change quotas adds a further 809, each checked by two independent implementations. [Proof and checks for the additional 809 quotas](mixed-phase/README.md) [Earlier bounds](../upper-edge/README.md) · [Rational witnesses](quota-blocks.json)

The recursion also bounds differences between successive log decrements of the cap probability. At fixed positive dimension-to-height ratio and interior column density, the variation over each fixed quota window tends to zero when the mean unrestricted row load lies more than a diverging multiple of $\sqrt d$ below the cap. This gives a direct route to the angular Gaussian profile there. The earlier general theorem already gives eventual geometric signs on a wider range. [Recursive estimate](recursion-review.md) · [Earlier sign theorem](../../../../effective-sublinear/angular-theorem.md)

**Formal verification**　⬜ None. Independent agent-assisted reviews checked the row comparison, the sign calculation, and the asymptotic recursion. Separate integer implementations checked the stated finite endpoint. [Mathematical review](review.md) · [Two-sided comparison and prior work](literature.md) · [Independent numerical verification](independent/README.md)

Use Python 3 with assertions enabled from this folder.

~~~sh
python3 -IB verify.py
python3 -IB independent/verify.py
tectonic paper.tex
~~~

The main checker uses rational arithmetic and loads [the power bounds](../verify.py) and [the outer-root test](../upper-edge/verify.py). Expect 321 blocks, comprising 270 interval tests and 51 individual quotas through 505,661. The independent checker covers the same 1,503 quotas with 229 interval tests and 51 individual quotas. To regenerate the main checker’s block choices and trial tilts, run `python3 -IB verify.py --generate`. That mode uses floating point to propose rational trial parameters and certifies every proposal by integer inequalities before writing the witness file.

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
