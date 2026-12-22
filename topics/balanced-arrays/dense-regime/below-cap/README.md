# Simple negative zeros below the row cap

The coefficient of $q^k$ counts labeled binary $n\times d$ arrays with every column sum equal to $k$ and every row sum at most $r$. This comparison addresses a range of Per Alexandersson’s balanced-array conjecture for uniform matroids. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) · [Literature and source record](literature.md)

For $n\ge10^6$ and $d\ge n/4$, all but at most $\lceil n\sqrt{\log(100n)/(2d)}\rceil+4$ roots are simple and negative at every cap. [Explicit error, exact disk counts and independent checks](finite-aspect/README.md)

**Theorem.** There is an absolute constant $C$ such that for every $2\le d\le n$ and $1\le r\le d$, the number of zeros not certified as simple and strictly negative is at most $CD\sqrt{n\log(n+1)}/d$, where $D=\lfloor nr/d\rfloor$ is the degree. In particular the certified fraction tends to one uniformly over the caps when $D>0$ and $d/\sqrt{n\log(n+1)}\to\infty$. Coefficient separation gives all $D$ roots when $D\le d/2$ or $d>n$.

For the disk comparison assume $2\le d\le n$, $D>d/2$ and $\alpha=A\sqrt{n\log(n+1)}/d\le1/2$, with a sufficiently large absolute constant $A$. The accepted indices are $1\le i\le(1-\alpha)D$. The [proof](proof.md) compares on disjoint disks of radius $\rho_i/(4n^2)$ about selected negative roots $-\rho_i$ of the unrestricted polynomial. The [root-circle estimate](full-rank-root-stability.md) supplies the spacing and the lower contour bounds. Through any accepted index $i$, the disks contain the first $i$ capped zeros in increasing modulus, and all other zeros have modulus above $\sqrt{\rho_i\rho_{i+1}}$. The subsequent [uniform eventual theorem](../../eventual-all/README.md) gives simple negative zeros in every dimension at least two at sufficiently large heights. It supplies no explicit height or same-index bounds. The all-height conjecture and consecutive interlacing remain open in general.

The [finite illustration](example/README.md) gives exact sign brackets for $n=7$, $d=14$, $r=12$. Here $d>n$, outside the disk theorem. The example compares same-index moduli using the separate relative tolerance $1/49$ and includes an optional exact coefficient cross-check against the earlier seven-row archive.

[Manuscript](paper.pdf) · [LaTeX source](paper.tex). Build from this folder with `tectonic paper.tex`.

**⬜ None.** The argument has no checked Lean or Rocq proof. An [independent blind review](review.md) checked the uniform bound, disk localization, and ordering against the original conjecture.

## Check the published manuscript

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/dense-regime/below-cap/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).
