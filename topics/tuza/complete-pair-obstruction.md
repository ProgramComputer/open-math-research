# Two-vertex reductions fail in complete graphs from order twelve

**Method obstruction.** The [independent agent-assisted review](review/complete-pair-review.md) passed. This is not a counterexample to Tuza's conjecture. It explains why a strategy using only endpoint-pair vertex reductions cannot settle the next maximum-degree case uniformly.

## Statement

No two-element vertex set of $K_n$ is reducible in Puleo's sense when $n\geq12$.

In particular, $K_{12}$ has maximum degree eleven and maximum edge triangle-codegree ten, but none of its edges supplies a reducible endpoint pair. Selected-edge symmetry cannot fix this example. Edge reductions or larger marked vertex sets remain possible.

## Packing and cover accounting

Fix the marked pair $U=\{u,v\}$. Suppose there are a packing $S$ of $p$ triangles and a cover $X$ meeting every triangle through $U$, with $|X|\leq2p$ and every spent edge outside $U$ in $X$.

Let $x$ be the number of selected edges with both endpoints outside $U$, and $y$ the number of selected edges incident with $U$. Let $t$ be the number of distinct packed edges incident with $U$. The number of spent edges outside $U$ is $3p-t$. Consequently

$$
3p-t\leq x,\qquad x+y\leq2p,
$$

and hence

$$
x+3y\leq2t.
$$

Every vertex has even degree in the union of the edge-disjoint packed triangles. If $n$ is even, its packed degree is at most $n-2$, so

$$
t\leq2n-4.
$$

If $n$ is odd and $uv$ is packed, the sum of the two packed degrees is at most $2n-2$ and counts $uv$ twice, so $t\leq2n-3$. If $uv$ is not packed, each endpoint has at most $n-2$ available incident edges; the even packed degree is then at most $n-3$, giving a stronger bound. Thus for odd $n$,

$$
t\leq2n-3.
$$

This argument permits triangles entirely outside $U$ in $S$.

## Cover accounting

Put $m=n-2$, and let $A,B$ be the outside neighbors of $u,v$ respectively after deleting $X$. Write $a=|A|$ and $b=|B|$.

If $uv\in X$, then $y=1+2m-a-b$. Every edge internal to $A$ or to $B$ must also be selected, to prevent a triangle through its endpoint. Put $q=\max(a,b)$. Since $a+b\leq2q$,

$$
x+3y\geq\binom q2+3+6m-6q\geq6m-18=6n-30.
$$

The last inequality uses the integer inequality

$$
\binom q2-6q+21=\frac{(q-6)(q-7)}2\geq0.
$$

If $uv\notin X$, triangle avoidance forces $A\cap B=\varnothing$. Now $y=2m-a-b$, and the required selected edges internal to $A,B$ are disjoint. Thus

$$
x+3y\geq6m+\left(\binom a2-3a\right)+\left(\binom b2-3b\right)\geq6m-12.
$$

Here $\binom r2-3r+6=(r-3)(r-4)/2\geq0$ for every nonnegative integer $r$. In either case the weaker universal bound is

$$
x+3y\geq6n-30.
$$

For even $n\geq12$, packing accounting gives $x+3y\leq4n-8<6n-30$. For odd $n\geq13$, it gives $x+3y\leq4n-6<6n-30$. Both are contradictions.

## Consequence and search limits

The obstruction applies to the first complete-graph order beyond the degree-ten paper's range. It supplies a reason to search for edge reductions or larger marked sets before attempting a universal two-endpoint extension.

On 2026-12-02, bounded searches for `"Tuza" "K12" "reducible"`, `"Tuza" "complete graphs" "reducible pair"` and `"Puleo" "reducible" "complete graph"` did not locate this exact statement. Gupta's paper discusses the failure of singleton reductions in $K_8$; that is an antecedent method obstruction, not the pair statement above. Priority is not asserted.

No Lean or Rocq theorem for this argument is currently checked. Its role is to identify a gap in a contemplated proof strategy, not to formalize an externally settled conjecture.
