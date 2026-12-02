# Independent review: complete-graph pair obstruction

**Verdict:** the counting argument in [complete-pair-obstruction.md](../complete-pair-obstruction.md) proves its stated lemma: no two-element vertex set of $K_n$ is reducible in Puleo's sense for $n\geq12$. No substantive mathematical gap was found.

**Review type:** independent agent-assisted, non-blind mathematical review, 2 December 2026. The reviewer was given the statement and proposed argument. This is not the blind review required for a claimed full conjecture resolution.

## Definition checked

I compared the argument with Gregory J. Puleo, *Tuza's Conjecture for Graphs with Maximum Average Degree less than 7*, [arXiv:1308.2211v3](https://arxiv.org/pdf/1308.2211v3), Definition 2.1, printed page 4; the version of record is [DOI 10.1016/j.ejc.2015.03.006](https://doi.org/10.1016/j.ejc.2015.03.006). For a marked set $U$, the definition requires an edge-disjoint triangle family $S$ and an edge set $X$ such that $|X|\leq2|S|$, deletion of $X$ eliminates every triangle meeting $U$, and $X$ contains every packed edge with both endpoints outside $U$.

The proposed statement uses exactly this definition. In particular, it places no extra restriction on where the triangles of $S$ lie.

## Packing accounting

Let $p=|S|$, and let $t$ count distinct packed edges incident with $U=\{u,v\}$. Edge-disjointness gives exactly $3p-t$ packed edges outside $U$, all required in $X$. Thus $3p-t\leq x$ and $x+y\leq2p$. Combining $3(x+y)\leq6p\leq2x+2t$ gives $x+3y\leq2t$.

Every packed vertex degree is even. If $n$ is even, both marked degrees are at most $n-2$, giving $t\leq2n-4$. If $n$ is odd and $uv$ is packed, subtracting its double count gives $t\leq2n-3$. If it is not packed, each marked degree is even and at most $n-3$, a stronger bound. These facts remain true when some triangles lie wholly outside $U$.

## Cover accounting

Write $m=n-2$ and let $A,B$ be the outside neighborhoods of $u,v$ after deletion of $X$.

If $uv\in X$, the exact incident-edge count is $y=1+2m-|A|-|B|$. All outside edges internal to either residual neighborhood must belong to $X$. With $q=\max(|A|,|B|)$ this gives

$$
x+3y\geq6m+3+\binom q2-6q\geq6m-18.
$$

The final step is valid for every integer $q\geq0$, since $(q-6)(q-7)\geq0$.

If $uv\notin X$, every vertex of $A\cap B$ would form a surviving triangle with $u,v$, so the sets are disjoint. Consequently the required outside edges internal to $A$ and to $B$ are distinct. Using $\binom r2-3r\geq-6$ for nonnegative integer $r$ yields $x+3y\geq6m-12$. These are the two exhaustive cases, and both imply $x+3y\geq6n-30$.

For even $n\geq12$, the upper bound is $4n-8$ and the lower bound exceeds it by $2n-22>0$. For odd $n\geq13$, the upper bound is $4n-6$ and the difference is $2n-24>0$. At the first two orders the incompatible bounds are respectively $42\leq x+3y\leq40$ and $48\leq x+3y\leq46$.

## Scope and verification

The lemma obstructs a universal strategy based only on two-vertex Puleo reductions. It supplies no counterexample to Tuza's inequality, and it does not exclude edge reductions or reductions with larger marked sets. The proof does not classify reducibility for $n<12$; no such classification is needed for its stated conclusion.

The review checks the mathematical counting proof and its connection to the original definition. No computation, Lean theorem, Rocq theorem, or independent-kernel check is claimed. Priority and the completeness of the separate literature search were not reviewed. The earlier subcubic route is outside this report and remains closed as prior work.
