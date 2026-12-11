# How far can the edge cap increase?

The proposed classification “exactly $1\le s\le6$” is **false**. This is a follow-up proposed in this project, separate from [Alexandersson’s questions](https://github.com/PerAlexandersson/RealRooted/issues/2646) at caps two and three. The following finite certificates are exact integer computations. The [separate Lean disproof](../../ladder-six/README.md) checks the cap-six counterexample at length 89 and refutes the proposed equivalence. The other finite certificates remain outside that proof.

For fixed $s$, let $P_n$ count unordered vertex-disjoint packings on the ordinary two-row ladder of length $n$, with a factor $t$ per connected piece of one through $s$ edges. Every edge set counts separately. The desired property is that $P_n$ has $n$ simple negative roots, one in each gap of $P_{n+1}$, for every $n\ge1$.

[Nonreal zeros for every finite cap at least six](../../ladder-caps/README.md) extends these certificates to every larger finite cap.

## Cap six fails

Take $P=P_{89}$ at cap six. Exact computation gives

$$
5^{176}\bigl((P')^2-PP''\bigr)(-33/5)<0.
$$

Indeed, for a polynomial with only real roots $r_i$, repeated according to multiplicity, its logarithmic derivative gives

$$
(P')^2-PP''=P^2\sum_i(t-r_i)^{-2}\ge0
$$

away from the roots, and continuity covers the roots. Thus $P_{89}$ has a nonreal conjugate pair.

An earlier pair already fails strict interlacing. For $p=P_{84}$ and $q=P_{85}$, the Wronskian $q'p-p'q$ equals 322 at zero and is negative at $-659/100$. If the roots alternated strictly with the longer row on the outside, every residue $p(r)/q'(r)$ at a root $r$ of $q$ would be positive by counting larger roots and using the positive leading coefficients. The derivative of $p/q$ would then be negative away from its poles, contradicting the negative Wronskian. At a pole the Wronskian would also be positive.

## Exact computation from the graph

There is a bijection between packings and edge subsets for which each nonempty connected component has at most $s$ edges. Take the union of the pieces in one direction and split into connected components in the other. Ignore isolated vertices.

After each column, retain the partition of its two vertices into components and the edge count of each such component, allowing zero for an isolated vertex. Begin with either an absent or a present rung. For each new column, choose any subset of the two rails and the new rung. Join the endpoint groups of each chosen edge, add their previous sizes and count the new edge once, including when it creates a cycle. Discard a transition if a count exceeds $s$. Multiply by $t$ for each positive-size component losing contact with the current column, then retain the groups meeting the new column. At the end, count all remaining positive-size groups. The two boundary vertices separate earlier columns from all later ones, so a closed component cannot return. Each edge subset makes one sequence of choices. This proves the counting algorithm by induction.

Run `python3 -B verify.py` in this folder with assertions enabled. [The verifier](verify.py) recomputes all vectors using [the component transfer](components.py). [The certificate data](witnesses.json) include coefficients in ascending order and exact signed numerators. At $a/b$ with $b>0$, the verifier evaluates a polynomial $f$ of degree $d$ as $b^d f(a/b)$ by integer Horner evaluation. Both terms of the Laguerre test receive the same factor $b^{2n-2}$, and both Wronskian terms receive $100^{168}$.

## Scope

The same check gives a negative Laguerre value for every fixed cap from 7 to 84, each at some length between 6 and 33. At $s=n=8$, the coefficient vector is

$$
(1,6663,489001,1263458,926597,287952,40415,2241,34).
$$

The Laguerre value at $-4$ is $-434928510089$, so the diagonal variant fails too.

These examples exclude every cap from 6 through 84. They do not settle all larger caps, since increasing the cap changes the polynomial until all edge sets are allowed. The [cap-two](../../ladder-two/README.md), [cap-three](../README.md), [cap-four](../../ladder-four/README.md) and [cap-five](../../ladder-five/README.md) proofs hold for all lengths. The complete classification remains open. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/450)

## Unrestricted components

The [all-length theorem without a cap](../../covered-ladder/README.md) rules out a single fixed ladder or adjacent pair as a counterexample for every sufficiently large cap. It leaves the finite-cap classification open.

## Reproduction and independent review

The [component audit](audit.md) gives the independent transfer and Euclidean test. A [blind review](blind-review.md) covers the decisive cap-six counterexample. The blind reviewer also checked the original certificate range 6 through 38. The extension from 39 through 84 was checked separately with two implementations. Neither review constitutes human peer review.

From this directory run the following with Python 3.10 or later and assertions enabled. The last two commands use python-flint 0.9.0.

```sh
python3 -B verify.py
python3 -B independent_check.py
python3 -B cap_brute_review.py
uv run --with python-flint==0.9.0 python -B crosscheck.py
uv run --with python-flint==0.9.0 python -B cap_prs_review.py
```

The [second transfer](crosscheck.py) represents a joined frontier by a negative sentinel and handles the separate and joined transitions by explicit cases. It reproduces every Laguerre witness, compares coefficients through 85 columns for caps 1 through 6, and checks unrestricted packings through 110 columns by signed polynomial remainders. In the unrestricted test no component sizes need to be stored. It is a different sequence from each fixed cap. The [rational remainder scan](cap_prs_review.py) passes through 100 columns for each cap from 1 to 5. At cap six the pairs through lengths 83 and 84 pass and the next pair fails. Finite tests alone cannot prove an all-length classification.
