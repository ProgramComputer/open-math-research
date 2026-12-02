# A weight bound for cycles of a uniform permutation

Let $U$ have $p\ge1$ labeled elements with nonnegative real weights $w_x$. Write $w(A)=\sum_{x\in A}w_x$. Fix $k>0$. If $F(U)$ is the probability that every cycle of a uniform permutation of $U$ has weight at least $k$, then

$$
F(U)\le \min\left(1,\frac{\sum_{x\in U}\min(w_x,k)}{kp}\right).
$$

**Proof.** It suffices to prove $kpF(U)\le w(U)$. Replacing each weight by $\min(w_x,k)$ preserves which cycle supports qualify. Set $F(\varnothing)=1$. If $w(U)<k$, every permutation of $U$ has an ineligible cycle. Suppose $w(U)\ge k$, and induct on $p$.

Mark a uniform point independently of the permutation. For a specified nonempty $s$-subset $A$, the probability that the marked cycle has support $A$ is $s(s-1)!(p-s)!/(p(p!))=1/(p\binom ps)$. Given its support, the remaining permutation is uniform. If $A_s$ denotes the first $s$ points in a uniform ordering of $U$, then

$$
pF(U)=1+\sum_{s=1}^{p-1}\mathbb E\left[\mathbf1_{w(A_s)\ge k}F(U\setminus A_s)\right].
$$

The term $1$ comes from the full cycle. For each proper prefix, induction bounds the last factor by $w(U\setminus A_s)/(k(p-s))$. Conditional on the prefix, $w(U\setminus A_s)/(p-s)$ is the expected weight of the next point. Along each ordering the sum of next-point weights over prefixes that have already reached $k$ is at most $w(U)-k$, because the first prefix that reaches $k$ has weight at least $k$. Taking expectations gives $kpF(U)\le k+w(U)-k=w(U)$. This includes $p=1$.

**A converse bound.** Suppose $w(U)\ge k$ and put $S=\sum_x\min(w_x,k)$. Then $S\ge k$ and

$$
\frac{S}{3kp}\le F(U).
$$

Clip the weights, and use the same induction and uniform ordering. Retain proper prefixes only when both the prefix and the complement have weight at least $k$. For each retained prefix the induction hypothesis contributes the mean next weight divided by $3k$. In any ordering, increments from prefixes below $k$ sum to at most $2k$: they end with the first point that crosses $k$, and each point weighs at most $k$. Increments from prefixes with residual weight below $k$ sum to less than $k$. Including the empty prefix in this accounting, the retained increments therefore sum to at least $S-3k$. The full-cycle term contributes $1$ to $pF(U)$, proving $3kpF(U)\ge S$. For $p=3$ and equal weights $(1-\varepsilon)k$ with $0<\varepsilon<1/2$, precisely the two $3$-cycles qualify. Thus $F(U)=1/3$ while $S/(kp)=1-\varepsilon$. No smaller constant than $3$ works for all profiles.

**Sharpness of the upper bound.** Give $r$ points weight $k$ and the other $p-r$ weight zero. For $1\le r\le p$ every cycle must meet the marked set. Start with any permutation of the $r$ marked points and insert each remaining point in turn after an existing point. Deleting the inserted points in reverse order gives the inverse. The count is $r!\cdot r(r+1)\cdots(p-1)=r(p-1)!$, so $F(U)=r/p$. The all-zero case also attains equality.

**Application to color words.** Fix any word of length $n$ on $p$ colors. Use the occupancies as the $p$ weights, including zero for absent colors. The probability that every color cycle has load at least $k$ is at most $n/(kp)$ word by word, hence also after averaging over words. For $n\ge k$ the $p$-cycles alone give a lower bound of $1/p$. The lower estimate above also applies for every word with $n\ge k$. For integral $k\ge1$, a single color occupancy $B$ has the binomial distribution with parameters $n$ and $1/p$. The inequality $\min(b,k)\ge k(1-(1-1/k)^b)$ follows from Bernoulli’s inequality and the bound $1-(1-1/k)^b\le1$. Taking expectations and using the binomial theorem gives the average acceptance bound

$$
\frac{1-(1-1/(kp))^n}{3}\le \mathbb E[F(U)]\le\min(1,n/(kp)).
$$

These estimates furnish coefficient bounds for [the long-cycle interlacing investigation](https://github.com/ProgramComputer/open-math-research/issues/4).

**Consequence for the original coefficients.** Write $a_p=[t^p]E_{n,k}(t)/p^n$ and $m_p=\min(1,n/(kp))$. For $2\le k\le n$, $n\ge64$, and any positive integer $q$ with $4q^2\le n$, we obtain

$$
a_q\ge m_q/5,\qquad a_p/a_q\le 5\max(1,q/p)\quad(p\ge1).
$$

Indeed, $1-e^{-x}\ge(1-e^{-1})\min(1,x)\ge(5/8)\min(1,x)$ for $x\ge0$, by concavity on $[0,1]$ and monotonicity thereafter. Thus the mean acceptance is at least $5m_q/24$. The [original coefficient comparison](../color-acceptance/RepositoryColorCombinatorial.lean) bounds the loss by $2n(1-1/q)^n$. Since $k\le n$, we have $m_q\ge1/q$. Using $e^z\ge z^8/8!$ at $z=n/q$ gives

$$
2nq(1-1/q)^n\le 2(8!)q^9/n^7\le(315/2)n^{-5/2}\le 1/120.
$$

Therefore $a_q\ge(5/24-1/120)m_q=m_q/5$. The upper bound $a_p\le m_p$ holds at every rank, and $m_p/m_q\le\max(1,q/p)$. This replaces the near-rank factor $128/25$ by $5$ and gives the lower estimate from size $64$. The centered interlacing tests also require a separate bound on the change from row $n$ to row $n+1$.

**Relation to earlier results.** With unit weights and integer threshold $k$, the upper bound $1/k$ is Lemma 2.3 of Eberhard, Ford and Green's *Permutations fixing a k-set* (2015 preprint). Gonczarowski's *The Distribution of the Combined Length of Spanned Cycles in a Random Permutation* (2013), Corollary 7, gives the marked-set equality above. Priority for the arbitrary-weight inequality is undetermined. [Unit weights](https://arxiv.org/pdf/1507.04465#page=5) · [Marked sets](https://ratio.huji.ac.il/files/dp650.pdf#page=3)

**Verification.** Lean 4.33.1 checks the two [weighted permutation count bounds](WeightedCycleBounds.lean) and the [factor-five ratio for the original strict-excedance coefficients](WeightedOriginalRatios.lean). The examples showing that the two permutation constants are best possible have written proofs above. An independent agent checked the counting and prefix arguments and reproduced both inequalities by literal permutation enumeration. The full long-cycle interlacing conjecture retains 🟨 Partial · Lean 4 coverage. [Commands, pins and axiom audits](verification.md)

**Reproduction.** Run `python3 check_weighted.py --cases cases.jsonl` beside this file. The program compares literal permutation enumeration with a separate exact recurrence for every sorted weight profile in $\lbrace0,1,2,3\rbrace^p$, $1\le p\le7$, at every integral threshold from $1$ through $1+w(U)$. It checks both clipped bounds and the marked-set formula.

[Exact counts for all 3,101 cases](checked-profiles.jsonl.gz)
