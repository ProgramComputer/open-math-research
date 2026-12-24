# An elementary finite form of the Ramsey consequence

This optional derivation gives a concrete test requiring no estimate of a Ramsey number. It uses an independent-set count in the spirit of the occupancy argument of [Davies, Jenssen, Perkins and Roberts, proof of Theorem 3, pp. 4–5](https://arxiv.org/pdf/1606.01043#page=4). Their result is stronger. The point here is that only finite counting is needed after the ranked-weight comparison.

Let $b=\lceil \tau/2\rceil$ and $D=2\nu^{\ast}-\tau$ as in [the proposed Ramsey bound](ramsey.md). For every integer $d\ge1$ satisfying $d4^d\le2b$,

$$
D\ge0,\qquad 128 D^2\ge bd.
\tag{1}
$$

Indeed let $J$ be a triangle-free simple graph on $b$ vertices with independence number $a$. Its maximum degree is at most $a$ since every neighborhood is independent. Choose a uniform vertex $v$ and independently a uniform independent set $I$ of $J$, including the empty set among the possibilities.

Fix $v$ and all of $I$ outside the closed neighborhood of $v$. Let $r$ be the number of neighbors of $v$ with no neighbor among the chosen exterior vertices. There are $1+2^r$ equally likely completions. One takes $v$ and none of its neighbors. All others omit $v$ and choose any subset of the $r$ available neighbors. This uses triangle-freeness exactly where independence of the neighbors is needed.

If $r\ge d$ in at least half the outcomes, the conditional expectation of $|I\cap N(v)|$ on each such class of completions is $r2^{r-1}/(1+2^r)\ge d/4$. Hence the unconditional expectation is at least $d/8$. For fixed $I$ we have

$$
\sum_v |I\cap N(v)|=\sum_{u\in I}\deg(u)\le a^2,
$$

so $a^2\ge bd/8$. Otherwise $r<d$ on at least half the outcomes. On each such class of completions the conditional probability of $v\in I$ is at least $2^{-d}$. Thus $a/b\ge\Pr(v\in I)\ge2^{-d-1}$, and

$$
a^2\ge b^2/4^{d+1}\ge bd/8.
$$

Minimize over $J$ and use $4D\ge a(b)$ to obtain (1). For $b\ge8$ one can take $d=\lfloor\log_8 b\rfloor$, since $d4^d\le8^d\le b$. This gives the full lower order $\Omega(\sqrt{\nu^{\ast}\log\nu^{\ast}})$ from finite counts. The known upper examples still use Kim's theorem.

There is also a test with no unknown cover size on its right side. Write $k=\nu$. If $d4^d\le 2(k+1)$, then

$$
2(\nu^{\ast}-k)<1+\sqrt{(k+1)d/128}
\quad\Longrightarrow\quad
\tau\le 2k .
$$

Otherwise $b\ge k+1$ and $2(\nu^{\ast}-k)=D+(\tau-2k)\ge1+\sqrt{(k+1)d/128}$. This still leaves the original integral conjecture open.

The same counting method appears in [Alon and Spencer, third edition, pp. 321–322, Proposition 1](https://math.bme.hu/~gabor/oktatas/SztoM/AlonSpencer.ProbMethod3ed.pdf#page=340). See the [attribution review](review/README.md).
