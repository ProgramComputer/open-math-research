# A divisibility criterion for balanced arrays with two blocks

## Theorem

Fix integers $1\le r\le d$. Use $n$ labeled rows and two blocks of labeled columns, $d$ special and $L\ge1$ ordinary. All entries are binary. A row can contain at most $r$ special entries and may contain ordinary entries only if it has no special entry. Every array has weight one. Let $a_k$ count the arrays with exactly $k$ ones in **every** column, and let $P(z)=\sum_k a_k z^k$. Put

$$
m=\left\lfloor\frac{nr}{d+r}\right\rfloor .
$$

The support is exactly $0,\ldots,m$. The following conditions are equivalent.

1. $r$ divides $d$.
2. For every fixed height $n$, the polynomial has only real zeros for all sufficiently large $L$, with a threshold that may depend on $n$.

In the divisible case the $m$ zeros are simple and negative for all sufficiently large $L$. Given any integer $B\ge1$, eventually $a_{k}^2\gt B a_{k-1}a_{k+1}$ at every internal index.

If $r$ does not divide $d$, let $H$ be any positive integer. For **every** sufficiently large $n$ there are $H$ internal indices spaced $r$ apart, independent of $L$, such that for any integer $B\ge1$ and all sufficiently large $L$,

$$
B a_k^2 < a_{k-1}a_{k+1}
$$

at all the selected indices. The polynomial then has a nonreal conjugate pair. No lower bound of $H$ pairs is asserted.

## Counting extensions

Write

$$
c_k=\left\lceil\frac{dk}{r}\right\rceil,\qquad
b_k=\binom{n-c_k}{k}.
$$

Use zero if fewer than $k$ rows remain. A special block needs at least $c_k$ rows, by capacity. When $k\gt 0$ and $c_k\le n$, it can use exactly that many. Place the $dk$ entries in column order, cycling through $c_k$ rows. Each column visits distinct rows because $c_k\ge k$. Each row receives at most $r$ entries. At $k=0$ take the empty array.

Given the special block, each ordinary column independently chooses $k$ of the unused rows. There are at most $2^{nd}$ special blocks, so

$$
b_k^L\le a_k\le 2^{nd} b_k^L .
$$

This proves the support assertion since $c_k+k\le n$ is equivalent to $k\le m$. It also shows why strict comparisons of products of the bases $b_k$ suffice. A ratio greater than one, raised to $L$, eventually beats any fixed multiplier, including $B 2^{2nd}$. Finitely many comparisons can be enforced simultaneously.

## Divisible case

Let $d=ar$. Then $b_k=\binom{n-ak}{k}$. At an internal $k$, set $N=n-ak$. Start with the strict log-concavity of $\binom{N}{j}$ at $j=k$, by comparing consecutive ratios. Move the upper arguments of the two outer terms apart one step at a time. For $A\ge D\ge k+1$,

$$
\binom{A+1}{k-1}\binom D{k+1}
\le \binom A{k-1}\binom{D+1}{k+1}.
$$

Indeed the ratio $(A+1)/(A+1-(k-1))$ is at most $(D+1)/(D+1-(k+1))$. Starting from equal upper arguments and taking $a$ steps gives $b_{k-1}b_{k+1}\lt b_k^2$. All arguments are in range because $N-a\ge k+1$.

Take the resulting coefficient inequality with multiplier at least $16$. Evaluate $P(-x)$ at $x_0=0$ and $x_j=4a_{j-1}/a_j$ for $1\le j\le m$. Consecutive positive samples grow by a factor greater than $16$. At $x_j$ each tail decreases by a factor of at least four per step away from term $j$. Thus both tails together have magnitude at most two thirds of that term. The signs alternate, giving $m$ distinct negative zeros in the $m$ open gaps. This includes the vacuous constant case.

## Nondivisible case

Some $i$ between $0$ and $r-2$ satisfies

$$
c_i+c_{i+2}<2c_{i+1}.
$$

Otherwise the first $r$ successive increments would all be at least $c_1$. This contradicts $c_r=d\lt r c_1$. The identity $c_{rt+j}=dt+c_j$ repeats this drop every $r$ quotas.

Write $n=(d+r)t+b$ with $b\ge d+r$. For $0\le j\le r$ put $s_j=b-c_j-j\ge0$. The quota $rt+j$ is feasible and

$$
b_{rt+j}=\binom{rt+j+s_j}{s_j}.
$$

For fixed $b$ this is a polynomial in $t$ of degree $s_j$ with positive leading coefficient. The drop gives $s_i+s_{i+2}\gt 2s_{i+1}$, so the product of the outer bases eventually exceeds the square of the middle base. Explicitly, for $t\ge1$ the base lies between $t^{s_j}/s_j!$ and $((r+b)t)^{s_j}$. Thus it suffices that

$$
t>s_i!s_{i+2}!(r+b)^{2s_{i+1}} .
$$

To get $H$ comparisons at the same height, write $n=(d+r)(t+H)+w$ with $0\le w\lt d+r$, for sufficiently large $n$. For $h=0,\ldots,H-1$ use the previous argument with $t+h$ and $b=(d+r)(H-h)+w$. Only finitely many $b$ occur, and $t$ tends to infinity with $n$. This gives the desired indices $r(t+h)+i+1$. Apply the counting bounds after fixing the height.

Finally, if $P$ split over the reals, all its zeros would be negative since all its coefficients through degree $m$ are positive. A product of linear factors $z+u$ with $u\ge0$ is log-concave. For completeness, extend the coefficients $p_j$ by zero and maintain $p_i p_{j+1}\le p_{i+1}p_j$ for $i\le j$. With $q_j=p_{j-1}+u p_j$, the difference $q_{i+1}q_j-q_iq_{j+1}$ has constant and quadratic coefficients given by the old differences and linear coefficient $p_i p_j-p_{i-1}p_{j+1}\ge0$. This proves the assertion by induction, starting at one and allowing any positive leading scalar. A single reversed inequality therefore rules out splitting. This completes both directions.
