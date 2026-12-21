# Worst demand splits for selfish routing with heterogeneous latencies

## The result

Fix $K\ge1$ users, $N\ge1$ parallel links and total demand $T\gt0$. Each link $j$ has its own strictly increasing convex $C^1$ latency $f_j$ on $[0,\infty)$, with a right derivative at zero. Include all link coefficients in the latencies. A profile $X$ has nonnegative flows $X_{uj}$, demands $d_u=\sum_j X_{uj}$ and loads $x_j=\sum_u X_{uj}$. Each user may reallocate its own demand among all links to minimize $\sum_j X_{uj}f_j(x_j)$. A Nash equilibrium permits no strictly improving unilateral reallocation. Social cost is the sum of user costs,

$$
C(x)=\sum_j x_j f_j(x_j).
$$

**Theorem.** Among all Nash equilibria of total demand $T$, the greatest social cost is attained with equal demands $T/K$. Every equal-demand equilibrium attains it. The maximizing aggregate load vector is unique.

The [earlier two-arc theorem](prior-reduction.md) already gives the two-type case in Brun and Doncel, section 6.3, p. 223. Here we allow any number of unrelated latency functions and characterize every tie. Meunier and Pradeau's Lemmas 4 and 6 give precedents for reciprocal-slope redistribution and for comparing social marginals. We extend the price comparison in EDGE Public manuscript 393 from common-slope exponentials to the general case. See the [source notes](literature.md).

## Individual incentives

Write

$$
p_j=f_j(x_j),\qquad g_j=f'_j(x_j),\qquad m_{uj}=p_j+X_{uj}g_j.
$$

The slopes are nonnegative by monotonicity and nondecreasing as functions of load by convexity. At a positive load the slope is strictly positive by comparison with the secant from zero.

The equilibrium condition is equivalent to

$$
X_{ui}\gt0\quad\Longrightarrow\quad m_{ui}\le m_{uj}\quad\text{for every }j.
\tag{1}
$$

Necessity follows by transferring an infinitesimal positive amount from $i$ to $j$ and taking the right derivative. For sufficiency let $z_j$ be a feasible new amount on link $j$ and $h=z_j-X_{uj}$. By the supporting line of $f_j$,

$$
z_j f_j(x_j+h)-X_{uj}p_j\ge m_{uj}h+g_j h^2.
$$

Summing gives a nonnegative change since the original row is supported on links of minimum marginal cost.

At identical row sums, any two equilibria have identical loads. Otherwise, after exchanging their roles if necessary, let $S$ be the nonempty set of links carrying more total flow at $X$ than at another equilibrium $Z$. Some user sends more in total to $S$ at $X$. This user sends more to some $i$ in $S$ and less to some $j$ outside $S$. Its marginal on $i$ strictly increases from $Z$ to $X$, whereas its marginal on $j$ weakly decreases. This contradicts (1) at $X$ on $i$ and at $Z$ on $j$.

## Balancing the loads

Define the average individual marginal and the social marginal on a link at load $s$ by

$$
A_j(s)=f_j(s)+(s/K)f'_j(s),\qquad
B_j(s)=f_j(s)+s f'_j(s).
$$

Each $A_j$ is continuous and strictly increasing. Choose nonnegative $y_j$ summing to $T$ and a level $a$ such that

$$
A_i(y_i)=a\quad (y_i\gt0),\qquad A_j(0)\ge a\quad(y_j=0).
\tag{2}
$$

Indeed, clip the level to $[A_j(0),A_j(T)]$ before applying the inverse of each $A_j$ on $[0,T]$. As the level runs from $\min_j A_j(0)$ to $\min_j A_j(T)$, the continuous sum runs from zero to at least $T$. At a level giving total $T$, no upper clipping is needed. Giving every user $y_j/K$ on link $j$ satisfies (1). This proves existence for the symmetric split and fixes its aggregate loads by uniqueness.

## The price comparison

Consider any equilibrium $X$ of total demand $T$. If $p_i\le p_j$, then $m_{ui}\le m_{uj}$ for every user. This follows from (1) if the user sends flow to $i$, and from $p_i\le p_j$ otherwise. Taking averages,

$$
p_i\le p_j\quad\Longrightarrow\quad A_i(x_i)\le A_j(x_j).
\tag{3}
$$

There is a reverse inequality for the social marginals when $x_j\gt0$. Take a user sending positive flow to $j$. By (1) this user's marginal on $j$ is at most its marginal on $i$. For every other user $v$, we have $X_{vj}g_j\le X_{vi}g_i$, trivially if $X_{vj}=0$, and otherwise by (1) and $p_i\le p_j$. Adding gives

$$
p_i\le p_j,\quad x_j\gt0
\quad\Longrightarrow\quad B_j(x_j)\le B_i(x_i).
\tag{4}
$$

Suppose $x\ne y$. There must be both gains and losses in going from $x$ to $y$. For any $i$ gaining flow and $j$ losing flow, (2) gives

$$
A_i(x_i)\lt A_i(y_i)\le A_j(y_j)\lt A_j(x_j).
$$

Thus $p_i\lt p_j$ by (3), and $B_j(x_j)\le B_i(x_i)$ by (4). Subtracting the largest social marginal among losing links from every marginal preserves the sum below by conservation and makes every summand nonnegative. Therefore

$$
\sum_j B_j(x_j)(y_j-x_j)\ge0.
$$

For $s,t\ge0$ the excess of $t f_j(t)$ over its tangent at $s$ is

$$
s[f_j(t)-f_j(s)-f'_j(s)(t-s)]+(t-s)[f_j(t)-f_j(s)].
$$

This is nonnegative and is strictly positive for $t\ne s$. Summing at $s=x_j,t=y_j$ proves $C(y)\gt C(x)$ whenever the loads differ. This proves the theorem.

## All maximizing demand vectors

Let $S=\lbrace j:y_j\gt0\rbrace$ and put $b_j=1/f'_j(y_j)$ on $S$ and $b_j=0$ elsewhere. Define

$$
H=\sum_j b_j,\qquad r(d)=\frac{d-T/K}{H}.
$$

Here $H\gt0$. A vector of nonnegative demands summing to $T$ attains the maximum at equilibrium **if and only if** every one of its demands $d$ satisfies

$$
y_j/K+r(d)b_j\ge0\quad(j\in S),\qquad
a+r(d)\le f_j(0)\quad(j\notin S).
\tag{5}
$$

These are linear inequalities in a single demand. Equivalently every user must lie in the same closed interval, intersected with the feasible demand range. Its endpoints before intersection are

$$
T/K+H\left(\max_{j\in S}f_j(y_j)-a\right),\qquad
T/K+H\left(\min_{j\notin S} f_j(0)-a\right).
$$

Omit the upper bound if all links are active.

For necessity the maximizing loads must be $y$. Every two links have their individual marginal costs ordered in the same direction for all users, by the argument for (3). Thus when their averages agree they agree user by user. Even a weak order between the averages holds user by user, since the reverse order with one strict comparison would reverse the averages strictly. On active links each user's marginal is therefore a common value $a+r_u$, no greater than any inactive entry price. Subtracting (2) gives $X_{uj}=y_j/K+r_u b_j$ on active links, and both sides vanish on inactive links. The row sum forces $r_u=r(d_u)$. This proves (5), including for users with zero demand.

Conversely define $X_{uj}=y_j/K+r(d_u)b_j$. The first condition in (5) gives nonnegativity. The row sums are $d_u$, and the column sums are $y_j$ since the shifts sum to zero. Each user's marginal on active links is $a+r(d_u)$, which by the second condition is at most every inactive entry price. Hence (1) holds. The construction attains the maximum, and uniqueness of the loads at fixed demands gives the same cost at any equilibrium for those demands.
