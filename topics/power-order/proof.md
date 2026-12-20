# Local precedence determines universal order under power completion costs

## The claim

Each job $k$ has processing time $p_k\gt0$ and weight $w_k\ge0$. A schedule is a list, processed in order without gaps. Its cost from time $t$ is the sum of $w_k f(C_k)$ over occurrences, where $C_k$ includes $t$ and all processing times through that occurrence. Here $f(x)=x^\beta$ for any fixed $\beta\gt0$. A block permutation preserves the start time of its suffix.

Fix two jobs $i,j$ with processing times $a,b$ and weights $u,v$, respectively. Write $ij$ for concatenation. The **local** condition is that $ij$ strictly beats $ji$ at every $t\ge0$. In symbols,

$$
v[f(t+a+b)-f(t+b)]\lt u[f(t+a+b)-f(t+a)].
$$

The **global** condition is that for all lists $A,B,C$ the list $AjBiC$ admits a strictly cheaper permutation at time zero. Equivalently every optimal schedule puts $i$ before $j$ whatever other jobs are present. Occurrences may be distinguished even if their parameters coincide.

**Theorem.** The two conditions are equivalent. Moreover, for $0\lt\beta\lt1$ and $a\gt b$, if the displayed inequality holds at the start time $t$ of a particular block $jBi$, at least one of $Bij$ and $iBj$ is strictly cheaper there.

This is Conjecture 1 of Bansal, Dürr, Thang and Vásquez, with the strict comparison in their equation (2). Their Theorems 1 and 2 cover the shorter-first and convex cases. The essential new case is the longer job first under a concave power, without the extra weight restriction of their Theorem 3.

## Global implies local

At time zero test the two jobs alone. For $t\gt0$ put a job of duration $t$ before $ji$. Let $m=\min(a,b)$ and let $P$ be the cost of $ji$ from time $t$. Give the first job weight $P/[f(t+m)-f(t)]$. Any delay of this job costs at least $P$ extra, and all other costs are nonnegative. Hence a strictly cheaper permutation must leave this job first and reverse $ji$. This proves the local comparison. A still larger weight also works.

For the converse fix a block $jBi$ starting at $t$. Write $y=t+\sum_{k\in B}p_k$ and $T=y+a+b$. If $B$ is empty the assertion is immediate. Otherwise $y\gt t$. A job in $B$ has original completion time $s+b$, where $s$ is the time it would finish if $B$ started at $t$. In particular $0\lt s\le y$.

## A power increment ratio

Write $\Delta_c(s)=f(s+c)-f(s)$. For $a\gt b$, the ratio $R(s)=\Delta_a(s)/\Delta_b(s)$ on $s\gt0$ is nondecreasing for $0\lt\beta\lt1$ and nonincreasing for $\beta\ge1$. Indeed put

$$
S(r)=\frac{1-r^\beta}{1-r},\qquad 0\le r\lt1.
$$

This positive secant slope decreases weakly in $r$ for a concave power and increases weakly for a convex one. Direct differentiation gives

$$
\frac{d}{ds}\log\Delta_c(s)=\frac{\beta}{s}
\left(1-\frac{1}{S(s/(s+c))}\right).
$$

Subtract the expressions for $c=a,b$ to obtain the claim.

## The longer job under concave costs

Let $a\gt b$ and $0\lt\beta\lt1$. Put

$$
K(s)=1-\frac1{R(s)}=\frac{f(s+a)-f(s+b)}{f(s+a)-f(s)}.
$$

This function is nondecreasing and lies in $(0,1)$. Average the costs of $Bij$ and $iBj$ with weights $K(y)$ and $1-K(y)$. For every job in $B$,

$$
K(y) f(s)+(1-K(y))f(s+a)\le f(s+b).
$$

Indeed the expression on the left decreases with the weight on $f(s)$ and equality holds at $K(s)$. Thus the combined contribution of $B$ does not increase. Job $j$ now finishes at $T$ in both alternatives. The averaged penalty before weighting for $i$ becomes

$$
f(t+a)+K(y)[f(y+a)-f(t+a)].
$$

The required estimate is

$$
K(y)[f(y+a)-f(t+a)]
\le
\frac{f(t+a)-f(t+b)}{f(t+a+b)-f(t+b)}
[f(T)-f(t+a+b)].
\tag{1}
$$

To see why it suffices, subtract the resulting upper bound on the averaged penalty of $i$ from $f(T)$. The saving including the weight is at least

$$
u[f(T)-f(t+b)]\frac{f(t+a+b)-f(t+a)}{f(t+a+b)-f(t+b)}.
$$

By the strict local comparison at $t$ this exceeds the extra cost $v[f(T)-f(t+b)]$ for $j$. The average improves strictly, so at least one actual permutation does too.

### Proof of (1)

For $0\lt x\lt z$ define the logarithm of the secant slope

$$
h(x,z)=\log\frac{f(z)-f(x)}{z-x},\qquad q=1-\beta.
$$

Its partial derivatives satisfy

$$
h_1(x,z)\le h_2(x,z)\le-\frac q{2z},
\qquad
h_1(x,z)+h_2(x,z)\ge-\frac q{2x}-\frac q{2z}.
\tag{2}
$$

Indeed $h_1=1/(z-x)-f'(x)/(f(z)-f(x))$ and $h_2=f'(z)/(f(z)-f(x))-1/(z-x)$. The first comparison follows from the bound of the mean of the convex function $f'$ by the average of its endpoint values. For the other two bounds substitute $r=z/x$ and clear positive denominators. Each is equivalent to

$$
F(r)=r^\beta(qr+1+\beta)-(1+\beta)r-q\ge0.
$$

We have $F(1)=0$ and $F'(r)=(1+\beta)[r^{\beta-1}(qr+\beta)-1]\ge0$, since concavity gives $r^q\le qr+\beta$.

For $0\le d\le b$, write $X=t+a+d$ and $Y=y+a+d$. Consider

$$
H(d)=h(X,Y)-h(t+b,X)-h(y+d,y+a).
$$

All three intervals have positive lengths and positive left endpoints, including at $d=0,b$. Applying (2) gives

$$
H'(d)\ge -\frac q{2X}-\frac q{2Y}+\frac q{2X}+\frac q{2(y+a)}\ge0.
$$

Hence $H(0)\le H(b)$. Exponentiating and cancelling the lengths gives

$$
\frac{f(y+a)-f(t+a)}{[f(t+a)-f(t+b)][f(y+a)-f(y)]}
\le
\frac{f(T)-f(t+a+b)}{[f(t+a+b)-f(t+b)][f(y+a)-f(y+b)]}.
$$

This is precisely (1).

## The shorter or equal job

Suppose $a\le b$. Average $iBj$ with weight $c$ and $ijB$ with weight $1-c$, taking $c=1$ if $u\ge v$ and $c=u/v$ otherwise. Each job of $B$ satisfies

$$
c f(s+a)+(1-c) f(s+a+b)\le f(s+b).
$$

For $c=1$ this is monotonicity. Otherwise it follows from local precedence at $s$. For the two distinguished jobs the saving is the strict adjacent saving at $t$ plus the nonnegative term $(u-cv)[f(T)-f(t+a+b)]$. Thus some permutation improves.

## The longer job under convex costs

Assume $a\gt b$ and $\beta\ge1$. Local precedence implies $u\ge va/b$. For example take $t=1/h$, multiply by $h^\beta$ and compare right derivatives at $h=0$, where both rescaled sides vanish. We will also use, for $0\le x\lt z$,

$$
R(z)[f(z+b)-f(x+b)]\le\frac ab[f(z+a)-f(x+a)].
\tag{3}
$$

Indeed the expression

$$
c\frac{f(z+c)-f(x+c)}{\Delta_c(z)}
=(z-x)\frac{S((x+c)/(z+c))}{S(z/(z+c))}
$$

is nondecreasing in $c\gt0$ by monotonicity of $S$. Compare $c=b,a$.

For a prefix $P$ of $B$ write $z=t+\sum_{k\in P}p_k$ and let $F(P,r)$ be its cost from $r$. Put

$$
G_j(P)=v[f(z+b)-f(t+b)]-[F(P,t+b)-F(P,t)]
$$

and similarly $G_i(P)$ using $u,a$. If any $G_j(P)\lt0$, moving $j$ past $P$ improves the original schedule. So assume $G_j(P)\ge0$ for all prefixes.

We claim $G_i(P)\ge R(z)G_j(P)$ for every nonempty prefix. When appending the last job of weight $w$, write $x$ for its start time in the prefix computed from $t$, so it ends at $z$. The changes in $G_i,G_j$ are

$$
u[f(z+a)-f(x+a)]-w\Delta_a(z),\qquad
v[f(z+b)-f(x+b)]-w\Delta_b(z).
$$

The first is at least $R(z)$ times the second by (3) and $u\ge va/b$. The two quantities $G_i,G_j$ start at zero. In the induction step replace the previous factor $R(x)$ by $R(z)\le R(x)$ using nonnegativity of $G_j$ on the previous prefix. This proves the claim.

In particular $G_i(B)\ge G_j(B)$ since $R(y)\ge1$. The saving from $jBi$ to $iBj$ equals $G_i(B)-G_j(B)$ plus the strict adjacent saving at $y$. It is positive.

In all cases one permutation of the block alone suffices. Keeping the original prefix and suffix proves global precedence.
