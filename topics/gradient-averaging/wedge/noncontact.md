# Three gradients with one noncontact

Continuation of [three.md](three.md), for the same step interval $[1,2]$. [Independent review](review.md). No novelty or formal verification claim.

**Claim.** If $1\le h_i\le2$, any hypothetical obstruction above the Huber benchmark must have at least four distinct gradients.

Suppose on the contrary that there are at most three distinct gradients. As before the gradients form a noncollinear triangle in a plane through zero, the initial and terminal gradients are contacts, and equal gradients have the same slack $v$ by interpolation. The support comparisons now use scores $g\cdot y-v_g$. By [three.md](three.md) we may assume one label $C$ has $v_C=V>0$. A positive terminal incoming mass from $\star$ excludes any tie between $C$ and $k$ at $y_N$. Indeed if $I_{NC}=0$, then $q_N=0$ gives $\sum_i\lambda_{iN}I_{iC}=0$, contradicting $I_{*C}=V>0$.

A switch between distinct gradients of equal norm must have step two and ties both scores at both ends. No step can keep the landing gradient immediately afterwards. These facts follow exactly as in [three.md](three.md), since the offsets cancel when taking differences of the scores. If all norms coincide, the last switch to $k$ therefore comes from a second contact, which we label $A$. In that case the initial gradient may be $A$ or $k$. Otherwise the initial gradient $A$ has larger norm than $k$ by monotonicity. Here $C$ cannot have norm equal to $k$ or the last switch would be from $C$ to $k$. Thus in the unequal case $\Vert A\Vert \ge\Vert C\Vert >\Vert k\Vert $.

Normalize and orient $k=(1,0)$, $A=(a,H)$ with $H\ge0$ and $C=(b,J)$. Since $A,k$ are contacts with supporting vectors having positive first component, $H>0$. The first coordinates $a,b$ cannot both be at least one, by the benchmark estimate. Put $z=b+(1-a)J/H$. The linear functional with coordinate vector $(1,(1-a)/H)$ takes values $1,z,1$ on $A,C,k$. A triple tie of their scores necessarily gives $z>1$, since the supporting vector then has positive first coordinate and $V>0$.

First suppose $\Vert A\Vert >\Vert C\Vert >1$. The runs are consecutive $A,C,k$. The two equal-norm cases are treated after that argument.

## A row of the reduced Hessian

Write $D=1/(2U)$, $\alpha=\psi_A$, and $X=x_0=D(\alpha A+(1-\alpha)k)$ since $\psi_C=0$. Let $p,q$ be the first two runs' step sums. Write $t,t'$ for the excess of the respective last step over one and $R=p-t$, $R'=q-t'$. Write the flow on distinct labels as follows.

| Pair | Forward | Reverse |
| --- | --- | --- |
| $A,C$ | $l$ | $r$ |
| $A,k$ | $u$ | $s$ |
| $C,k$ | $v$ | $w$ |

We have $r+v=l+w$. The diagonal test ensures $l>0$ since the first occurrence of $C$ must have an incoming arc from an earlier site. Every outgoing arc of $A$ to a different label must be at the last $A$, and every $C\to k$ arc at the last $C$, by the strict norm decreases. Put $Y=X-RA$ and $Y'=X-p A-R'C$ at those two last sites. An arc $C\to A$ can only tie at the end, or ties throughout the run. Indeed a tie at $Z=X-p A-L C$ gives

$$
0=(A-C)\cdot(Y-Z)=t(A-C)\cdot A+L(A-C)\cdot C.
$$

Thus $(A-C)\cdot C\le0$, and any tie persists to the last $C$ by interpolation. Denote the weighted mean $L$ over these arcs by $L_r$. For $k\to C$ use $W=X-pA-qC-L_w k$ with $L_w$ the analogous weighted mean along $k$, each coefficient being one plus the sum of steps earlier within its run. When a flow is zero choose the corresponding coefficient arbitrarily in $[1,R']$ or in the analogous interval on $k$.

Restrict the dual form to one vector variable per label as in [three.md](three.md), then eliminate the start. In the Hessian $M$ on the labels, the row at $C$ is

$$
M_{CA}=lt-rL_r-sq,\qquad
M_{CC}=2(rL_r+vR'-wq),\qquad
M_{Ck}=q(1+w+s)-vR'-wL_w. \tag{1}
$$

These follow by collecting the terms in $C$. Eliminating $X$ changes none of them since $\psi_C=0$. The matrix is positive semidefinite and kills both coordinate vectors. Equivalently, it kills $(1,z,1)$ with $z=b+(1-a)J/H$ and $(H,J,0)$, in label order $A,C,k$.

The number $z$ compares $C$ to $A$ and $k$ on their tie line. If $z\le1$, the tie $C\cdot Y=A\cdot Y+V$ forces $J>H$. Indeed $Y$ has slope at least $(1-a)/H$ because $A$ supports there over $k$, and the difference between the unshifted scores of $C$ and $A$ is positive there. Also $z\le1$ precludes triple ties.

## Excluding $w=0$

If $w=0$ then the row sum in (1) is $q+lt+rL_r+vR'>0$. Since $M_{CC}\ge0$ and this row kills $(1,z,1)$, we have $z<1$. Thus $J>H>0$ and there are no triple ties. In particular $u=0$ because $Y$ ties $A$ with $C$. Net flow to $k$ gives $v>0$, so $r=0$ by the tie at $Y'$ with $k$. Now $M_{CC}=2vR'>0$ and the transverse kernel equation forces $M_{CA}<0$, hence $s>0$.

The arc $k\to A$ gives $a\ge1$ by comparison with the final site. Thus $b<1$. Since $C$ supports over $k$ at $Y'$, the transverse component of $Y'$ is positive. This gives $D\alpha-p>0$ since $Y'=(D\alpha-p)A+D(1-\alpha)k-R'C$. But now

$$
V=(C-A)\cdot Y=(D\alpha-R)(C-A)\cdot A+D(1-\alpha)(b-a)<0,
$$

a contradiction.

## Excluding $w>0$

Choose a reverse site $i$ with an arc from $k$ to $C$ on the final run. Then $I_{iC}=0$ and $0<I_{NC}=(\sum_{j=i}^{N-1}h_j)(b-1)$ since the displacement is parallel to $k$. Thus $b>1$, whence $a<1$ and $s=0$.

Suppose first $v=0$. Then net flow to $k$ requires $u>0$, so $Y$ ties all three. Also $r=l+w$, giving $M_{CA}=lt-rL_r<0$ by $t\le1\le L_r$. Positive semidefiniteness and $M_{CA}H+M_{CC}J=0$ force $J>0$. The two sites $Y$ and $W$ tie $C$ with $k$, so

$$
0=(C-k)\cdot(Y-W)=t(C-k)\cdot A+q(C-k)\cdot C+L_w(b-1). \tag{1a}
$$

This requires $b>1$ and $a<0$ since $H,J>0$ and $(C-k)\cdot C>0$. For $b>1$ only the first $k$ can tie $C$, so $L_w=1$ and $M_{Ck}=q+w(q-1)>0$. But the row must be proportional to $(J,-H,bH-aJ)$, the vector perpendicular to both coordinate vectors. Its first and last entries would have the same sign, contrary to $M_{CA}<0<M_{Ck}$.

It remains to consider $v>0$. Now $Y'$ and $W$ tie $C$ with $k$. Since $Y'-W=t'C+L_w k$, we have $t'(C-k)\cdot C+L_w(b-1)=0$. This is impossible since $t'\ge0$, $(C-k)\cdot C>0$, $L_w>0$ and $b>1$.

## All three norms equal

The first switch follows a run of one contact label, and thereafter every step switches labels with step size two. Any appearance of three different labels on consecutive visits forces a triple tie at the middle one. Such a lifted vector is unique because the gradients are affinely independent. Also, at a switch $E\to F$,

$$
u_i-u_{i+1}=F\cdot(E+F)=1+E\cdot F>0,
$$

where equality to zero would force antipodal gradients tying with positive scores, which is impossible. Hence there is precisely one transition between alternating pairs. Since $C$ is absent from the final pair, the first alternating pair is $E,C$ for some contact $E$, starting with $E$. The triple tie occurs at an $E$ and gives $z>1$.

All finite arcs going between $C$ and a different label start between the first switching site and the triple tie, inclusive. Indeed before the first switching site $E$ strictly beats $C$ by taking earlier points on its run. After the triple tie the scores of $A,k$ agree, and a tie also with $C$ would repeat the triple tie. Number the sites in this interval by $j=0,1,\dots$ starting at the first switching site. In the scalar dual form with all three label variables equal to one, the displacement $X-y_i$ is $R+2j$ for a common $R$. With only $C$ equal to one and the other two zero, it is $j$. The latter follows by counting the earlier odd positions, each taking step two, and adding one at a current odd position.

Consequently the Hessian on the three labels satisfies

$$
(M\mathbf1)_C=\sum_{i:g_i=C} h_i+M_{CC}>0.
$$

For detail, the term $-k\cdot y_N$ contributes the step sum on the right to the row sum. Each arc $i\to l$ to or from $C$ contributes $\lambda_{il}(\mathbf1_{g_i=C}-\mathbf1_{g_l=C})(R+2j)$ to that row sum and the same expression with $2j$ in place of $R+2j$ to the diagonal. The $R$ terms cancel by balance at $C$, which gets no injection. Elimination of $X$ leaves this row unchanged. Since $(1,z,1)$ is in the kernel with $z>1$, the positive row sum contradicts $M_{CC}\ge0$.

## Two alternating gradients of equal larger norm

It remains to exclude $\Vert A\Vert =\Vert C\Vert >1$. This is the one case where alternating positions may be followed by a long plateau of the terminal gradient. The idea is to use the sum and difference of $A,C$ as orthogonal coordinates in the dual matrix. In the lifted point formula the coefficient of the difference stays constant through all the switches. We will see that a reverse arc from the plateau is required and the length of the plateau must be at most $1/2$.

Write

$$
L=(A+C)/2,\qquad d=(A-C)/2,\qquad k=\xi L+\eta d.
$$

These are orthogonal nonzero vectors $L,d$ since the two gradients tie at positive score. Let $r$ be one plus the sum of the steps before the first switch. Starting with the site that makes that switch and ending with the last nonterminal label, the gradients are alternately $A,C$, with lifted vectors

$$
Y_j=X-(r+2j)L-rd,\qquad 0\le j\le m.
$$

Here $m\ge1$ is the number of switches between the two labels, $X=x_0$, and each of these sites ties $A,C$. The last such gradient is $L+\epsilon d$, $\epsilon=(-1)^m$. Write $1+t$ for the step from that site to the first $k$, $0\le t\le1$, and $T$ for the sum of the steps on the final $k$ run. Put $R=r+2m$. The lifted points on that run are

$$
X-(R+t)L-(r+\epsilon t)d-P_i k,\qquad 1\le P_i\le 1+T.
$$

Here $P_i$ is one plus the sum of steps earlier in that run. There is positive flow from the two larger gradients to $k$, since the initial label gets a positive injection. No site before $Y_0$ can tie $k$, by strict norm decrease to $k$ and the support of $A$ at $Y_0$. Thus there is a triple tie at some $Y_j$. There $d\cdot Y_j=-V/2<0$, $L\cdot Y_j>V/2$, and $(A-k)\cdot Y_j=0$. Consequently $1-\xi=\theta(1-\eta)$ for $\theta=V/(2L\cdot Y_j)\in(0,1)$. If $\eta\ge1$ then $\xi\ge1$, impossible since $\Vert k\Vert <\Vert A\Vert $. Thus $\eta<\xi<1$. The difference between the scores of $A$ and $k$ decreases strictly with $j$, by $2(1-\xi)\Vert L\Vert ^2$ per switch. All forward flow to $k$ therefore comes from $Y=Y_m$ and this is the triple tie.

### The needed reverse arc

Write $\alpha=\psi_A$, $\beta=\psi_k=1-\alpha$, both positive. Let the total flow from the final run back to the two larger labels be $\rho$, so the flow in the other direction is $\alpha+\rho$. In the Hessian $M$ after eliminating $X$ use coordinates $L,d,k$. Write $M_{Ck}$ for the entry in the original coordinates $A,C,k$. Since the kernel contains $(1,0,\xi)$ and $(0,1,\eta)$ in the new coordinates,

$$
M_{Ck}=(M_{Lk}-M_{dk})/2=-(\xi-\eta)M_{kk}/2\le0.
$$

Direct expansion gives

$$
M_{Ck}=m\beta+\frac{1-\epsilon}{2}t(1+\rho)-
\sum_{i\to j:  g_i=k, g_j=C}\lambda_{ij}P_i.
$$

Indeed the terminal displacement contributes $m+(1-\epsilon)t/2$ and the outgoing arcs to $k$ contribute $-m(\alpha+\rho)$. The reverse arcs contribute the displacement term $\rho(m+(1-\epsilon)t/2)$ and the displayed negative sum. No other term contributes. Thus a reverse arc to $C$ exists. In particular $T\ge1$, since there is no terminal outflow. Comparing with the terminal support gives $b\ge1$, hence $a<1$ and there is no reverse arc to $A$.

At a reverse site the score of $C$ ties that of $k$ as at $Y$. Hence

$$
(C-k)\cdot\big(t(L+\epsilon d)+P_i k\big)=0. \tag{2}
$$

If $b=1$, the slope of $Y$ is $(1-a)/H>0$ and $(C-k)\cdot Y=V>0$ gives $J>0$. Equation (2) then forces $t=0$ whichever label is last. But $y_N=Y-(1+T)k$ would favor $A$ over $k$. Therefore $b>1$. All reverse flow must start at the first $k$, with $P_i=1$. Equation (2) now forces $t>0$ and $\epsilon=1$, since $(C-k)\cdot C>0$.

In particular $t+\eta>0$. Indeed put $E=(1-\xi)\Vert L\Vert ^2>0$, $F=(1+\eta)\Vert d\Vert ^2$. Equation (2) gives $F-E=(b-1)/t>0$ and $E(t+\xi)=F(t+\eta)$. Therefore $(F-E)(t+\eta)=E(\xi-\eta)>0$.

### A bound on the terminal step sum

Set

$$
s=\alpha/\beta,\quad P=\rho/\beta,\quad Q=M_{kk}/\beta,\quad
x=D\alpha,\quad D=1/(2U),\quad C_0=t(1+s+P).
$$

Here $P$ is a scaled mass, distinct from the coefficients $P_i$ on the terminal run. The five entries of the Hessian needed below are

$$
\begin{aligned}
\xi^2 Q &=2Rs-2tP-sx, & \eta^2 Q &=2rs+2tP-sx,\\
-\xi Q &= R-x+C_0-P, & -\eta Q &= r-x+C_0+P,\\
Q &=(1+s)(1+2T)+2P-x/s.
\end{aligned} \tag{3}
$$

For clarity, before eliminating $X$ the homogeneous quadratic restricted to one variable per gradient is

$$
\begin{aligned}
U\Vert X\Vert ^2-\tfrac12\Vert k\Vert ^2-k\cdot y_N
&+(\alpha+\rho)(k-A)\cdot Y+\rho(C-k)\cdot(Y-t A-k)\\
&+\sum_{i\to j\text{ between }A,C}\lambda_{ij}(g_j-g_i)\cdot y_i .
\end{aligned}
$$

Every arc in the last line starts at one of the $Y_j$ because the earlier $A$ sites cannot tie $C$. Each contributes only to terms involving $d$, and the coefficient of $d$ in each $Y_j$ is $-r$. The sum of the signed gradient differences $g_j-g_i$ here with their weights is $2\rho d$, by flow balance at $C$. Thus these arcs together contribute $-4r\rho$ to the $dd$ Hessian entry. Eliminating $X$ subtracts $D\Vert \alpha(L+d)+\beta k\Vert ^2/2$. Expanding and dividing by $\beta$ gives (3) for the $LL,dd,Lk,dk,kk$ entries in order, using the two kernel vectors above.

The differences in the first and second rows of (3) give

$$
(\xi^2-\eta^2)Q=4ms-4tP,\qquad
(\xi-\eta)Q=2(P-m).
$$

Writing $p=s+\xi$, $q=s+\eta$ yields $(p^2-q^2)Q=4P(s-t)$. Also $((t+\xi)^2-(t+\eta)^2)Q=4m(s-t)$. Since $t+\eta>0$ and $Q\ge0$, we have $s\ge t$ and $p>q>0$.

Let $Z=Q+x/s$. Adding the first two equations of (3) and using the sum of the next two gives

$$
Z=\frac{2C_0}{s}+Q\frac{p^2+q^2}{2s^2}.
$$

Define $A_0=P/(1+s+P)$ and $z_0=Z/(1+s+P)$. The preceding formulas imply

$$
z_0=\frac{2t}{s}+\frac{2(s-t)A_0}{s^2}\frac{p^2+q^2}{p^2-q^2}. \tag{4}
$$

On the actual trajectory $X=D(\alpha A+\beta k)$, the coefficients of $Y=X-RL-rd$ along $L,d$ are respectively $x-R+\xi x/s=C_0-P+\xi Z$ and $x-r+\eta x/s=C_0+P+\eta Z$ by (3). The former is positive and the latter negative by the triple tie. Dividing by $1+s+P$ gives

$$
t-A_0+\xi z_0>0,\qquad t+A_0+\eta z_0<0.
$$

Suppose $z_0>2$. Then (4) gives $s>t$. Put $w=sz_0-t>2s-t$. The two strict signs give $p z_0>w+A_0$, $q z_0<w-A_0$. Hence

$$
\frac{p^2+q^2}{p^2-q^2}<\frac{w^2+A_0^2}{2wA_0}.
$$

To see this, use $q/p<(w-A_0)/(w+A_0)$ and the increasing function $(1+h^2)/(1-h^2)$ for $0<h<1$. Substituting into (4) gives $s(w-t)<(s-t)(w^2+A_0^2)/w$, or $tw(w-s)<(s-t)A_0^2$. Since $\eta>-t$, the second strict sign gives $A_0<t(z_0-1)<tw/s$. It follows, using $t(2s-t)\le s^2$, that

$$
\frac{w-s}{w}<\frac{(s-t)t}{s^2}
\le\frac{s-t}{2s-t},
$$

contradicting $w>2s-t$. Therefore $z_0\le2$. The last line of (3) now yields

$$
(1+s)(1+2T)+2P=Z\le2(1+s+P),
$$

or $T\le1/2$, contradicting $T\ge1$. This finishes the equal-norm case.

## Algebra check

With Python 3.10 or later and assertions enabled, run

```sh
python3 -B check_rows.py
```

Expect `PASS. Initial, strict, alternating and reduced polynomial identities.` The [script](check_rows.py) expands the first-run formulas in [three.md](three.md), the strict case row (1), the five Hessian entries in (3) and the algebraic identities leading to (4). The support arguments, choice of coordinates, and sign estimates remain on paper.
