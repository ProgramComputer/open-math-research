# Excluding a triangle of contact gradients

Partial result for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). [Independent review](review.md). No novelty or formal verification claim. I use [the variation note](../dual/variation.md) and [the terminal contact argument](../dual/terminal.md). A contact is a finite site with $v_i=g_i\cdot y_i-u_i=0$.

**Proposition.** Suppose $1\le h_i\le2$ throughout. If $U>B$ then no unrestricted endpoint maximizer satisfies all the suffix inequalities, has at most three distinct gradients, and has every site a contact.

This excludes in particular every proposed three-gradient obstruction from a projection objective $f(x)=\max_{g\in C}(x\cdot g-\Vert g\Vert ^2/2)$ with $0\in C$ compact and convex. A maximizing $g$ there satisfies $u=g\cdot y$ by direct substitution.

## Geometry and chronological order

Assume such an obstruction. Its gradients have rank at least two, with zero in their affine hull. Thus they form a noncollinear triangle in a plane through zero. Every point lies in that plane since the initial point is a linear combination of gradients. Dilate vectors and values so $k=g_N=(1,0)$ and $k\cdot y_N=c>0$. This preserves all homogeneous identities, including stationarity with multiplier $U$. For $i<N$ the vector $y_i$ lies on $[x_i,x_{i+1}]$, so its first coordinate is at least $1+c$. At every finite site $i$, the linear functional $g\mapsto y_i\cdot g$ takes its maximum over the three gradients at $g_i$. Each positive finite arc $i\to j$ gives equality with $g_j$. In particular a single lifted site cannot tie three gradients.

The transverse coordinates of the gradients are distinct, since the one with smaller first coordinate at a common transverse coordinate could never maximize. Order them by transverse coordinate. The middle point lies strictly above the linear interpolation of the other two in the first coordinate, by taking its own supporting functional. The extreme points therefore cannot tie for a maximum.

Adding interpolation between consecutive sites gives

$$
2h_i(\Vert g_i\Vert ^2-g_i\cdot g_{i+1})\ge2\Vert g_i-g_{i+1}\Vert ^2,
$$

hence $h_i(\Vert g_i\Vert ^2-\Vert g_{i+1}\Vert ^2)\ge(2-h_i)\Vert g_i-g_{i+1}\Vert ^2$. At a change of gradient with equal norms, equality holds, $h_i=2$, and both sites tie the two gradients. All ties of these two gradients are on a single ray because the plane has dimension two. The equation $y_i-y_{i+1}=g_i+g_{i+1}$ does **not** require that the two lifted sites coincide.

After a change to a different gradient of equal norm, there cannot be an immediate step retaining that gradient. Indeed if $E,F$ are distinct with equal norms and $Y$ ties them, then $(F-E)\cdot(Y-hF)<0$ for $h>0$.

Choose an optimal dual without terminal outflow. There is no return to the minimizer. Injections into the initial and terminal sites are strictly positive. All three gradients cannot have equal norm, since after the first change every step would change gradient and the first appearance of a third label would force a triple tie at the preceding site.

The first gradient, called $A$, has strictly larger norm than the other two. Indeed if two initial gradients of the same norm occur before reaching the smaller final norm, after the first switch between them every site of that norm ties both. It cannot also send flow to $k$. Earlier sites before that first switch cannot tie $k$ either, since $(A-k)\cdot A>0$ and the final site of the first run strictly prefers $A$ over $k$. This precludes net flow to $k$ from those two initial gradients, contradicting positive injection at the initial site.

Write $B'$ for the third gradient, so $\Vert A\Vert >\Vert B'\Vert \ge1$. After the initial run of $A$, if $\Vert B'\Vert >1$ there is one run of $B'$ followed by the terminal run of $k$. If $\Vert B'\Vert =1$ the other two labels may alternate, and every site from the first switch between them onwards ties them.

## Two first-run identities

Suppose all finite arcs crossing the initial run are incident with one other gradient $C\in\lbrace B',k\rbrace $. Put $\delta=A-C$. Let $\alpha>0$ be the total injection there, $\rho$ the reverse flow from $C$, and $\lambda=\alpha+\rho$ the outgoing flow to $C$. Since $\delta\cdot A>0$, only the last site of the run can send such flow. Write $p$ for the sum of the steps in this run, $R$ for one plus the sum before the last step there, and $t=p-R$. Thus $0\le t\le1\le R$. The outgoing lifted site is $Y=X_0-RA$ with $X_0=x_0$ and $Y\cdot\delta=0$.

Restrict the homogeneous dual form to one vector variable per distinct gradient. Write $D=1/(2U)$, $w_0=\sum_E\psi_E E$, where $\psi_E$ is the total injection at label $E$, and $w_1=w_0-\alpha\delta$. Then $X_0=Dw_0$. The dual form is

$$
U\Vert X_0\Vert ^2-\tfrac12\Vert k\Vert ^2-k\cdot y_N+
\sum_{i,j\text{ finite}}\lambda_{ij}(g_j-g_i)\cdot y_i.
$$

Differentiating in $A$ at fixed $X_0$ gives

$$
0=-\lambda Y+\rho Z+(\lambda R-\rho p)\delta+p w_1, \tag{1}
$$

where $Z$ is the weighted mean of the lifted sites sending reverse flow, or zero if there is none. The $p w_1$ term includes the shifts of all later lifted sites by $-pA$ with the contribution $-\rho p\delta$ displayed separately. Equivalently, for sites outside the initial run, the sum of outgoing weighted gradient differences is $k-w_0+\lambda\delta$ by balance. Including $-k\cdot y_N$ gives $p(w_0-\lambda\delta)=p(w_1-\rho\delta)$. Taking the inner product with $\delta$ and using $Z\cdot\delta=0$ yields

$$
D\lambda t\Vert \delta\Vert ^2=pR  A\cdot\delta.
$$

After eliminating $X_0$ the diagonal coefficient of the Hessian in $A$ is $2(\lambda R-\rho p)-D\alpha^2\ge0$. Substituting the preceding equality gives

$$
(D\alpha-p)^2+p(2R-p)+2pR \frac{C\cdot\delta}{\Vert \delta\Vert ^2}\le0. \tag{2}
$$

In particular $C\cdot\delta\le0$. Equality forces $p=2R$, $D\alpha=p$, and then $D\lambda=p$ by the preceding identity. Thus $\rho=0$ at equality.

When $\rho=0$, equation (1) also gives

$$
(2R-D\alpha)\delta=(D-p/\alpha)w_1-R C,\qquad D\alpha>p. \tag{3}
$$

For the strict inequality note that $X_0=D(w_1+\alpha\delta)=Y+RA$ and $\delta\cdot Y=0$. Thus $D w_1\cdot Y=\Vert Y\Vert^2+R A\cdot Y>0$. Taking the product in (3) with $Y$ gives $(D-p/\alpha)w_1\cdot Y=R C\cdot Y=Ru>0$, as required.

## The three possible middle labels

In the following, let $A=(a,H)$ and $B'=(b,J)$, reflecting the transverse axis whenever convenient.

**Middle $k$.** The two transverse coordinates have opposite signs. Only $k$ can exchange flow with $A$. Any reverse flow from $k$ requires $(A-k)\cdot k\ge0$. Indeed any earlier visit of $k$ tying $A$ must be in the final constant run of $k$, or in an initial run of $k$ before alternating with $B'$. In the latter case there is a later point on that same run tying $B'$ and strictly preferring $k$ over $A$. In the former case compare with the final site. In either case subtracting a positive multiple of $k$ cannot improve $A$ above $k$. Equation (2) rules out reverse flow.

Put $\beta=\psi_{B'}$. In the reduced scalar quadratic after eliminating $X_0$ the Hessian entry between $A$ and $B'$ equals $\beta(p-D\alpha)$. Indeed there are no arcs between them, and all arc terms involving $B'$ are later than $A$, with net outward flow $\beta$ to $k$. Thus the dependence on the initial displacement $-pA$ contributes $p\beta$, and eliminating $X_0$ contributes $-D\alpha\beta$. The transverse vector $(H,J,0)$ belongs to the kernel. Since $HJ<0$ and the diagonal is nonnegative, this off-diagonal entry must be nonnegative. By (3), $\beta=0$ and the $A$ diagonal also vanishes. Hence $D\alpha=2R$. The first point after $A$ has transverse component $(2R-p)H$ with $(2R-p)\ge0$.

Consequently every lifted site of $B'$ has transverse component strictly opposite in sign to $J$, since only gradients $B'$ and $k$ occur after $A$. Supporting $B'$ over $k$ with positive longitudinal component forces $b>1$. Thus $\Vert B'\Vert >1$ and the last two runs are consecutive $B',k$. Since $\beta=0$ the total flow between them is the same in each direction and positive by connectedness. Let this mass be $r$, let $q$ denote the sum of steps in the $B'$ run, $R'$ one plus the sum before its last step, and $t'=q-R'\ge0$. Forward flow to $k$ must be at the last site since $(B'-k)\cdot B'>0$. Differentiating the dual in $B'$ as in (1) yields

$$
0=-rY'+rZ'-rt'(B'-k)+q k,
$$

where $Y',Z'$ are respectively the lifted outgoing site and the weighted mean of reverse sites. The diagonal coefficient after eliminating $X_0$ is $-2rt'$ and must be nonnegative, so $t'=0$. Both $Y'$ and $Z'$ tie $B'$ and $k$. Taking the product with $B'-k$ therefore yields $q(b-1)=0$, a contradiction.

**Middle $A$.** Orient $0<H<J$. The two extremes $k,B'$ cannot tie, so $\Vert B'\Vert >1$ and the runs are $A,B',k$. Net flow from the first two runs to $k$ forces an arc $A\to k$. It leaves at the final site of $A$. In the notation above, its lifted vector $Y$ has slope $s=(1-a)/H$. Every lifted site $Y'$ of $B'$ has slope strictly greater than $s$ by the ordering and strict absence of triple ties. Thus $(A-k)\cdot Y'>0$. We have $Y-Y'=tA+R' B'$ for some $R'\ge1$. This implies $(A-k)\cdot B'<0$ since $t\ge0$ and $(A-k)\cdot A>0$.

If $s>0$, the inequality $(B'-k)\cdot Y<0$ gives $b<1-sJ<a$. Then

$$
(A-k)\cdot B'=(a-1)b+HJ>(a-1)a+H^2>0,
$$

a contradiction. If $s\le0$ then $a\ge1$ and the transverse component of $Y'$ is negative because $Y-Y'=tA+R'B'$. Supporting $B'$ over $k$ forces $b>1$. Now every gradient has longitudinal component at least one. The interpolation bound $f_N\le k\cdot x_0-(\sum h_i+1/2)\Vert k\Vert ^2$ before dilation gives $U\le B$, another contradiction.

**Middle $B'$.** Orient $0<J<H$. The only other possible neighbor of $A$ is $B'$. By (2), $(A-B')\cdot B'\le0$. A reverse arc requires a lifted site of $B'$ tying $A$. If $\Vert B'\Vert =1$, all $B'$ sites from the first change between $B'$ and $k$ onwards tie $k$ and cannot tie $A$. If $B'$ occurs before that first change, its run ends in a tie with $k$ as well. If $\Vert B'\Vert >1$, net flow to $k$ forces an arc $B'\to k$ from the last site of $B'$. In all cases any site of $B'$ tying $A$ lies on a run ending with a tie with $k$. Since $(A-B')\cdot B'\le0$, such a tie with $A$ persists to the end of that run by interpolation. This would give a triple tie. Thus no reverse arc exists.

In (3), $C=B'$ and $w_1=(1-\psi_k)B'+\psi_k k$ with $\psi_k>0$. The coefficient of $k$ on the right in the basis $B',k$ is strictly positive. Since $2R-D\alpha\ge0$ by the diagonal test, (3) implies the coefficient of $k$ in $A$ is strictly positive. Yet $A=(H/J)B'+d k$ with $H/J>1$. At a site tying $B'$ and $k$ their common product is positive, and $A$ gives strictly less, so $d<1-H/J<0$. This contradiction completes the proof.
