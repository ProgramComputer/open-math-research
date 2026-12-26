# Excluding all planar contact trajectories

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). ProgramComputer with OpenAI Codex, 26 December 2026. [Independent agent-assisted review](review.md) passed. No Lean or Rocq coverage and no novelty claim.

## Result

Use the dimension-free objective-gap problem in [Anonymous, v0.1.0-candidate, §15, Conjecture 1, printed p. 19](https://doi.org/10.5281/zenodo.25459872), following the prose before [Luner and Grimmer, v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). The comparison is with the actual worst last-iterate gap. The stronger displayed comparison with the Huber benchmark in v4 is excluded.

In any finite Euclidean dimension, let $f$ be convex and differentiable with $1$-Lipschitz gradient and $f(0)=\min f=0$. For fixed $1\le h_i\le2$ and $N\ge1$ take $\Vert x_0\Vert \le1$ and set

$$
g_i=\nabla f(x_i),\qquad x_{i+1}=x_i-h_i g_i,\qquad k=g_N,\qquad
y_i=x_i-g_i,\quad u_i=f(x_i)-\Vert g_i\Vert ^2/2,\quad v_i=g_i\cdot y_i-u_i.
$$

Call site $i$ a contact if $v_i=0$. Write $U$ for the maximum of $f(x_N)$ over all such instances and dimensions and $B=1/(2+4\sum h_i)$.

**Theorem.** Assume $U>B$. No instance attaining $U$ with all the suffix inequalities

$$
k\cdot(x_i-x_N)\ge0\qquad(0\le i<N)
$$

can have both gradient rank at most two and every finite site a contact. There is no restriction on the number of distinct gradients or the number of visits to a supporting face.

This excludes in particular planar projection objectives $f(x)=\max_{g\in K}(g\cdot x-\Vert g\Vert ^2/2)$ for a compact convex $K$ containing zero. Indeed completing the square shows that the unique maximizer is the Euclidean projection $\Pi_K(x)$. Its variation is at most the variation of $x$ by nonexpansiveness of projection. The two maximizing inequalities at $x$ and $x+d$ sandwich $f(x+d)-f(x)$ between $\Pi_K(x)\cdot d$ and $\Pi_K(x+d)\cdot d$, proving that $\nabla f(x)=\Pi_K(x)$. Its value in the maximum gives $v=0$.

The theorem concerns single instances attaining the unrestricted maximum. A maximum taken in fixed dimension two need not satisfy the same dual conditions. The general question for convex averages remains open, including higher rank and noncontact trajectories.

## Mechanism

On a planar contact trajectory each lift $y_i$ exposes a face of the convex hull of the sampled gradients. Look at the first face on which the gradient can change. Name the original gradient $A$ and the opposite endpoint $C$. Interior gradients on this face may reverse the sign of a determinant used to compare the remaining visits. The proof avoids transporting that determinant through an interior gradient.

First we rule out departure from the face immediately after the initial run. At a purported new label $D$ we use the determinant only during that one run. It places every exit direction from $D$ on the same ray. The first two stationarity equations then require more outgoing flow from $D$ than a diagonal of the dual matrix permits. This comparison allows returns to either run. Next, because the first new gradient is on the face, all later gradients have norm at most $\Vert C\Vert$. This prevents the flow from leaving the face, so $k$ must also lie on it. The suffix inequalities then confine all later visits to this face, including visits with arbitrarily many intermediate gradients.

## 1. Optimality and a run identity

Suppose such an obstruction exists. We use the [endpoint variation](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md) and [terminal contact results](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/terminal.md). Set $P=1/(2U)$. The gradients have rank at least two and zero lies in their affine hull. There is a nonnegative directed flow $\lambda$ with unit supply at the minimizer, unit demand at $N$, no returns to the minimizer and no outflow from $N$. Every finite site has a positive path to $N$. Write $\psi_i$ for the injection at site $i$ from the minimizer. The finite-site dual quadratic is

$$
Q=\frac{\Vert x_0\Vert ^2}{2P}-k\cdot x_N+\frac{\Vert k\Vert ^2}{2}
+\sum_{i,j=0}^N\lambda_{ij}(g_j-g_i)\cdot y_i .
$$

It is positive semidefinite in arbitrary trial $x_0,g_0,\ldots,g_N$ with the stated update equations, and its derivatives vanish at the actual trajectory. Write

$$
p_i=\sum_j\lambda_{ij}(g_j-g_i),\qquad
w_j=k-\sum_{i\ge j}p_i,\qquad
w_0=\sum_i\psi_i g_i=x_0/P.
$$

All points lie in the gradient plane. Dilate the data so $k=(1,0)$, preserving stationarity with the same $P$. The suffix signs give $x_i^{(1)}\ge1+u_N>1$. For $i<N$, $y_i$ is on the step segment, so $y_i^{(1)}\ge1+u_N>1$. Also $y_N^{(1)}=u_N>0$. At each site $g_i$ maximizes $g\cdot y_i$ over the sampled gradients, with equality for all targets on positive arcs. Indeed the interpolation residual $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$ equals $(g_i-g_j)\cdot y_i$ because $v_i=v_j=0$. It is nonnegative and vanishes on each positive arc by complementary slackness.

Gradient norms do not increase, since adding consecutive interpolation comparisons gives

$$
h_i(\Vert g_i\Vert ^2-\Vert g_{i+1}\Vert ^2)\ge(2-h_i)\Vert g_i-g_{i+1}\Vert ^2 .
$$

At a change of gradient preserving the norm we have $h_i=2$ and both labels tie at both lifts. Immediately after such a change the new gradient cannot stay for another step. Indeed subtracting a positive multiple of the new gradient from the tied lift strictly favors the previous one.

**Lemma 1 (run equation).** Let a consecutive run $j,\ldots,r$ of the same gradient $G$ end before $N$. Assume no earlier finite site sends flow into this run and all exits to different sites outside the run go from $r$ to later sites. Let $\alpha$ be the injection into this run, $\rho_l$ the return from $l>r$ and $m=\alpha+\sum_l\rho_l>0$ the total exiting mass. Let $E$ be the average of the exit target gradients with weights proportional to those masses. Define

$$
R=1+\sum_{j\le i<r}h_i,\qquad t=h_r-1,\qquad H=R+t,\qquad Y=y_r=x_j-RG .
$$

Then

$$
mY-\sum_l\rho_l y_l=H w_j-tm(G-E),\qquad
2tm\le 2H\alpha-P\alpha^2\le H^2/P. \tag{1}
$$

To verify this, identify all trial gradients on the run and differentiate $Q$ at fixed $x_0$ in their common variable. Direct terms from exits are $-mY+Rm(G-E)$, return targets contribute $\sum_l\rho_l y_l$, and all later lifts shift by $-H$ times the variation. Including the endpoint term gives $H w_{r+1}=H(w_j-m(G-E))$ from this shift. Setting the derivative to zero gives the equation. The fixed-start second derivative is $2Rm-2H\sum_l\rho_l$ by counting exits and returns. Minimizing over $x_0$ subtracts $P\alpha^2$ from this diagonal. Nonnegativity gives the first inequality, and completing a square gives the second.

## 2. The first face

Let $0,\ldots,r$ be the initial run of $A=g_0$. There is another sampled gradient tying at $Y=y_r$. If the first change preserves the norm, this follows from the consecutive tie rule. Otherwise no later gradient equals $A$ and a path to $N$ must exit the run. An exit to another label $G$ is impossible at an earlier visit since $(A-G)\cdot A>0$ by nonincrease of gradient norms. Moving to $Y$ would strictly favor $G$.

Let $n=Y/\Vert Y\Vert =(\gamma,\sigma)$ with $\gamma>0$ and choose the transverse orientation $e=(-\sigma,\gamma)$, reflecting the original second coordinate if needed. Write vectors as pairs in the $n,e$ frame from now on. Superscripts $(1),(2)$ still refer to the original coordinates, so $x^{(1)}=\gamma(x\cdot n)-\sigma(x\cdot e)$ and $x^{(2)}=\sigma(x\cdot n)+\gamma(x\cdot e)$. All sampled gradients have first frame component at most $a=A\cdot n>0$. Let $F$ be the sampled labels on this supporting line, including both extremes. Maximality of $\Vert A\Vert$ lets us orient so the extremes have the form

$$
A=(a,b),\qquad C=(a,-c),\qquad b>0,\qquad -b<c\le b .
$$

Write $Y=(L,0)$. Every lift exposing a label strictly inside the segment $AC$ ties both endpoints and is a positive multiple of $n$. In particular such a label cannot send flow off the face.

If the initial norm is preserved at the first change then the new label equals $C$ and $c=b$. All further visits at this norm alternate between $A,C$ with positive multiples of $n$ as lifts. Indeed a further change at that norm ties both departing and arriving labels at the departing lift, and only $A,C$ have this norm on $F$. The next lift ties them as well. The no-stay rule gives the induction. Thus no site of the initial norm can send flow outside $F$. Since every interior label also has this property, a path from $A$ forces $k\in F$. In this case proceed directly to Section 5. The next point has $e$ component $-b=-c$ and $n$ component $L-a>0$ because $a=\gamma$ and $L\gamma>1$.

Assume henceforth that the first change strictly decreases the norm. Apply Lemma 1 to the initial run with $R,t,H$ as there. Write the mean exit label as $(a,-c')$, where $c'\le c$. Every returning lift has nonnegative $e$ component because it exposes $A$ over $C$. The $e$ component of (1) therefore gives

$$
tm(b+c')\ge HRb/P,\qquad t>0,\qquad c\ge c'\ge \frac{R-t}{R+t}b\ge0. \tag{2}
$$

Here $x_0=(L+Ra,Rb)$ and we used the diagonal in (1).

We next check that returning lifts have nonnegative $n$ component. For $\sigma\ge0$ this follows immediately from their positive original first coordinate and nonnegative $e$ component. For $\sigma<0$ we give the details since this sign cannot be assumed for arbitrary planar data.

**Lemma 2 (negative tilt).** If $\sigma<0$ in the strict-change case then $k\in F$ and all nonterminal lifts after $r$ have positive $n$ component.

First, two sampled labels cannot have the same original second coordinate since all exposing lifts have positive original first coordinate. Any sampled label with second coordinate between $C^{(2)}$ and $A^{(2)}$ lies on $F$. Otherwise the chord $AC$ strictly beats it at every lift with positive first coordinate. No positive arc can take a path from $F$ to a label above $A^{(2)}$. The only possible source on $F$ for such a tie would be $A$, whose exits all lie on $F$. More generally no tie can join a label below $A^{(2)}$ to one above it, since the chord at $A^{(2)}$ is strictly beaten by $A$. Thus $k^{(2)}\le A^{(2)}$. Since $C^{(2)}=a\sigma-c\gamma<0=k^{(2)}$, we have $k\in F$ and $a=\gamma$.

We use the following estimate here and again in Section 5. Suppose $a=\gamma$ and $x$ is a nonterminal point with $x\cdot n>0$. Write $g$ for its gradient, $y=x-g$ and $v=y\cdot e$. If some label $S$ on $F$ satisfies $((x-S)\cdot e)v\le0$, then $y\cdot n>0$. Otherwise $g\cdot n>0$. By support and $1<y^{(1)}=\gamma(y\cdot n)-\sigma v$ we get

$$
\begin{aligned}
0\le(g-S)\cdot y
&=(g\cdot n-a)(y\cdot n)+((x-S)\cdot e)v-v^2\\
&\le -a(y\cdot n)-v^2
<-1-\sigma v-v^2\le -1+\sigma^2/4<0,
\end{aligned}
$$

a contradiction.

Now $x_{r+1}=(L-ta,-tb)$ has positive $n$ component since $L\gamma>1$ and $a=\gamma$. It also satisfies $|x_{r+1}\cdot e|\le b$. Assume a later nonterminal point $x$ satisfies these two bounds. If $y\cdot n\le0$, then $\sigma<0$ and $y^{(1)}>1$ force $v>0$. Taking $S=A$ in the preceding estimate gives a contradiction.

With $y\cdot n>0$, a positive $e$ component of $y$ would force $g\cdot e\ge b$ by comparison with $A$, again impossible. So $y\cdot e\le0$. If negative, comparison with $C$ gives $-b<g\cdot e\le-c\le0$, where the lower bound follows from $x\cdot e\ge-b$. Then $x\cdot e\le y\cdot e<0$. The update $x'=y-(h-1)g$ therefore preserves $|x'\cdot e|\le b$, also when $y\cdot e=0$. Finally $1<y^{(1)}=\gamma(y\cdot n)-\sigma(y\cdot e)\le\gamma(y\cdot n)$ gives $x'\cdot n>0$. This proves the lemma.

In both signs of $\sigma$, (1) now gives

$$
(m-H/P)L\ge HRa/P.
$$

In particular $H>2t$ by the diagonal, so $R>t$ and $c>0$. Applying the diagonal once more yields

$$
L\ge\frac{2tR}{R-t}a,\qquad
\det(C,x_{r+1})=c(L-ta)-atb\ge0. \tag{3}
$$

The determinant is in the $n,e$ frame. The incoming adjoint for the next run is $w=w_{r+1}=w_0-m(A-E)$. By (2),

$$
P w\cdot n=L+Ra,\qquad P w\cdot e\le -R^2 b/t. \tag{4}
$$

## 3. Ruling out an immediate departure

**Lemma 3.** The first gradient after $A$ belongs to $F$.

Suppose instead that this gradient is $D\notin F$. Put $X=x_{r+1}=(L-ta,-tb)$. If $\sigma\ge0$, its $n$ component is positive by (3). We first show the lift $y=X-D$ has positive $n$ component. When $X\cdot e<-c$, (3) implies $X\cdot n>a$, giving the claim. When $X\cdot e\ge-c$, a lift with $y\cdot n\le0$ would force $y\cdot e<0$ by $y^{(1)}>0$ (also valid at the terminal site). Then $D\cdot n>0$ and $-c<D\cdot e<0$, the latter strict upper bound following from $D\cdot y>0$. This would imply $\Vert D\Vert <\Vert C\Vert$, impossible because $C$ must still be visited. If $\sigma<0$ the positive $n$ component follows from Lemma 2, since $C$ is still to come.

With this sign, $y\cdot e$ cannot be nonnegative, by comparison with $A$ and $X\cdot e<0$. Comparison with $C$ therefore gives

$$
D=(d,-f),\qquad d<a,\qquad f>c .
$$

The same inequalities imply $\det(C,D)=cd-af<0$. At every visit on the run of $D$, the determinant of the point with $C$ (in the order $C,x$) stays nonnegative by (3), and the lift satisfies $\det(C,y)>0$. All these lifts have negative $e$ component. Indeed if $y\cdot e\ge0$, then $y\cdot n>0$. For $\sigma\ge0$ this follows from $y^{(1)}>0$. For $\sigma<0$ it follows from Lemma 2, since $C$ is still to come. In either case $A$ would beat $D$. Consequently $y\cdot n>0$ follows from $\det(C,y)>0$. Each such lift has the form

$$
y=\ell(1,-r'),\qquad \ell>0,\qquad 0<r'<c/a .
$$

Any different label $E$ tied at that lift has $D-E=\eta(-r',-1)$ for some $\eta\ne0$. Since $D\cdot(-r',-1)=f-r'd>0$, any such tied label of norm at most $\Vert D\Vert$ requires $\eta>0$. Comparison of its $n$ component with $a$ gives $(a-d)/r'\ge\eta$. More precisely comparison of $D$ with $C$ at the lift gives $a-d\le r'(f-c)$, so $\eta\le f-c$. Thus $E\cdot(-r',-1)\ge c-r'a>0$. In particular each tied label of at most this norm has strictly smaller norm and satisfies

$$
D\cdot(D-E)>\Vert D-E\Vert ^2. \tag{5}
$$

The run of $D$ ends before $N$ because $C$ is still to come. The next change strictly lowers the norm by the equal-norm tie rule and (5). No later site can repeat $D$. No earlier site sends to the run, since the only preceding label is $A$. Nor can $D$ send to $A$, which loses to $C$ when the lift has negative $e$ component. A positive path to $N$ must exit, and all exits are at the final visit of $D$ by the same strict comparison used at $A$. Use $r'$ for the slope parameter at that visit. The mean exit label $E'$ satisfies $\delta=D-E'=\eta'(-r',-1)$ with $\eta'>0$ and $D\cdot\delta>\Vert \delta\Vert ^2$, by the bounds on $\eta$.

Write $R',t',H',m'$ for the run parameters in (1). Since $\delta$ is orthogonal to its last lift, $X\cdot\delta=R'D\cdot\delta>0$. This bounds the slope by

$$
r'<\frac{tb}{L-ta}\le\frac{R-t}{R+t}\frac{b}{a}.
$$

Using (4) now gives

$$
(Pw-X)\cdot\delta\ge\eta'\big((R^2/t-t)b-r'(R+t)a\big)\ge0
$$

because $R\ge t$. Each return to the $D$ run exposes $D$ over $E'$, so $y_l\cdot\delta\ge0$. Taking the product of (1) for this run with $\delta$ yields

$$
t'm'\Vert \delta\Vert ^2\ge H'w\cdot\delta
\ge \frac{H'R'}P D\cdot\delta
\gt \frac{H'R'}P\Vert \delta\Vert ^2 .
$$

But $t'm'\le (H')^2/(2P)\le H'R'/P$ since $t'\le R'$. This contradiction proves the lemma.

## 4. The terminal gradient lies on the initial face

In the strict case the gradient immediately after $A$ lies on $F$. Its $e$ component belongs to $[-c,0]$. Indeed a positive lift component would force the upper endpoint $A$, while a zero lift component gives the point's own negative $e$ component. Thus the subsequent gradient norms are at most $\Vert C\Vert$.

An arc leaving $F$ must have its source at $C$. The initial run sends only to $F$, and each interior label exposes only $F$. We will show that every visit of $C$ also has this property. At such a visit $y\cdot e\le0$ by comparison with $A$. Equality gives a positive multiple of $n$, so only labels on $F$ tie.

First consider a run of $C$ immediately after $A$. Along that run $\det(C,x)=\det(C,y)\ge0$ by (3). If $y\cdot e<0$, this gives $y=\ell(1,-r')$ with $\ell>0$ and $0<r'\le c/a$. An off-face label tied with $C$ here has the form $C+\eta(-r',-1)$ with $\eta>0$ since its $n$ component is smaller than $a$. Its squared norm exceeds $\Vert C\Vert ^2$ by $2\eta(c-r'a)+\eta^2(1+(r')^2)>0$. No such gradient occurs since all visits after $A$ have norm at most $\Vert C\Vert$.
To cover any remaining visits of $C$, recall that $C$ is a sampled label. Thus the first new gradient, whose transverse component belongs to $[-c,0]$, must have norm at least $\Vert C\Vert$. It must be $C$ itself. In particular $c<b$ by the strict first decrease. If the trajectory ever visits $C$ again after that run, every intervening change must preserve the norm. The first such change ties at the departing lift, so it must go to $(a,c)$ by the preceding paragraph. This label is interior to $AC$ since $c<b$. The arrival lift ties both labels, and is therefore a positive multiple of $n$. At every subsequent change preserving the norm, the no-stay rule and the tie at departure force the next label to alternate between these two, with a positive multiple of $n$ as lift. Hence no visit of $C$ ties outside $F$. No site on $F$ sends flow outside $F$, and a positive path from $A$ proves $k\in F$.

## 5. Confinement after reaching the segment

We now have $a=\gamma$ since $k\in F$. Consider a nonterminal point $x$ satisfying

$$
x\cdot n>0,\qquad |x\cdot e|\le c .
$$

We claim its gradient belongs to $F$, its lift $y$ is a positive multiple of $n$ and its successor satisfies the same two bounds. Apply the estimate in Lemma 2 with $S=A$ when $y\cdot e\ge0$, and $S=C$ otherwise. The assumed interval and $c\le b$ give $((x-S)\cdot e)(y\cdot e)\le0$ in both cases, so $y\cdot n>0$.

With $y\cdot n>0$, a positive $e$ component would force $g\cdot e\ge b$, and a negative one would force $g\cdot e\le-c$. In both cases $x=g+y$ violates the assumed interval. Thus $y\cdot e=0$ and $g\in F$. The update preserves $|x\cdot e|\le c$ since $0\le h-1\le1$. Also $y\cdot n>1/\gamma\ge a$ forces the successor to have positive $n$ component.

In the equal-change case the two bounds hold immediately after $A$. In the strict case the $n$ component of $X=x_{r+1}$ is positive by (3). The only additional possibility is $X\cdot e<-c$. While $x\cdot e<-c$ and $\det(C,x)\ge0$, one has $x\cdot n>a$, so $y\cdot n>0$ and $y\cdot e<0$. Comparison with $C$ then forces either $g=C$ or $g=(d,-f)$ with $d<a$, $f>c$. In the latter case $\det(C,y)>0$. Write $y=\ell(1,-r')$. The determinant and the comparison with $C$ give $0<r'<c/a$ and $a-d\le r'(f-c)$. Hence

$$
\Vert g\Vert^2-\Vert C\Vert^2=
\Vert g-C\Vert^2+2\big[c(f-c)-a(a-d)\big]>0,
$$

which is impossible. Thus the gradient stays $C$. The update adds $hc$ to the $e$ component and keeps the determinant unchanged. At the first step into the interval $[-c,c]$, the new $e$ component is at most $c$ and the new $n$ component is positive. For the latter assertion, $x\cdot n>a$ gives $y\cdot n>0$ at the departing point. In fact $y\cdot n>1/\gamma$ when $\sigma\le0$, since $y\cdot e<0$. For $\sigma>0$ a nonpositive new $n$ component would require a negative new $e$ component by positivity of its original first coordinate, contradicting $\det(C,x_{\rm new})\ge0$.

All nonterminal gradients therefore lie on $F$, and we have already proved this for the terminal gradient. Their affine hull cannot contain zero since their common $n$ component is $a>0$. This is the desired contradiction.


## Exact checks and remaining scope

Use Python 3.10 or later, with assertions enabled. No third-party package is required.

1. Run `python3 -B check_contact.py` in the directory containing this proof.
2. Check that the output is

~~~text
Run derivatives and minimized diagonals 240
Admissible local slope comparisons 5184
Confinement steps by tilt [630, 342, 630]
~~~

The first check differentiates the original interpolation quadratic on rational trial data with returns and multiple exit targets in both runs. These data need only satisfy the flow identities. The second check tests inequalities (3)–(5) and the subsequent slope comparison. The third tests the bounded-interval step for negative, zero and positive tilt. These finite tests are regressions for the algebra. The universal implications require the proof above.

A noncontact label contributes an intercept to the support comparison. Its ties need not occur on rays through the origin. At rank three a two-dimensional exposed face can have many possible exit directions. These are obstacles to extending the proof to the unrestricted case. The proof also uses $1\le h_i\le2$ for both segment membership and norm monotonicity.
