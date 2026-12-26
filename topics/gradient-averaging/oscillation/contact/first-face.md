# First departure in any dimension

Additional partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 26 December 2026. ProgramComputer with OpenAI Codex. [Independent agent-assisted review](first-review.md) passed. No formal verification or novelty claim. The notation and prerequisites are those of [the planar argument](planar-contact.md), Sections 1 and 2. Here the ambient dimension and the affine dimension of the first exposed face may be arbitrary.

## Statement

Assume $1\le h_i\le2$. Let an unrestricted endpoint maximizer above the Huber benchmark satisfy all suffix signs. Suppose $v_i=0$ at every finite site. Use a reduced optimal dual as in the planar argument. Call a maximal block of consecutive equal gradients a run. A return to a run is a positive arc into that run from a site strictly after it. Write $A$ for the initial gradient and $Y=L n$ for the last lift of its run, where $\Vert n\Vert =1$ and $L>0$. Let $F$ be the sampled labels maximizing $n\cdot g$. The first tie argument in Section 2 of the planar proof uses only norm monotonicity and a path to $N$, so $F$ has at least two distinct labels.

**Proposition.** If neither the first nor the second run receives a return, then the gradient immediately after $A$ belongs to $F$. Moreover $F$ must contain at least three distinct sampled gradients. In particular a first tie involving exactly two gradients requires a return to one of the first two runs, regardless of the gradient rank.

The key point is the ratio of the two components of the next adjoint. Its direction lies strictly beyond the current point toward the mean label receiving the initial flow. A first departure would require the opposite ordering. The orthogonal components of the proposed departing gradient need not vanish. We keep their squared norms in the supporting inequality.

## 1. A row that allows repeated visits

Let $G$ occupy a run $j,\ldots,r$ ending before $N$. Suppose no positive arc into the run comes from any finite site outside the run and that, of the arcs leaving this run, all end later and all those to different gradients start at $r$. Write $m>0$ for the total outgoing mass. It equals the injection from the minimizer. Average exit target gradients with weights proportional to the arc masses and call the result $E$. Put

$$
R=1+\sum_{j\le i<r}h_i,\quad
t=h_r-1,\quad H=R+t,\quad
\bar R=\frac1m\sum_{i\to l\text{ exiting}}\lambda_{il}
\left(1+\sum_{j\le b<i}h_b\right).
$$

Thus $1\le\bar R\le R$. The run equation and its diagonal give

$$
x_j-\bar R G=\frac Hm w_j+t(E-G),\qquad Pm\le2\bar R . \tag{1}
$$

Indeed, after identifying the trial gradients in the run, the outgoing terms in the derivative of $Q$ give $-m(x_j-\bar R G)+Rm(G-E)$. The factor $R$ applies to the latter term because exits with different target gradients occur only at $r$. Later lifts and the terminal term give $H(w_j-m(G-E))$. The minimized diagonal is $2m\bar R-Pm^2$. This proves (1), including the possibility of exits to repeated labels.

The condition on exits to different labels holds at the initial run, and at any run with no exits to earlier sites. A different label $G'$ tied earlier in the run and sampled afterward has norm at most $\Vert G\Vert$. Then $(G-G')\cdot G>0$ and the last lift would favor $G'$.

## 2. Two directions forced by the first row

Write $a=A\cdot n>0$. Decompose $A=a n+b e$ with $b>0$ and $e$ a unit vector perpendicular to $n$. Here $b>0$ follows from maximality of $\Vert A\Vert$ and the existence of another label in $F$. Use $R,t,H,m,E$ for the first run. Suppose first that the change of gradient strictly decreases its norm. Then $A$ never reappears, so $\bar R=R$ and $Pm\le2R$. The mean $E$ lies in the convex hull of $F$. By (1) and $P w_0=x_0=Y+RA$,

$$
L n=\frac H{Pm}(L n+R A)+t(E-A).
$$

The transverse component shows $t>0$ and $E=a n-c e$ where

$$
\rho=c/b=\frac{HR}{Pmt}-1\ge\frac{R-t}{2t}.
$$

The normal component gives $Pm>H$, hence $R>t$ and $c>0$. Define $Z=R-t(1+\rho)>0$, positive since $Pm>H$. At the start of the second run set $X=x_{r+1}$ and $W=P w_{r+1}$. We obtain

$$
\begin{aligned}
X&=L n-t A=M n-q e,&
M&=\frac{t(H\rho+t)}{Z}a,& q&=t b,\\
W&=x_0-Pm(A-E)=J n-Q_0 e,&
J&=\frac{R^2}{Z}a,& Q_0&=\frac{R^2}t b.
\end{aligned}
$$

In fact $L=HRa/(Pm-H)$, giving the formulas directly. In particular

$$
0<\frac qM<\frac{Q_0}J\le\frac ca . \tag{2}
$$

The strict comparison reduces to $H\rho+t>t$, and the last comparison says $R-t\le2t\rho$.

Let $D$ be the second gradient. Every target of the first run is visited at or after $D$, so $\Vert D\Vert \ge\Vert E\Vert$. Also $\Vert D\Vert <\Vert X\Vert$ since $D\cdot(X-D)=u_{r+1}>0$. Suppose $q<c$. These two norm bounds give $M>a$. The point $S=a n-q e$ lies on the segment from $A$ to $E$. It is the unique projection of $X$ onto the convex hull of all gradients since $X-S$ is a positive multiple of $n$. But $D$ is this projection by the contact comparisons. This contradicts $\Vert S\Vert <\Vert E\Vert$. We conclude $q\ge c$, whence $M>a$ by (2).

## 3. A purported immediate departure

Suppose $D\notin F$. Then no arc from the initial run enters the second run and a target of the first run must occur after the entire second run. Write

$$
D=d n-f e+z,\qquad z\perp n,e,\qquad d<a .
$$

Supporting $D$ over $E$ at $X-D$ gives

$$
(f-c)(q-f)\ge(a-d)(M-d)+\Vert z\Vert ^2>0.
$$

Since $q\ge c$ we have $c<f<q$. Every lift in this run has the form $X-BD$ with $B\ge1$. Its $n$ component must be positive. Otherwise $Bd\ge M$, so $d>0$ and $Bf>q$ by $d<a$, $f>c$ and (2). Then $D\cdot(X-BD)\le0$, impossible. The support comparison with $E$ now implies $q-Bf>0$. In particular $A$ loses to $E$ at every such lift. Thus there is no exit back to $A$.

Use primes for the second run's parameters in (1). Write $M'=M-R'd$ and $q'=q-R'f$, both positive. The comparison with $E$ at the last lift gives

$$
M'(a-d)+R'\Vert z\Vert ^2\le q'(f-c). \tag{3}
$$

Let $E'-D=x n+y e+v$ with $v\perp n,e$, and put $\eta=H'/(Pm')$. The second row (1) says

$$
t'x=M-\bar R'd-\eta J,\quad
t'y=-q+\bar R'f+\eta Q_0,\quad
t'v=-\bar R'z.
$$

Every exit label ties $D$ at the last lift, including any earlier exits to repeated labels. Thus $M'x-q'y-R'z\cdot v=0$. Since $x\le a-d$ and $0\le t'\le1\le\bar R'$, (3) gives

$$
q't'y=M't'x+R'\bar R'\Vert z\Vert ^2
\le\bar R' q'(f-c).
$$

Inserting this bound and $t'x\le\bar R'(a-d)$ in the row yields

$$
\eta Q_0\le q-\bar R' c,\qquad
\eta J\ge M-\bar R' a .
$$

But (2) forces

$$
Q_0(M-\bar R'a)-J(q-\bar R' c)
=(Q_0 M-Jq)+\bar R'(Jc-Q_0 a)>0,
$$

a contradiction. This proves that $D\in F$ in the strict case. In the equal-norm case this already follows from the mutual tie at the switch.

## 4. The case of exactly two tied gradients

Assume $F$ consists of two labels $A,C$. We have proved $D=C$. In the strict case $E=C=a n-c e$.

If the first change preserves the norm, the new gradient $D$ is a distinct label of $F$. Formula (1) still applies, now allowing $\bar R<R$ and with $t=1$. There must be positive flow to a distinct label. Otherwise
$x_0-\bar R A=(H/(Pm))x_0$, impossible since $A,x_0$ are linearly independent. The mean $E$ differs from $A$ since $A$ is an extreme point by maximality of its norm. Formula (1) places $E$ in the plane of $n,e$, so the line of $F$ is again parallel to $e$. Equal norm now gives $D=C=a n-b e$. During the switch the next lift is $(L-2a)n$, positive along $n$ by positive support. As in the planar argument, every further visit at this norm must alternate $A,C$ with a positive multiple of $n$ as lift. Earlier visits of the initial run cannot tie any distinct off-face label.

In the strict case, along the run of $C$ its lifts are $(M-Ba)n+(-q+B c)e$. Comparison with $A$ gives $B c\le q$, hence $M-Ba>0$ by (2). A label outside $F$ cannot tie at any such lift. When $q=B c$ this is immediate. Otherwise, putting $s=(q-B c)/(M-Ba)<c/a$, a tied label $g=d n-f e+z$ outside $F$ must satisfy $a-d=s(f-c)>0$. Its squared norm exceeds $\Vert C\Vert ^2$ since

$$
\Vert g\Vert ^2-\Vert C\Vert ^2=\Vert g-C\Vert ^2+2(c(f-c)-a(a-d))>0 .
$$

It could not have been sampled. The run of $C$ cannot end with a switch to a label of the same norm. Such a switch would give a tie at the departure lift, yet all distinct labels tied there would have larger norm. Therefore no later visit can repeat $C$ once this run ends.

In both cases there is no flow from either label to any third label. A positive path from the initial site therefore forces $k\in F$. In the equal case this precludes any norm drop, so the alternation occupies the entire suffix. In the strict case it forces $k=C$ and hence the run of $C$ lasts to $N$. In either case the gradients all lie in $F$, contradicting the affine hull condition.

## Limits

With returns into either run, the respective row contains the vector of returning lifts. The direction comparison (2) and the projected exit bounds in Section 3 then acquire terms without known signs. In higher rank the proof also does not exclude a face with interior labels. Even if three tied labels are collinear, the lift of an interior label need only be perpendicular to their line. It may have a component outside the plane of $n,e$. An argument that confinement follows merely from the interior label tying both endpoints would miss that component. Noncontact labels and steps outside $[1,2]$ are separate open cases.

## Exact checks

Use Python 3.10 or later with assertions enabled. No external package is needed. Run `python3 -B check_first_face.py` in the directory containing this proof and expect

~~~text
Rows with exits to repeated labels 120
Ordered directions and positive differences 2208
Projected second-run bounds 1296
~~~

The first test differentiates the unshortened scalar quadratic on rational trials with repeated targets. It compares the derivative and minimized diagonal with (1). The other tests check the substitutions in (2) and the use of the tie identity and (3) for nonzero orthogonal components. They do not establish feasibility of the trial data or replace the argument above.
