# Convexity of the two-Bernoulli unimodality region

Proposed proof. It awaits independent mathematical review and has no Lean or Rocq verification.

## 1. Problem and result

For independent Bernoulli variables with parameters $p,q$ write

$$
g_{p,q}(t)=
\frac{\log[(1-p+pe^t)(1-q+qe^t)]-(p+q)t}{t^2}.
$$

Fill in $t=0$ by continuity. For $0<p,q<1$, let

$$
t_*=\log\frac{(1-p)(1-q)}{pq}.
$$

[Schlemm, arXiv:1405.4496v1, §1, Problem 1, p. 3](https://arxiv.org/pdf/1405.4496v1#page=3) asks whether the region $C$ in Theorem 1.2 is convex. In §3, pp. 4 and 11, the author specifies the symmetry convention. For $p+q<1$, test $g'>0$ on $(0,t_*)$. For $p+q>1$, complement both parameters and apply the same test. On $p+q=1$, use Lemma 3.1, namely $|p-q|\le 1/\sqrt 3$. Treating the interval condition as vacuous for every $t_*\le 0$ would contradict the symmetry convention.

**Proposed result.** This region is convex even if both deterministic corners are included. We prove the interval formulation with the stated symmetry and antidiagonal conventions. This draft addresses [issue #887](https://github.com/ProgramComputer/open-math-research/issues/887).

## 2. Elementary functions used in the proof

Use the smooth functions

$$
x(u)=u\coth u,\qquad Q(u)=\frac{u^2}{\sinh^2u},\qquad
J(u)=x(u)-u=\frac{2u}{e^{2u}-1},\qquad c(u)=x(u)+u.
$$

Each has value 1 at zero. Write $L(u)=\coth u-1/u$ with $L(0)=0$, and put $h=1+L$. Then

$$
Jc=Q,\qquad J/c=e^{-2u},\qquad
J'=-hJ,\quad c'=(1-L)c,\quad Q'=-2LQ,\quad
u x'=x-Q.
$$

These follow by differentiation. For $u>0$ one has $0<L<1$. The lower inequality follows from $u\cosh u>\sinh u$, and the upper one from $e^{2u}>1+2u$. Also $L'=(1-Q)/u^2>0$ as $\sinh u>u$. Hence $x$ is strictly increasing on the positive axis, $Q$ strictly decreasing there, and $J$ strictly decreasing on the whole real line, from infinity to zero. In particular $J^{-1}$ exists and is smooth. The expansions at zero are

$$
x(u)=1+u^2/3+O(u^4),\qquad Q(u)=1-u^2/3+O(u^4).
$$

**Lemma 1.** For $u>0$,

$$
0<1-Q(u)<x(u)-1.
$$

As a function of $x$ on $1<x<\infty$, $Q$ is strictly convex, with derivative between $-1$ and zero.

**Proof.** To show $x+Q>2$, multiply by $\sinh^2 u$. The desired expression is

$$
H(u)=\tfrac12 u\sinh(2u)+u^2-\cosh(2u)+1.
$$

It satisfies $H(0)=H'(0)=0$ and $H''(u)=4\sinh u\,(u\cosh u-\sinh u)>0$. For convexity set $b=x-1$ and $v=1-Q$. Then

$$
-\frac{dQ}{dx}=\frac{2bQ}{x-Q},\qquad
u\frac{d}{du}\log\left(\frac{2bQ}{x-Q}\right)
=\frac{v}{b}-\frac{2bx}{b+v}<0.
$$

Indeed $0<v<b$ and $x>1$. The ratio $2bQ/(x-Q)$ tends to one at zero. This proves the derivative bounds and strict convexity. $\square$

## 3. How a tilt bounds the parameter difference

Set $m=1-p-q$ and $d=p-q$. Initially $-1<m<1$, $|d|<1-|m|$. For $s>0$, put

$$
U=\cosh s-m\sinh s,\quad X=U+d\sinh s,\quad Y=U-d\sinh s,\quad Z=XY.
$$

Thus $X=e^{-s}(1-p+pe^{2s})$ and $Y$ is the same expression for $q$. Set $k=sU/\sinh s=x(s)-ms$. Differentiation gives

$$
(2s)^3g'_{p,q}(2s)
=2k(1-1/Z)-2\log Z
=2\log Z\left(\frac{k}{J(-\tfrac12\log Z)}-1\right).
\tag{1}
$$

For example, the $p$ term on the left equals $s(X-X^{-1})/\sinh s-2\log X$ by substitution. The right side in (1) vanishes when $Z=1$. Factoring the quadratic in $e^{2s}$ gives

$$
Z-1=(e^{2s}-1)\big[pq-(1-p)(1-q)e^{-2s}\big].
$$

Hence for positive $s$ the desired derivative sign is opposite to that of $\log Z$, except at the prescribed mode where the derivative vanishes.

Define $a=a(s,m)$ and $D=D(s,m)$ by

$$
J(a)=k=x(s)-ms,\qquad
D^2=\frac{J(a)^2-e^{-2a}Q(s)}{s^2}
=\frac{J(a)^2}{s^2}\left(1-\frac{Q(s)}{Q(a)}\right),\quad D>0.
\tag{2}
$$

Because $J(s)<k<J(-s)$ we have $|a|<s$, so $Q(a)>Q(s)$. Since $J$ decreases, the strict inequality $k<J(-\tfrac12\log Z)$ is equivalent to $Z>e^{-2a}$, or $|d|<D$. Therefore the strict bound suffices for the desired derivative sign. At $|d|=D$ there is a zero with $Z=e^{-2a}$. If $a>0$ this is an additional zero before the mode. If $|d|>D$ and $a>0$ then $Z<1$ and the derivative is negative before the mode.

For $0<m<1$, the exact test is $|d|<D(s,m)$ for all $s>0$ with $a(s,m)>0$. Failure in such a test forces $Z\le e^{-2a}<1$ and a nonpositive derivative before the mode. Conversely, suppose all those tests pass. If some $s$ before the mode had $k(s)\ge1$, then $L(s)\ge m$. Choose $0<u<s$ with $L(u)=m/2$ by continuity at zero. Thus $k(u)<1$ and the passing test at $u$ gives $k(u)<J(-\log Z(u)/2)$. At $s$ the opposite strict inequality holds, since $Z(s)<1$. By continuity there would be an intermediate equality, still before the mode, hence with $k<1$. This contradicts a passing test. Thus all tilts before the mode have $a>0$ and the sign follows.

## 4. Extending the curves

Fix $0<r<1$, $\alpha=\sqrt{1-r}$, $Q(s_0)=r$ and $m_0=L(s_0)$. All admissible heights $d=|p-q|$ for $0\le m\le m_0$ satisfy

$$
d\le F_r(m)=\alpha(\coth s_0-m).
$$

Indeed, let $0<m\le m_0$ and take $L(t)=m$, so $t\le s_0$. Taking $s\uparrow t$ in the required positive-$a$ tests gives $d\le D(t,m)=\sqrt{1-Q(t)}/t$. At fixed $m$ the function $f(u)=\sqrt{1-Q(u)}(\coth u-m)$ increases whenever $L(u)\ge m$, since

$$
f'(u)=\frac{Q(u)}{\sqrt{1-Q(u)}}\left[L(u)(\coth u-m)-\frac{1-Q(u)}{u^2}\right]
\ge\frac{Q(u)\,[x(u)+Q(u)-2]}{u^2\sqrt{1-Q(u)}}>0.
$$

Thus $d\le f(t)\le f(s_0)=F_r(m)$. At $m=0$ use $f(0+)=1/\sqrt3$. This bound is strict for $m<m_0$.

For $a>0$ take $s=s(a)$ uniquely determined by $Q(s)=rQ(a)$, and set $F_r(m(a))=\alpha J(a)/s$ with $m(a)=(x(s)-J(a))/s$. The derivative computation below shows $m'(a)>0$. Its range is $(m_0,1)$ since $s\to s_0$ at zero and $s>a$ at infinity. The height is continuous at $m_0$ with value $\alpha/s_0$, and extends with value zero at 1. The bound is strict here for admissible $m_0<m<1$.

Vary $a$, keeping $r=Q(s)/Q(a)$ constant, with $0<r<1$. Write $s=s(a)$ locally. We have $s'=L(a)/L(s)$. Define $A=h(a)(x(s)-1)+L(a)$, and

$$
Y=\frac{A}{c(a)L(a)}
=1+\frac{1-1/c(a)}{x(a)-1}(x(s)-x(a))>1.
$$

By differentiating $m=(x(s)-J(a))/s$ and $D=J(a)\sqrt{1-r}/s$ we get

$$
\frac{s(x(s)-1)}{J(a)}m'=A-r c(a)L(a)>0,\qquad
\frac{s(x(s)-1)}{J(a)}D'=-\sqrt{1-r} A.
$$

To see the concavity, simplify the quantity above to

$$
Y=1+\frac{h(a)}{c(a)L(a)}(x(s)-x(a)).
$$

The positive factor $h(a)/(c(a)L(a))=(1+1/L(a))/c(a)$ decreases strictly. Also

$$
\frac{d}{da}(x(s)-x(a))=
L(a)\left(\frac{1-Q(s)}{x(s)-1}-\frac{1-Q(a)}{x(a)-1}\right)<0
$$

by Lemma 1. Hence $F_r'(m(a))=-\alpha Y/(Y-r)$ decreases strictly. Since $Y\to\infty$ as $a\downarrow0$, this derivative tends to $-\alpha$, matching the line on the left. Thus $F_r$ is decreasing and concave on $[0,1]$, strictly concave on $[m_0,1]$.

Finally $G_r(m)=F_r(|m|)$ is concave on $[-1,1]$. Any strict convex combination of two admissible points has absolute height at most $G_r(m)$ by concavity and the triangle inequality. For any required positive-$a$ test at that point, $|m|>m_0$ for its corresponding ratio $r$, so the inequality is strict. If abscissae differ, their interval contains a neighborhood of $m$ where $G_r$ is strictly concave, precluding chord equality. If abscissae coincide use strictness at the endpoints. At $m=0$ pass to $r\uparrow1$ to get $1/\sqrt3$. Corners $m=\pm1,d=0$ may be included or excluded independently. This proves the symmetry and interval version of the conjecture without minimizing over the tilt.
