# A bounded remaining range for a certificate with one last demand

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). [Independent review](mass-review.md). No Lean or Rocq check or priority claim. Use the [normalization](../README.md), [terminal lemma](../dual/terminal.md) and [history certificate](../dual/affine-output.md#an-output-criterion).

## Statement

Suppose $1\le h_i\le2$ for every step and $N=n+1$. Write $s_j=\sum_{i<j}h_i$, $s=s_n$ and $D=1+s$. An obstruction above the Huber benchmark is an unrestricted endpoint maximizer with

$$
k\cdot(x_i-x_N)\ge0\quad(0\le i<N),\qquad k=g_N.
$$

If its optimum admits a history certificate with $d=0$ and all normalized demand on the last history site $n$, then **$D<1024$**. This includes any affine-optimal obstruction with that demand. The proof does not assume affine optimality or vanishing directional derivatives.

The mechanism is a competition between two requirements. The history certificate forces every substantial prefix to spend a positive amount of $\sum h_i(2-h_i)$. In a putative obstruction the lifted values and a squared-distance comparison force large gradient norms on those same prefixes. Combining the two costs more than the initial squared radius allows when $D$ is large.

## Setup

Let $a=\sqrt{2U}$, $m=1/a$, $T=m^2-m$, $t=h_n-1$ and $z=tm$. The certificate has $b_n=1-a$ and $b_i=0$ for $i<n$. We know $0<a<1$ and there are no return arcs to the minimizer. The reduced output formula and source balance give

$$
T=D+z,\qquad D=m^2-(1+t)m,\qquad
\sqrt D<m\le 1+\sqrt{D+1}.
$$

Indeed the history sources before normalization equal $a^2h_i$ for $i<n$, and $a^2(1+z)$ at $n$. Divide the history flows by $a^2$ and call the resulting flow $F$. Its sources are $h_i$ and $1+z$, and its only finite sink has demand $T$ at $n$. Its quadratic certificate is

$$
Q=\Vert x_0\Vert ^2-\Vert x_n-(1+z)g_n\Vert ^2-2T u_n-2\sum_{ij}F_{ij}I_{ij}\ge0.\tag{1}
$$

This is a positive semidefinite form on arbitrary scalar or vector data satisfying the step equations. Indeed $x_N-(1-a)y_n=a(x_n-(1+z)g_n)$ in the original output certificate. The lifted values cancel in (1) by balance. At the actual obstruction equality holds and all positive arcs have zero slack. Thus $v_i=0$ at every history site. Also $y_N=(1-a)y_n$, $v_N=0$ and $k\cdot y_n=g_n\cdot y_n=u_n$ by the terminal equation and the two positive terminal weights.

## 1. Every prefix loses a definite amount of the quadratic product

Put $p_j=\prod_{i<j}(h_i-1)$ and $p_0=1$ in this section. For each $1\le r\le n$ I claim

$$
1-p_r^2\ge\frac3{20}\left(\frac{s_r}D\right)^2.\tag{2}
$$

Here it is essential to test the **dual quadratic**, because the following signed oscillating trials need not be interpolable.

Write $p=p_r$, $\delta=1-p^2$, $x=s_r/D$ and suppose $\delta<(3/20)x^2$. In particular $p>23/25$. For each cut $1\le j\le r$, choose the scalar start $(-1)^j/p_j$. Set $g_i=x_i$ for $i<j$, so that $y_i=u_i=0$ there, $g_i=(-1)^{j-i}p_i/p_j$ and $x_j=1$. Set every later gradient equal to the free scalar $b$, including $g_n$. For $l\ge j$ we have $y_l=1-d_{lj}b$ and $u_l=b y_l$, where $d_{lj}=1+s_l-s_j$. All slacks with positive flow vanish except possibly

$$
I_{li}=(b-g_i)(1-d_{lj}b)\quad(i<j\le l\le n).
$$

Write the resulting form as $A_j-2B_j b+C_j b^2$. In each sum of the next display use $i<j\le l\le n$, put $M_j=\sum F_{li}$ over that cut and use the scalar $g_i$ of this trial.

$$
\begin{aligned}
A_j&=p_j^{-2}-1+2\sum F_{li}g_i,\\
B_j&=s_j+\sum F_{li}(1+d_{lj}g_i),\\
C_j&=D^2-s_j^2-z^2+2\sum F_{li}d_{lj}.
\end{aligned}\tag{3}
$$

These equations follow by expanding (1). In particular the term independent of the reverse flow has linear coefficient $-2s_j$.

For $0\le q\le r$, set

$$
J_q=\sum_{i<\min(l,q),\ \min(l,q)-i\ \mathrm{odd}}F_{li}p_i,
$$

where both indices are finite. Summing $p_jA_j$ through $q$ cancels all even alternating sums, while the odd ones start negative. Thus

$$
0\le\sum_{j=1}^q p_j A_j=\sum_{j=1}^q (p_j^{-1}-p_j)-2J_q
\le q\delta/p-2J_q.
$$

Each arc crossing cut $j$ appears in exactly one of $J_{j-1},J_j$. Other arcs there have nonnegative weights. Consequently

$$
pM_j\le J_{j-1}+J_j,\qquad M_j\le j\delta/p^2,\qquad
\sum_{j=1}^r M_j\le r^2\delta/(2p^2).
$$

The last inequality uses $M_j\le (2j-1)\delta/(2p^2)$.

Let $A,B,C$ here denote the respective sums weighted by $p_j$ through $r$. Then $B^2\le AC$ by positive semidefiniteness. We already have $A\le r\delta/p$. Also $d_{lj}\le D-s_j$, and $s_j\ge(1+p)j$ since each $h_i-1\ge p$ through the cuts in question. Hence

$$
C\le r D^2(1+E),\qquad E=\frac{\delta}{2p^2(1+p)},
$$

using $j(D-s_j)\le D^2/(4(1+p))$.

For the mixed term fix a reverse arc $l\to i$ and put $q=\min(l,r)$, $d=q-i>0$. Its contribution to $B$ divided by its flow is

$$
\sum_{j=i+1}^q\left(p_j+(-1)^{j-i}p_i(1+s_l-s_j)\right).
$$

Pair successive negative and positive terms of the alternating part. Each pair gives $-p_i h_j\ge-2p_i$ with $j$ the first of the pair. A last unmatched term gives $-p_i(1+s_l-s_q)$. Thus the whole expression is at least

$$
-(1-p)d-\mathbf1_{d\ \mathrm{odd}}p_i(s_l-s_q).
$$

Sum this over arcs. The first cost is at most $(1-p)\sum M_j$. The last cost is at most $(D-s_r)J_r$. Since $\sum p_j s_j\ge p(1+p)r^2/2$ and $s_r\le2r$, we obtain

$$
\frac{B}{r s_r}\ge\frac{p(1+p)}4-(1-p)E-\frac{\delta(1-x)}{2p x}>\frac5{12}.
$$

The last step uses $p>23/25$, $\delta<(3/20)x^2$ and $x(1-x)\le1/4$. But

$$
\frac{AC}{r^2s_r^2}\le \frac{\delta(1+E)}{px^2}<\left(\frac5{12}\right)^2,
$$

a contradiction. This proves (2).

## 2. The budget and a tail lower bound for the gradient

Dilate the obstructing trajectory so that $\Vert g_n\Vert ^2=1$, which is possible since $U>0$. The homogeneous identities persist. Write $G_i=\Vert g_i\Vert ^2$, $R=k\cdot g_n$, $K=\Vert k\Vert ^2$, $u=u_n$. The suffix condition at $n$ gives $R\ge0$. The gradient norms are nonincreasing for steps in $[1,2]$, by adding consecutive interpolation inequalities. Hence $R\le1$. The terminal identities imply

$$
y_n=z g_n+mk,\quad x_n=(1+z)g_n+mk,\quad
u=m(t+R),\quad K=t+(1-t)R.
$$

Define $w=tR$, $v=u-w$, $e_i=u_i-v$. For every $i<n$ the lifted point $y_i$ is a convex combination of $x_i,x_{i+1}$, so $u_i\ge k\cdot y_i\ge k\cdot x_N=(1-a)u+K=v$. Thus $e_i\ge0$. Moreover $u>0$ and $v\ge(m-1/2)(t+R)>0$, since $2tR\le t+R$.

Put $\tau_i=s-s_i$, $\rho_i=h_i(2-h_i)$ and

$$
L_i=\sum_{j=i}^{n-1}(\rho_j G_j+2h_j e_j).
$$

Contact gives $\Vert x_i\Vert ^2=\Vert x_n\Vert ^2+2\tau_i v+L_i$. Equation (1) at equality, with $g_n\cdot y_n=u$ and $\Vert g_n\Vert ^2=1$, therefore gives

$$
L_0=z^2-1+2s w.\tag{4}
$$

For each $i<n$ we have the stronger lower bound

$$
G_i\ge 1+(2+z+m)w+\tau_i v+L_i-(2+z+m+\tau_i)e_i.\tag{5}
$$

To see this, apply the distance recursion with reference point $y_i$. Interpolation gives $g_j\cdot(y_j-y_i)\ge u_j-u_i$, whence

$$
G_i\ge\Vert x_n-y_i\Vert ^2+L_i-2\tau_i e_i.
$$

Set $c=1+z+m$. Since $x_n=(1+z)g_n+mk$, both terms support $u_i$ from below and tie at $y_n$. Thus $x_n\cdot y_i\le c u_i$, $\Vert x_n\Vert ^2=1+(c+1)u$. Also $\Vert y_i\Vert ^2=\Vert x_i\Vert ^2-2u_i-G_i$. Expand the square above and substitute these identities to get (5).

## 3. Combining the estimates

Suppose $D\ge1024$. Put $b_i=(3/20)(s_{i+1}^2-s_i^2)/D^2$. By (2),

$$
\sum_{i<r}\rho_i\ge 1-p_r^2\ge \sum_{i<r} b_i.
$$

Since the $G_i$ are nonincreasing and nonnegative, summation by parts gives $\sum\rho_iG_i\ge\sum b_iG_i$. Also $2+z+m+\tau_i\le D+1+2m\le2D$, and $b_i\le(3/10)h_i/D$. Thus the negative $e_i$ terms in (5) are absorbed by the $2h_i e_i$ in $L_0$. Dropping other nonnegative terms,

$$
L_0\ge v\sum_{i<n} b_i\tau_i\ge\frac{s^3 v}{20D^2}.
$$

For the second inequality use the left endpoints of the decreasing function $s-x$ in the integral $\int_0^s (s-x)2x dx=s^3/3$.

On the other hand (4) and $s\le m^2$ give

$$
\frac{L_0}v\le\frac{m^2(t^2+2tR)}{(m-1/2)(t+R)}
\le\frac32(m+1)\le\frac32(2+\sqrt{D+1}).
$$

Here $t^2\le t$ and $2tR\le t+R$ give the weaker factor two directly. For the factor $3/2$, use $t^2\le t$ and $2tR\le t/2+3R/2$ since $t,R\in[0,1]$. Finally $s^3/D^2>D-3>30(2+\sqrt{D+1})$ for $D\ge1024$. Indeed $\sqrt{D+1}\le\sqrt D+1/64$ there and the remaining quadratic in $\sqrt D$ is positive and increasing from 32. This contradicts the preceding lower bound.

## Scope

This leaves the bounded range $D<1024$ for this certificate, the case of demand on multiple history sites, all endpoint certificates with $d>0$, and schedules outside the prescribed step range. A finite bound on the horizon alone does not solve the real-parameter problem. Neither the proof nor its checks certify a full resolution.

## Reproducible algebra check

Use Python 3.10 or later with assertions enabled. From this directory run

~~~sh
python3 -B check.py
~~~

Expect `PASS. Rational constants and 80 dual and distance tests.` The script verifies the rational margins, probes the unrestricted quadratic with balanced flows plus cycles, checks the alternating sums and confirms that the residual in (5) is the predicted positive combination of support inequalities. The probes need not be positive semidefinite or interpolable. The universal claims rely on the paper argument.
