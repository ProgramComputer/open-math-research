# Distinct chord sums in a fixed linear-coefficient family

Let $p\gt 3$ be prime. Fix $A\in\mathbb F_p$ and a subset $S\subseteq\mathbb F_p$ of size $m$. Write $f(x)=x^3+Ax$. For $b\in\mathbb F_p$ let $R_b$ consist of the affine points $(z,w)$ on $w^2=f(z)+b$ obtained as follows. Take $x,u\in S$ with $x\ne u$ and choose any $y,v$ satisfying $y^2=f(x)+b$ and $v^2=f(u)+b$. Put

$$
\lambda=\frac{v-y}{u-x},\qquad z=\lambda^2-x-u,\qquad w=\lambda(x-z)-y.
$$

These formulas make sense even for singular members. On a nonsingular curve they are exactly the generic order-two addition rule.

**Theorem.** If $24\le m$ and $m^2\le p$, then for every nonnegative integer $T$,

$$
m^2 \bigl|\lbrace b\in\mathbb F_p:|R_b|\le T\rbrace\bigr|
\le (12m+5120T)p.
$$

**Consequence.** For any real $\kappa\gt 1$, the fraction of all $b$ for which $|R_b|\le m^2/(5120\kappa)$ is at most $12/m+1/\kappa$. Apply the theorem with the integer part of this threshold. For $m=\lfloor\sqrt p\rfloor$, this gives a positive proportion of the group for most nonsingular members. Indeed $m^2\ge p/4$ and the group has at most $2p+1\le 3p$ points by counting the two possible ordinates and infinity. Thus the proportion exceeds $1/(61440\kappa)$ outside the exceptional set, on nonsingular members. At most two values of $b$ give singular members by the discriminant. The set $S$ must be fixed before varying $b$. This leaves the question for an individual prescribed model open.

## 1. Available inputs

Let $N_b$ count all affine inputs over $S$, and let $U_b$ consist of the abscissas supporting them. Write $h_b=|U_b|$. For the quadratic character $\chi$ extended by zero, $N_b-m=\sum_{x\in S}\chi(f(x)+b)$. For any $a,c\in\mathbb F_p$ the correlation $\sum_b\chi(b+a)\chi(b+c)$ is $p-1$ if $a=c$ and $-1$ otherwise. For the latter, count pairs $y^2-v^2=a-c$ via the nonzero factor $y-v$ and the uniquely determined factor $y+v$. Equivalently, sum $(1+\chi(b+a))(1+\chi(b+c))$ over $b$ and use $\sum_b\chi(b)=0$.

Each fiber of $f$ has size at most three. Expanding the square gives

$$
\sum_b(N_b-m)^2
=p |\lbrace (x,u)\in S^2:f(x)=f(u)\rbrace|-m^2\le 3pm.
$$

Since $N_b\le2h_b$, at most $12p/m$ shifts have $4h_b\lt m$. For every other shift $h_b\ge6$. The ordered pairs $P_b=\lbrace (x,u)\in U_b^2:f(x)\ne f(u)\rbrace$ then satisfy

$$
|P_b|\ge h_b^2-3h_b\ge h_b^2/2\ge m^2/32.
$$

## 2. A chord determines its shift

Choose one ordinate for each $x\in U_b$. For $t=(x,u)\in P_b$ denote the resulting output abscissa by $z_b(t)$. Its output point belongs to $R_b$. Indeed the monic polynomial $f(X)+b-(y+\lambda(X-x))^2$ has roots $x,u$ and quadratic coefficient $-\lambda^2$, so its third root with multiplicity is $z_b(t)$. Negating the line ordinate gives $w$.

For a fixed input pair write

$$
s=x+u,\quad D=(x-u)^2,\quad K=x^2+xu+u^2+A,\quad F=f(x)+f(u).
$$

Define $L_t(Z)=Z+s$ and $Q_t(Z)=K^2-2F L_t(Z)+D L_t(Z)^2$. At $z=z_b(t)$ we have $L_t(z)=\lambda^2$ and $K=\lambda(y+v)$ by factoring $f(x)-f(u)$. In particular $K\ne0$ and $L_t(z)\ne0$. Using $(y+v)^2=2F+4b-D\lambda^2$ gives

$$
Q_t(z)=4b L_t(z).
$$

Thus for this fixed pair the output abscissa determines $b$.

## 3. Different unordered pairs

Take eligible pairs $t,t'$ from $S^2$, with different underlying unordered pairs. An output abscissa common to both pairs **at the same shift** is a root of

$$
H(Z)=Q_t(Z)L_{t'}(Z)-Q_{t'}(Z)L_t(Z).
$$

This polynomial has degree at most three and is nonzero. Indeed, if it vanished identically, evaluation at $-s$ would give $K^2(s'-s)=0$. Hence $s'=s$. Cancel the common linear polynomial to obtain $Q_t=Q_{t'}$. The quadratic coefficients give $D=D'$. In odd characteristic the sum and squared difference recover the unordered pair, a contradiction.

There are at most three abscissas of such same-shift collisions, each determining a unique shift. This argument allows every choice of ordinates, even choices varying with the shift.

## 4. Counting repeats and distinct targets

Let $E_b$ count ordered pairs $(t,t')\in P_b^2$ with $z_b(t)=z_b(t')$. There are at most $m^2$ choices for the first pair. Its two possible orderings as the second pair cost at most $2p$ shifts in total. Each remaining second pair costs at most three. Therefore

$$
\sum_b E_b\le m^2(2p+3m^2)\le 5pm^2.
$$

The fibers of $z_b$ have total size $|P_b|$ and sum of squared sizes $E_b$. Their number is at most $|R_b|$, since each abscissa has a witnessed output point. Cauchy–Schwarz yields $|P_b|^2\le |R_b|E_b$.

For each shift with $4h_b\ge m$ and $|R_b|\le T$ it follows that $m^4\le1024TE_b$. Sum this inequality, adding at most $12p/m$ sparse shifts separately, to get

$$
|\lbrace b:|R_b|\le T\rbrace|\le\frac{12p}{m}+\frac{1024T}{m^4}\sum_b E_b
\le\frac{12p}{m}+\frac{5120Tp}{m^2}.
$$

This proves the theorem. The proof uses no distribution assumption on $S$.
