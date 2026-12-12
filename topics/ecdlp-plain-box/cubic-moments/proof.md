# Second moments for the cubic family over the square-root interval

Put $H=\lfloor\sqrt p\rfloor$ and take $p>3$ prime. For $0\le X\le H$, let $S=\lbrace 1,\ldots,X\rbrace$. Write $W_b$ for the number of pairs $(x,y)\in S\times\mathbb F_p$ satisfying $y^2=x^3+b$. The nonsingular members of the family are exactly those with $b\ne0$, since the discriminant is $-432b^2$. Put $T=\sum_{x\in S}\chi(x)$ for the quadratic character extended by zero. Let $e$ indicate the existence of integers $1\le r<s\le X$ satisfying $r^2+rs+s^2=p$. We prove

$$
\sum_{b\ne0}(W_b-X)^2+T^2=p(X+2e)-X^2.
$$

**Character correlation.** Each $a$ has $1+\chi(a)$ square roots, giving $W_b-X=\sum_{x\in S}\chi(x^3+b)$. For $c\ne d$, count pairs of square roots of $b+c$ and $b+d$ and sum over $b$. The difference of the squares is $c-d$. Their difference is nonzero and their sum is determined by their difference. As two is invertible, this is a bijection with the nonzero field elements. The linear character sums vanish, so $\sum_b\chi(b+c)\chi(b+d)=-1$. For $c=d$ the sum is $p-1$. Double-counting the square gives $pC-X^2$, where $C$ counts the ordered pairs in $S^2$ with equal cubes. The $b=0$ contribution is $T^2$ because $\chi(x^3)=\chi(x)$.

**Collisions.** The cube map is injective on the entire field if $p\equiv2\pmod3$, since three is coprime to $p-1$. Suppose $p\equiv1\pmod3$ and $1\le r<s\le H$. Equality of the cubes is equivalent to divisibility of $Q(r,s)=r^2+rs+s^2$ by $p$. We have $0<Q(r,s)<3p$. Squares modulo three are zero or one, and $Q(r,s)\equiv(r-s)^2\pmod3$, ruling out $2p$. Thus the condition is precisely $Q(r,s)=p$.

Here is an elementary proof of existence at the full interval. Choose a nontrivial third root of unity $w$. The $(H+1)^2>p$ pairs of integers between zero and $H$ give two with equal value of $a-wb$ in the field. Their differences $x,y$ satisfy $x=wy$ modulo $p$, are bounded in absolute value by $H$, and are not both zero. Thus $Q(x,y)$ is a positive multiple of $p$. If $xy\le0$, then $Q(x,y)\le\max(x^2,y^2)\le H^2<p$, a contradiction. Change both signs if necessary to get positive entries. They are unequal since $w\ne1$ and both entries are smaller than $p$. Their cubes agree. Sorting them gives a pair as required.

For uniqueness take sorted solutions $(r,s),(u,v)$. In the field the product $(rv-su)(ru-sv)$ vanishes, by subtracting $rsQ(u,v)$ from $uvQ(r,s)$. All four products lie strictly between zero and $p$. Since $ru<sv$, we must have $rv=su$ over the integers. Then $r^2Q(u,v)=u^2Q(r,s)$, which forces $r=u$ and $s=v$. It follows that $C=X+2e$, with $e=1$ at $X=H$ exactly for $p\equiv1\pmod3$. As $X$ increases the extra two ordered pairs first enter when $X$ reaches the larger coordinate.

**Within a parameter orbit.** Fix $b_0\ne0$. For $u\ne0$, substituting $(x,y)\mapsto(u^2x,u^3y)$ changes the equation with parameter $b_0$ to the one with parameter $b_0u^6$. Each resulting coefficient has at most six preimages, using the root bound for a degree-six polynomial. For any natural $D$, sum the squares over the scalars with $(W_{b_0u^6}-X)^2\ge D^2$. If $B$ is their number, the result above gives

$$
D^2 B\le 6\bigl(p(X+2e)-X^2-T^2\bigr).
$$

For $X\ge10$, every scalar for which $2W_{b_0u^6}\le X$ has deviation of magnitude at least $D=\lceil X/2\rceil$. Since $X^2\ge X+2e$ and $T^2\ge0$, the last right-hand side is at most $6(p-1)(X+2)$. If $L$ is the number of such scalars, $X^2 L\le24(p-1)(X+2)$, and $5(X+2)\le6X$. Hence $5XL\le144(p-1)$.

**Scope.** These identities and inequalities count affine input points over specified families of coefficient values. The general prescribed-model coverage question in §11 Problem 1 remains open. Lemma F in the source already proves the order of the concentration bound and at most two ordered cube collisions. The restricted moment evaluates their contribution exactly and gives an explicit smaller constant for the displayed family and range.
