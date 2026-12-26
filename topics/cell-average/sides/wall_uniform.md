# A uniform bound on the horizontal sides at odd half degree

The following rational telescoping estimate replaces both the range check and the integral estimate in Section 3 of [the path proof](../central/path.md#3-the-two-remaining-sides). It suffices to bound the sum of the $m-1$ terms with indices $1\le i<m$ by $3/4$ at $t=1$, $z=m(2m+1)$. The case $m=1$ is an empty sum. For $m\ge2$ put $j=m-i$ and

$$
P=4(4i-1)(2j+1)m(2m+1),\qquad
Q=3(2i-1)j (4(m+i)^2-1)(2m-i+1).
$$

Cancelling factors as in [Section 2 of the odd isotropic criterion](../central/criterion.md) gives precisely $3P/(4Q)$ for each term. For $a,b\ge0$ with $a+b=m-1$ define

$$
\begin{aligned}
S(a,b)&=9-16b+24a+38b^2+7ab+a^2+b^3+16ab^2+6a^2b-a^3,\\
C(a,b)&=(a+1)(b+1),\\
H(a,b)&=\frac{a}{m-1}+\frac{ab S(a,b)}{32(m-1)^3 C(a,b)} .
\end{aligned}
$$

The correction vanishes at the two endpoints. Its coefficients give

$$
H(i,j-1)-H(i-1,j)>P/Q.
$$

Indeed, multiply the left side minus the right side by $32(m-1)^5 Q C(i,j-1) C(i-1,j)$. After substituting $i=1+u$, $j=1+v$, the polynomial has positive constant and nonnegative coefficients. For the expansion use Python 3 with SymPy and assertions enabled. The command `python3 wall_uniform.py` reports 97 positive coefficients and minimum 18. Summing the strict differences telescopes between 0 and 1. This gives the required $3/4$ bound for all orders, hence $B(x,\pm1)\ge 1/16$ on the horizontal sides by the same argument as in the path theorem.
