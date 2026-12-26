# Angular form of the optimal-square problem

Reviewed auxiliary theorem for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), issue 726. This determines the maximizing eigenspaces. It does not identify the best bound on the entire nonnegative cone.

Let $n=\lfloor k/2\rfloor\ge1$. Let $I$ be the uniform probability integral on $[-1,1]$ and $E$ the mean of the two endpoint values. Put $C=I\otimes I$, $X=E\otimes I$, $Y=I\otimes E$. By exchanging coordinates and rescaling, the square problem asks for the maximum of

$$
\frac{X(q^2)+tY(q^2)}{C(q^2)},\qquad t=\frac{1-|\theta|}{1+|\theta|},\qquad \deg q\le n.
$$

**Proposition.** The maximum is attained by a polynomial $Q$ of parity $n$ in $x$ and even in $y$. This block has a one-dimensional maximizing space. The full maximizing space is the same unless $t=1$ and $n$ is odd, in which case it is spanned by $Q(x,y)$ and $Q(y,x)$. The sign of $Q$ may be chosen so that $Q(x,y)>0$ for all $x\ge1$ and all real $y$. In particular its real zero set stays in $|x|<1$.

The key observation is that the two boundary averages become diagonal integrals in a new pair of angles. This gives a positive matrix attached to the optimizing polynomial. Its positivity also controls values outside the original square by analytic continuation.

## 1. Discarding the lower parity

Use the orthonormal product Legendre basis indexed by $(i,j)$ with $i+j\le n$. Inside each coordinate parity block the matrix of $X+tY$ is

$$
M_{ij,uv}=\mathbf1_{j=v}\sqrt{(2i+1)(2u+1)}
+t\mathbf1_{i=u}\sqrt{(2j+1)(2v+1)}.
$$

All other entries are zero. For either block of total parity opposite to $n$, shift every first index up by one. All entries weakly increase, and every diagonal entry strictly increases. Applying the Rayleigh quotient to the componentwise absolute values of a vector therefore gives a strict improvement. We can restrict to total parity $n$.

## 2. Symmetric kernels and a sign argument

Write $x=\cos(a-b)$ and $y=\cos(a+b)$. Let $d\omega$ be normalized Lebesgue measure on the circle. The polynomial $q$ becomes the symmetric kernel

$$
A(a,b)=q(\cos(a-b),\cos(a+b)).
$$

The allowed kernel space consists precisely of real symmetric matrices on the trigonometric modes $n,n-2,\ldots$ with no mixed cosine-sine terms. Include the constant in the cosine block for even $n$. Indeed expanding the monomials gives modes in this range, and the symmetries $a\leftrightarrow b$ and $(a,b)\mapsto(-a,-b)$ force the stated matrix form. Conversely the substitution is injective since it covers the square. For $n=2d$ the polynomial and matrix spaces both have dimension $(d+1)^2$, and for $n=2d+1$ both have dimension $(d+1)(d+2)$.

The map $(a,b)\mapsto(a-b,a+b)$ preserves uniform probability on the torus, since it is a surjective homomorphism. The identity $2|\sin(a-b)\sin(a+b)|=|\cos 2a-\cos 2b|$ gives

$$
C(q^2)=\frac{\pi^2}{8}\iint |\cos 2a-\cos 2b| A(a,b)^2\thinspace d\omega(a)d\omega(b).
$$

The two opposite side integrals in each boundary average agree by total parity. Consequently

$$
X(q^2)+tY(q^2)=\frac\pi2\int |\sin 2a|\big[A(a,a)^2+tA(a,-a)^2\big]d\omega(a).
$$

Diagonalize each block in an orthonormal trigonometric basis to write $A(a,b)=\sum_i\alpha_i f_i(a)f_i(b)$, where $f_i(-a)=\sigma_i f_i(a)$ with $\sigma_i=\pm1$. Include all modes, even those belonging to zero eigenvalues. For the boundary form the coefficient of $\alpha_i\alpha_j$ in the double sum is

$$
\frac\pi2(1+t\sigma_i\sigma_j)\int |\sin 2a| f_i(a)^2 f_j(a)^2\thinspace d\omega(a).
$$

The integral is strictly positive since nonzero trigonometric polynomials have only finitely many zeros. For the area form every off-diagonal coefficient is nonpositive. In fact $h=f_i f_j$ has mean zero for $i\ne j$, so

$$
\iint |\cos 2a-\cos 2b|h(a)h(b)\thinspace d\omega(a)d\omega(b)
=-2\int_{-1}^1\left(\int_{\cos 2a>s}h(a)\thinspace d\omega(a)\right)^2 ds.
$$

This follows by expressing the absolute difference as the integral over $s$ of the squared difference of the two threshold indicators.

For $t<1$, replacing the $\alpha_i$ by $|\alpha_i|$ strictly increases the numerator if signs are mixed, while the denominator cannot increase. Thus an optimizer is positive semidefinite after a sign choice. If some eigenvalue were zero, increasing it from zero would have strictly positive first derivative in the numerator and nonpositive first derivative in the denominator. Hence every maximizing matrix is definite. This also gives simplicity. Two linearly independent definite maximizing matrices would have a nonzero singular linear combination, still maximizing because the maximizing space is a generalized eigenspace.

For $t=1$ the two blocks are orthogonal for both forms. For the area form use the displayed threshold identity and oddness of $f_i f_j$ when $\sigma_i\ne\sigma_j$. The same proof shows that each nonzero block of any maximizer is definite in that block, with no sign relation required across blocks.

## 3. Identifying the parity and excluding exterior roots

For $t<1$ the coefficient of $x^n$ in a maximizing polynomial cannot vanish. Indeed the diagonal entries at $\cos(na)$ and $\sin(na)$ in the ordinary trigonometric basis have the same strict sign by definiteness. Their sum can only come from $x^n$. To see this, expand in the basis $T_i(x)T_j(y)$ of Chebyshev polynomials. A term $\cos(i(a-b))\cos(j(a+b))$ contributes frequency $(n,-n)$ only for $i=n,j=0$. The sum of the two diagonal entries is twice the coefficient of $\cos(n(a-b))$. Simplicity and coordinate reflection symmetry now force parity $n$ in $x$ and evenness in $y$.

At $t=1$ a maximizer in this block exists by continuity from $t<1$ and compactness on the unit sphere. In each coordinate parity block the nonnegative matrix in Section 1 is irreducible for $t>0$ because the index graph is connected via the smallest pair. The top eigenvector in the block is therefore simple and has a choice of strictly positive Legendre coefficients. For $t=0$ simplicity was already proved, and nonnegative coefficients follow by taking absolute values.

When $n$ is odd and $t=1$, exchange gives a second maximizer, exhausting the two available blocks of total parity $n$. When $n$ is even, an odd-odd maximizer is impossible. Replacing both $a,b$ by $\pi/2-a,\pi/2-b$ negates $y$ and fixes $x$. This orthogonal transformation preserves each cosine and sine space when all frequencies are even. For an odd-odd polynomial it would transform each block by orthogonal congruence into its negative, impossible for a nonzero definite block. This proves the eigenspace assertions.

To prove the exterior claim, take $Q$ with nonnegative Legendre coefficients. Its angular matrix is positive definite for $t<1$ since $Q(1,1)>0$. At $t=1$ it is positive semidefinite by continuity of the normalized positive eigenvectors in the fixed parity block. If $n$ is odd the transformation just used now exchanges the cosine and sine spaces and fixes $Q$ by evenness in $y$. Both blocks are therefore nonzero and positive definite. If $n$ is even the cosine block is nonzero since $Q(1,1)>0$, and is positive definite in that block.

For $x\ge1$, $|y|\le1$ choose

$$
a=\tfrac12(\arccos y+i\thinspace \mathrm{arcosh}\thinspace x),\qquad b=\overline a.
$$

The trigonometric identity defining $A$ extends to complex arguments, so $Q(x,y)=\sum_i\alpha_i |f_i(a)|^2$. This is strictly positive. For even $n$ the positive cosine block contains the constant, and for odd $n$ the sine and cosine of $a$ cannot both vanish. For $|y|>1$ the Legendre expansion gives the same strict sign, since all $y$ indices are even and $P_l(z)\ge1$ for $z\ge1$ by the three-term recurrence. The result for $x\le-1$ follows by parity.
