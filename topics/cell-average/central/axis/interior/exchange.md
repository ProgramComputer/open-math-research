# A finite exchange identity for a possible effective proof

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. See the [agent-assisted review](../finite/review/README.md). No Lean or Rocq coverage. Use the [localization notation](corner.md), $m\ge 2$, $C_m<z\le\lambda$, $\delta=z-C_m$ and $q=\delta(z-1)Q_z/z^2$. The limiting equation $f(a)=f(b)$ has a finite analogue up to an error from a single degree layer of the product orthogonal basis. The coefficients of the error have a uniform sign.

Let $W_0=1$ and

$$
W_i(X)=P_{2i}(X)+\frac{D_{2i-2}(X)}{z-B_{i-1}},
\qquad D_l=P_{l+1}'.
$$

Then

$$
\begin{aligned}
Xq(X,Y)-Yq(Y,X)
&= 2m(W_m(X)-W_m(Y))\\
&\quad-\sum_{\substack{i+j=m\\
i>j\ge1}}
b_{ij}\big(W_i(X)W_j(Y)-W_i(Y)W_j(X)\big),\\
b_{ij}
&=\frac{\delta(z-1)(4i+1)(4j+1)}{(z-B_i)(z-B_j)}
(\gamma_j-\gamma_i)>0,\\
\gamma_i&=\frac{2i(z-B_i)}{(4i+1)(z-C_i)} .
\end{aligned}
$$

To see this, write $Q_z(X,Y)=X p(X^2,Y^2)$ in the original normalization. With $U=X^2,V=Y^2$ put $H_i(U)=(4i+1)zW_i(X)/(z-B_i)$ for $0\le i<m$. These are endpoint evaluation kernels of the orthogonal increments for $\mu_z$. Let $K_l$ reproduce endpoint evaluation through degree $l$ for $U\mu_z$. By the product expansion, $p=\sum_{j=0}^{m-1}H_j(V)K_{m-1-j}(U)$. Now

$$
U K_{i-1}(U)=\sum_{r<i}H_r(U)+\frac{2iz}{z-C_i}W_i(X).
$$

Indeed the difference between the left side and the sum is orthogonal to all degrees below $i$ for $\mu_z$ by reproduction. The coefficient of $W_i$ is fixed by setting $U=0$, using $D_{2i-2}(0)=-2iP_{2i}(0)$ and $W_i(0)=P_{2i}(0)(z-C_i)/(z-B_{i-1})$. This also applies to $i=m$ without an assumption on the norm of $W_m$. The lower product layer in $U p(U,V)$ is symmetric. The term $i=m,j=0$ gives $2mW_m$ after normalization, and grouping the remaining terms under exchange proves the formula.

For the sign, multiply $\gamma_i-\gamma_j$ by the positive factor $(4i+1)(4j+1)(z-C_i)(z-C_j)/(2(i-j))$. Substitution of $z=C_{i+j}+\delta$ gives

$$
\delta^2+\delta(2i^2+2j^2-i-j-1)
-8ij(i^2+j^2)-28i^2j^2
-4(i^3+j^3)-22ij(i+j)-4(i^2+j^2)-11ij-i-j.
$$

This is negative using $\delta<4$, $i,j\ge1$. Also

$$
\gamma_j-\gamma_i\le \frac{2C_i}{(4i+1)(z-C_i)}\le\frac1{2j},
$$

by expanding $\gamma_i=1/2-1/(2(4i+1))-2C_i/((4i+1)(z-C_i))$. Thus $b_{ij}\le150/j$ using $z-1\le 3m^2$ for $m\ge3$, $z-B_i\ge mj$ and $z-B_j\ge mi$. On the real cell $|W_i|\le z/(z-B_{i-1})\le3m/(2j)$ and $|W_j|\le3$. Consequently the error after division by $2m^2$ is $O(1/m)$ uniformly on the entire cell.

Finally $2mW_m=(2m/(2m+\delta))(XP_{2m}'+\delta P_{2m})$. Thus the pure part is also close to the normalized difference of $XP_{2m}'(X)$ and $YP_{2m}'(Y)$. A direct determinant estimate still needs to control the divided differences of the error, since small values of a polynomial alone need not bound those contractions.
