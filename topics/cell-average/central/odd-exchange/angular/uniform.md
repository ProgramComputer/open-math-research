# An explicit uniform localization in odd half degree

Supporting result for the [exchange argument](../exchange.md). [Independent review](review/README.md) passed after three clarifications. No Lean or Rocq verification.

**Proposition 1.** Put $n=2m-1$, $0<t<1$. At any triple $q=B=W=0$ in the odd continuation, the two coordinates satisfy

$$
\min(m\sqrt{1-x^2},m\sqrt{1-y^2})<512,\qquad
\max(m\sqrt{1-x^2},m\sqrt{1-y^2})<4096.
$$

This gives the same [angular restrictions as in the equal-weight calculation](../../axis/finite/README.md), uniformly in the weights. It leaves the bounded radial region open.

We use the coefficients and row transfer of the exchange argument, but change its projection. Its polynomial inequality (10) fails away from the common zeros for some large degrees, as an [exact example](obstruction.md) shows. A different correction removes the growth in that example. A transfer formula for differences of neighboring corrected values then permits summation by parts in the rapidly varying coordinate.

## 1. Coefficients and choice of projection

Use the notation from Sections 1–4 of the exchange argument. After the optional reversal we use $a,b$ for the two endpoint weights, $x,y$ for the point and $U_j,W_i$ for the corresponding univariate columns in $y,x$ respectively. Put

$$
u=\sqrt{1-x^2},\qquad v=\sqrt{1-y^2},\qquad r=mu,\qquad s=mv,\qquad R=\max(1,r).
$$

The letters $r,s$ now denote angular radii. Assume $m\ge4096$. In this section we allow either order. Write $D=1/a-M$, $g_i=1/a-B_{i-1}$ and $h_i=1/a-C_i=g_i-2i$. In the region $u\le1/8$ modify the transfer (4) by taking

$$
\kappa=Du/(2mx^2),\quad \tau_x=\kappa u/(2m),\quad \tau_y=0.
$$

The choice aligns the top projection with the Euclidean norm of the derivative state in Lemma 3. All transfers are at a fixed point. Their proof uses only the values of the two scalars there, so the same identities hold. In particular (8) holds at every triple and $H_j=V_j\Theta_j^y$. Set

$$
H=V_m,\qquad \mathcal N=\sqrt{1+\kappa^2x^2},\qquad A_\ast=R_m D_m^x,\qquad D_i=D_i^x,\qquad E_j=D_j^y.
$$

Use $\mathcal N=1$ and $\tau_x=\tau_y=0$ outside that region. The chosen normalization gives $1+D\tau_x=\mathcal N^2$.

**Lemma 2.** We have $A_\ast,H>0$. For $1\le i<m$, $j=m-i$, write $\omega_j=(1+1/j)(1+1/(4i))$. Then

$$
\frac{V_j}{H\min(1,A_\ast/\mathcal N^2)}\le \frac{3.01 \omega_j}{j}\le\frac{7.6}{j},
\qquad \frac{|R_i|\mathcal N^2}{A_\ast}\le\frac{8}{\min(i,j)},
\qquad \frac{d E_m}{H}\le 1,
\qquad \frac{d\Gamma \mathcal N^2}{(1-a)(1-bN)H A_\ast}\le 3.1.
\tag{1}
$$

*Proof.* In the **original** order the spectral slope $h=(z-M)/t$ satisfies $1\le h\le3$ by the square test and the monotonicity in Section 6 of the exchange argument. For the upper bound at $t=1$, the inner endpoint sum evaluated at $M$ is less than $0.653$ by the [scalar estimates](../../criterion.md#2-two-scalar-bounds). For the summation order in (12) of the exchange argument, write $f_i=C_i/(M-C_i)$ and $g_j=B_j/(M-B_j)$ at indices below $m$. The criterion uses $\sum_{i=1}^{m-1}(f_i-f_{i-1})g_j$ with $j=m-i$. Telescoping gives $\sum_{i=1}^{m-1}f_i(g_j-g_{j-1})+f_{m-1}g_0$, so its bound also applies to the sum in the other order. The same comparison applies in Lemma 6.

The pure endpoint at $z=M+3$ is at most $1/3$. Thus $h(1)<3$ and monotonicity gives the upper bound at every $t$. In the same order $S$ of Section 1 of the exchange argument is at most $0.653th$, by the same inner sum, since

$$
\frac{z-t}{z-t C_j}\le\frac M{M-C_j}.
$$

Hence $V_m=t\gamma/(z-1)-tS\ge0.347th$. The two inner coefficients satisfy $A_i\le1.001th \omega_i/i$ and $V_j\le1.001th \omega_j/j$ with the convention of exchanging $i,j$ in $\omega_i$. Use $M-C_i=j(2m+2i+1)$, $M-B_j=(2i-1)(m+j+1)$ and $(m+i)(m+j)\ge2m^2$.

In the original order $A_\ast\ge2m\mathcal N^2/(2m+3)$, while in the reversed order

$$
A_\ast=\left(V_m^{\mathrm{orig}}-\frac{\gamma}{(z-1)(2m+D)}\right)(1+D\tau_x)\ge0.346th \mathcal N^2,
$$

using $D V_m^{\mathrm{orig}}-\ell_y^{\mathrm{orig}}=\gamma/(z-1)$ and $t(2m+D)\ge 2m$. These estimates prove the first inequality. For the second, (2) of the exchange argument gives

$$
R_i=\frac{\Gamma w_iw_j}{(1-aB_i)(1-bB_j)}\left(\frac1{2w_j}+\frac{2bC_j}{w_j(1-bC_j)}
-\frac1{2w_i}-\frac{2aC_i}{w_i(1-aC_i)}\right).
$$

The prefactor times $\mathcal N^2/A_\ast$ is at most $3.01 w_iw_j/((2i-1)(2j-1))$ since $th \mathcal N^2/A_\ast\le3.002$. The last two terms in magnitude sum to at most $1/(8i)+0.251/j$, with the symmetric bound for the first pair. For $\min(i,j)\ge2$ the ratio of the products of the linear factors is below $6.01$. For $\min(i,j)=1$ the ratio is below $10.01$ and the absolute difference in parentheses is below $0.252$. Finally $d\le(1/b-N)H$ by the top coefficient identity $V_m(1-bM)-b\ell_y=\Gamma/(1-a)>0$. This gives the last two inequalities since $E_m=b/(1-bN)$ and $a\gamma \mathcal N^2/((1-a)A_\ast)\le3.1$ in each order. $\square$

## 2. A transfer that cancels the endpoint column

Throughout Sections 2–4 order the coordinates so that $u\le v$, and suppose

$$
0<r<512,\qquad s=mv\ge 4096,\qquad u/v=r/s<1/8.
$$

Define $W_i'=W_i-(D_i/D_m)W_m$ at the point. The prime on this symbol indicates a corrected value. Set $L_m=D$, $K_m=2m$ and transfer the pair $(L_i,K_i)$ backwards by the same recurrence as $(\Theta_i^x,J_i^x)$ in (4) of the exchange proof. Put $f=f_x$ as there, $\lambda=f/(1+D\tau_x)$ and $Y_i=\lambda K_i/(2i)$ for $i\ge1$.

**Lemma 3.** We have $W_m'=0$ and for $i\ge2$

$$
W_{i-1}'=\frac{g_i}{g_{i-1}}(W_i'+Y_{i-1}-Y_i).
\tag{2}
$$

Write $\eta=1$ when $r<1$ and $\eta=0.73/\sqrt r$ otherwise. For $j=m-i\ge1$, $i\ge1$,

$$
\frac{|D_i|}{\mathcal N}\le\frac{1}{2mj}+\frac{1.25u}{\sqrt{mi}},\qquad
|W_i'|\le\eta\min\left(3.25\sqrt{m/i},\ 2.34 r\log(m/i)\right).
\tag{3}
$$

*Proof.* The two rows act on $(p_i,S_i/(2i))$ to give $f$ and $g_m W_m$. Their two-by-two determinant is $2i(1+D\tau_x)$ because each transfer from $2i-2$ to $2i$ has determinant $(i-1)/i$. Thus

$$
g_i W_i'=\lambda\left(h_i K_i/(2i)-L_i\right).
$$

Indeed substitute $g_iD_i=\Theta_i^x-h_iJ_i^x/(2i)$ and use the determinant identity in the two coefficients. From the explicit transfer,

$$
Y_{i-1}-Y_i=-\frac{(4i-1)u^2}{2i(2i-1)}\lambda(K_i+L_i).
$$

Subtract the formulas for $g_i W_i'$ at neighboring indices and use $h_{i-1}-h_i=4i-1$ to get (2).

**A norm for transfers.** For any solution $p_k$ of the Legendre value and derivative recurrences, use the state $(p_k,up_k'/k)$. Each step forward contracts Euclidean norm. Let $T_i$ be the operator norm of the map from degree $2i$ to $2m$. Then

$$
T_i\le1,\qquad T_i\le1.292\sqrt{i/m}\quad(iu\ge1).
$$

Here is the sharper bound. Reverse and rescale the state to $(u^2p_k',kup_k)/\sqrt k$. Its backward step $k\to k-1$ is

$$
M_k=\begin{pmatrix}\sigma&0\\
0&1/\sigma\end{pmatrix}
\begin{pmatrix}x&-u\\
u&x\end{pmatrix},\qquad
\sigma=\sqrt{k/(k-1)} .
$$

Direct multiplication gives $M_k^T Q_k M_k=Q_k$ with

$$
Q_k=\begin{pmatrix}1-1/k&-x/(2ku)\\
-x/(2ku)&1\end{pmatrix}.
$$

Divide by its largest eigenvalue $1+(1/u-1)/(2k)$. The normalized forms increase in the positive semidefinite order as $k$ increases. Their eigenvectors are independent of $k$, and the smaller eigenvalue after normalization is $(2ku-1-u)/(2ku+1-u)$. Therefore the backward product from $2m$ to $2i$, measured at exit with the normalized form of index $2i+1$, has norm at most one from the ordinary Euclidean norm. Its Euclidean norm is at most $\sqrt{(4iu+1+u)/(4iu-1+u)}\le\sqrt{5/3}$ for $iu\ge1$. The determinant of the product is one, so the inverse has the same norm. Undoing the rescaling gives the asserted bound. The same argument applies at $y$.

The first-solution state at the top has norm at most $\eta$. Contraction from degree one suffices for $r<1$. For $r\ge1$, put $Y=\sqrt u P_{2m}(x)$ and differentiate with respect to $\arcsin x$. It satisfies $Y''=-[ (2m+1/2)^2+1/(4u^2)]Y$. Its energy $Y^2+(Y')^2/[(2m+1/2)^2+1/(4u^2)]$ decreases from $P_{2m}(0)^2\le1/(\pi m)$ by the Wallis bound. Converting to the state gives norm at most

$$
\frac{1+1/(4m)+1/(32r^2)+1/(4r)}{\sqrt{\pi r}}\le\frac{0.73}{\sqrt r}.
$$

**The corrected column.** Since $|f|\le \mathcal N\eta$, the row $\lambda(L_i,xK_i/u)$ has norm at most $2mx\eta T_i/u$. Indeed the unscaled initial row $(D,2mx/u)$ has norm $2mx \mathcal N/u$. Consequently

$$
|Y_{i-1}-Y_i|\le 2.34 r\eta T_i/i \qquad (i\ge2),
\tag{4}
$$

where $|\lambda(K_i+L_i)|$ costs at most the row norm divided by $x$. Summing (2) gives the logarithmic bound in (3). If $iu\ge1$, the formula for $g_iW_i'$ gives

$$
|W_i'|\le \eta T_i\sqrt{(m/i)^2+(2m/(u g_i))^2}
\le 1.292\eta\sqrt{m/i}\sqrt{1+1/(2ju)^2}.
$$

Here the second inequality uses $g_i=D+(2j+1)(m+i)\ge4ij$, so $2i/g_i\le1/(2j)$. The logarithmic bound gives $2.34\eta ju\sqrt{m/i}$ using $\log(m/i)\le j/\sqrt{mi}$. Splitting at $ju=0.69$ bounds both cases by $1.62\eta\sqrt{m/i}$. If $r<1$ the logarithmic bound alone gives (3) since $\sqrt q\log(1/q)\le2/\mathrm e$ on $(0,1]$.

For $r\ge1$ and $iu<1$, put $i_0=\lceil1/u\rceil\le1.125/u$. Then $T_i\le T_{i_0}\le1.371/\sqrt r$. Sum (4) in (2) up to $i_0$ and use the stronger bound there, allowing $i_0=m$. This gives

$$
|W_i'|\le\eta\sqrt{m/i_0}(1.62+3.41\log(i_0/i))\le3.25\eta\sqrt{m/i}.
$$

The last step follows by maximizing $\sqrt q(1.62+3.41\log(1/q))$ on $(0,1]$.

**The projected differences.** The row $(\Theta_i^x,xJ_i^x/u)$ has norm at most $\mathcal N$. We claim $|J_i^x|/(2i\mathcal N)\le 1.25u/\sqrt{mi}$. If $r\ge1$, use the Wronskian formula in exchange Lemma 3 with the complex second solution $Z_k=Z_k^{\mathrm{real}}-\mathrm i\pi P_k/2$. Taking the imaginary part of a product gives the upper bound $2u^2|Z_\ast||Z_{2i}|/(\mathcal N\pi x)$ with $Z_\ast=Z_{2m}-\tau_x x Z_{2m}'$. By the [complex estimates](../../axis/finite/tail.md#1-coefficients-and-wave-bounds), $|Z_\ast|/\mathcal N\le \sqrt{1+1.5^2}\sqrt\pi/(2\sqrt r)$ and $|Z_{2i}|\le\sqrt\pi/(2\sqrt{iu})$. If $r<1$, the recurrence gives

$$
|J_i^x|/(2i\mathcal N)\le u/(2mx)+u^2(1/i+\log(m/i)).
$$

Indeed each step retains at most $(i-1)/i$ of $|J_i^x|$ and adds at most $2\mathcal N u^2$. For $i\ge4$ use $1/(2x)+1/128+2/\mathrm e<1.25$. For $i<4$, $\sqrt{i/m}\log(m/i)<0.22$ and $1/\sqrt{mi}\le1/64$. The claim and $g_i\ge2mj$ give the bound for $D_i$ in (3). $\square$
## 3. Summation in the rapidly varying coordinate

**Lemma 4.** With $j=m-i$,

$$
\left|\sum_{j=1}^{m-1} \frac{V_j}H W_{m-j}'\Theta_j^y\right|\le \frac{43}{\sqrt s}.
\tag{5}
$$

*Proof.* Put $J=\lceil8/v\rceil$, $C=\sqrt s/v$ and $Z_j=(\Theta_j^y,yJ_j^y/v)$. We bound the two ends directly and use summation by parts on the middle. To make the numerical estimates transparent, we quote costs **after multiplication by $\sqrt s$**.

For $j\ge J$, Lemma 3 gives $\Vert Z_j\Vert \le1.032\sqrt{j/m}$ using $jv\ge8$. For $j<J$, contraction from $J$ gives $|\Theta_j^y|\le3.096/\sqrt s$. Use the logarithmic bound in (3) and $\log(m/i)\le j/\sqrt{mi}\le1.002j/m$. Thus the short end with $j<J$ costs at most

$$
7.6\cdot2.34\cdot1.002\cdot8\cdot3.096\thinspace \eta r/s.
$$

For $i<J$ use $V_j/H\le3.8/m$ by (1) and $|\Theta_j^y|\le1$. This other end costs at most

$$
3.8\eta\min\left(2\cdot3.25\sqrt8,\ \frac{2.34r\cdot8(1+\log(s/8))}{\sqrt s}\right).
$$

Indeed sum the two bounds in (3) separately, using $\sum_{i<J}\log(m/i)\le(8/v)(1+\log(s/8))$ by integration.

For $J\le j\le m-J$ a backward step between the even degrees is a rotation through twice $\arccos y$, perturbed by at most $1/(2j)+1/(2j-1)\le1.034/j$ in operator norm. This follows by removing the two diagonal contractions one at a time. The difference of this rotation from the identity has both singular values $2v$. Summing the recurrence gives

$$
\left|\sum_{k=J}^j\Theta_k^y\right|\le
\frac{\Vert Z_{J-1}\Vert +\Vert Z_j\Vert +\sum_{k=J}^j1.034\Vert Z_k\Vert /k}{2v}
\le \frac{2.1}{v}\sqrt{j/m},
$$

using $\Vert Z_{J-1}\Vert \le\Vert Z_J\Vert $.

Write $c_j'=V_j/H$ and $b_j=c_j' W_{m-j}'$. On the middle interval $c_j'\le3.5/j$ and

$$
|c_{j+1}'-c_j'|\le c_j'(1/i+1/j).
$$

Indeed the ratio is the product of a decrease by $4/(4i+1)$, an increase by at most $(4j+5)/(M-C_{j+1})\le1/(i-1)$, and a decrease by at most $(4i+1)/(M-B_{i-1})\le1/j$, all as relative changes. The product of the first two factors exceeds one by at most $1/((i-1)(4i+1))$. These bounds work after exchanging the weights. Since $(g_{i-1}-g_i)/g_{i-1}\le 1/j$, (2) gives

$$
|b_{j+1}-b_j|\le\frac{3.5}{j}
\left[(1/i+2/j)|W_i'|+ |Y_{i-1}-Y_i|\right].
$$

Summation by parts bounds the middle cost by $2.1(E_1+E_2+E_3)$, where

$$
\begin{aligned}
E_1&=C\sqrt{(m-J)/m}|b_{m-J}|,\\
E_2&=3.5 C\sum\left(\frac1i+\frac2j\right)\frac{|W_i'|}{\sqrt{jm}},\\
E_3&=3.5 C\sum\frac{|Y_{i-1}-Y_i|}{\sqrt{jm}} .
\end{aligned}
$$

Use $c_{m-J}'\le4/m$ and both bounds in (3) to get

$$
E_1\le4\eta\min(3.25/\sqrt8,\ 2.34 r \log(s/8)/\sqrt s).
$$

For $E_2$ the square-root bound in (3) gives $E_2\le 3.5\cdot3\cdot3.25\cdot0.806\eta$, since

$$
C\sum_{J\le j\le m-J}\frac1{i^{3/2}\sqrt j}
\le C\left(\frac2{\sqrt{(J-1)m}}+\frac\pi m\right)\le0.806
$$

and likewise with the indices interchanged. Use $1/\sqrt{1-q}\le1+q/\sqrt{1-q}$, $\sum 1/\sqrt{ij}\le\pi$ by convexity, and $J-1\ge7/v$. Alternatively apply the logarithmic bound in (3) to obtain

$$
E_2\le \frac{3.5\cdot2.34 r\eta}{\sqrt s}
\left(\frac{\log^2(s/7)}2+\frac\pi2+2\pi\right).
$$

In the $2/j$ part use $\log(m/i)\le j/\sqrt{mi}$. For the $1/i$ part we have

$$
\sum_{i\ge J}^{m-1}\frac{\log(m/i)}{i\sqrt{1-i/m}}
\le \sum_{i\ge J}^{m-1}\frac{\log(m/i)}i
+\frac1m\sum_{i=1}^{m-1}\sqrt{j/i}
\le\frac{\log^2(s/7)}2+\frac\pi2
$$

by the same square-root and logarithm bounds and integration of two decreasing functions.

For $E_3$ use (4) with $T_i\le1.292\sqrt{i/m}$ when $iu\ge1$ and $T_i\le1.371/\sqrt r$ otherwise. Then

$$
E_3\le\frac{3.5\cdot2.34\eta}{\sqrt s}\left(1.292\pi r+1.371\sqrt r(3+\log(s/8))\right),
$$

by $\sum_{i\ge J}1/(i\sqrt{1-i/m})\le3+\log(s/8)$.

Collecting both ends and the middle gives a total cost at most

$$
\eta\left(\min(138,17.6r)+1.2r+3.41\sqrt r\right).
$$

Here the minimum combines the two bounds for the $i<J$ end, $E_1$ and $E_2$. All numerical majorants decrease in $s$ starting at $4096$. For $r<1$ this costs less than $23$. For $1\le r\le16$, use $\min(138,17.6r)\le\sqrt{138\cdot17.6r}$ to get a cost below $43$. For $16\le r\le512$, take $138$ in the minimum and use convexity as a function of $\sqrt r$ to check the two endpoints. This proves (5). $\square$

## 4. The remaining terms

**Lemma 5.** There are no triples when $r<512$ and $s\ge4096$.

*Proof.* In (8) of the exchange proof, group the $l=0$ column as in the proof of (11). At a triple the full equation divided by $A_\ast H$ becomes

$$
0=1+\sum_{j=1}^{m-1}\frac{V_j}H W_{m-j}'\Theta_j^y
+\frac{\mathcal E}{A_\ast H}+\frac1{A_\ast}\sum_{i=1}^{m-1}R_i D_i U_j
+\frac{d E_m}{A_\ast H}\sum_{i=1}^{m-1} V_j D_i S_j(y)+\mathcal I,
\tag{6}
$$

where $j=m-i$ and $\mathcal I$ is the part of that determinant with $1\le l<i<m$, divided by $A_\ast H$. In particular the large term $d U_m\sum D_i H_j$ of the previous expansion is absent. Formula (6) uses the [simpler extension](obstruction.md) with the new projection, evaluated at a triple and normalized by $A_\ast H$.

For convenience put $p_i^\ast=1+1/(iv)$ and $Z_i=|R_i|\mathcal N p_i^\ast/(A_\ast\sqrt{jv})$ in the rest of this proof. We use

$$
|U_j(y)|\le p_i^\ast/\sqrt{jv},\quad
|S_j(y)|\le 3\min(j^2,\sqrt j/v^{3/2}),\quad
|E_j S_k(y)|\le\frac{1.5p_i^\ast\sqrt k}{j\sqrt v}.
\tag{7}
$$

Indeed $|P_{2j}'|\le C_j$ and for $jv\ge1$ the complex derivative estimate improves this to $1.7\sqrt j/v^{3/2}$. Insert these bounds in $U_j=((1-bC_j)p_j+bS_j)/(1-bB_{j-1})$. The denominator after division by $b$ is at least $2mi$. For $jv<1$ use $j/m<1/s$ when estimating the derivative contribution. Finally $|yE_j|\le 1/(2mi)+v/(2j)$ by contraction of the row at $y$.

The explicit endpoint $\mathcal E$ costs less than $0.4/\sqrt s$ after normalization by (1), $|D_0|/\mathcal N\le a+u/x$ and $|f_y|\le1/\sqrt s$. The term involving $d E_m$ costs at most

$$
\frac{7.6\cdot0.5\cdot3}{m}
\sum_{j=1}^{m-1}\min(1,1/(j^{3/2}v^{3/2}))
+\frac{3.01\cdot1.25\cdot3u}{\sqrt m\thinspace v^{3/2}}\sum\frac{\omega_j}{\sqrt{ij}}
\le \frac{46}s+\frac{36.3}{\sqrt s}\frac uv.
$$

In addition to $dE_m/H\le1$, the estimate here uses $V_j\mathcal N/A_\ast\le 3.01\omega_j/j$. Multiply the bound $V_j\le1.001th\omega_j/j$ by $\mathcal N/A_\ast$ and use $th\mathcal N^2/A_\ast\le3.002$ from Lemma 2 with $\mathcal N\ge1$. The first sum is at most $4/v$ by integration. For the second use $\omega_j\le1+1/j+1/(4i)+(1/i+1/j)/(4m)$ and $\sum1/(i\sqrt{ij})\le3/\sqrt m+\pi/m$ by the square-root inequality of Lemma 4. Thus $\sum \omega_j/\sqrt{ij}<3.21$.

Write $d_i^\ast=|D_i|/\mathcal N$, $\alpha=u/v=r/s<1/8$ and $q=0.00404$. Thus $\eta\alpha\le q$, since $\eta r\le0.73\sqrt{512}$. Put $b_i=\min(3.25,2.34iu)$. Use the following upper bounds, where the last row uses $\log(m/i)\le j/\sqrt{mi}$ in (3).

$$
\begin{array}{c|c|c}
& i\le m/2&i>m/2\\
\hline
Z_i & 8\sqrt2\thinspace p_i^\ast/(i\sqrt s) &8.01/(j\sqrt{jv})\\
d_i^\ast& 1/m^2+1.25u/\sqrt{mi} & (0.5/j+1.25\sqrt2 u)/m\\
|W_i'|/\eta & 3.25\sqrt{m/i} & \sqrt2 b_j
\end{array}
$$

For $\Delta=\sum Z_i d_i^\ast$, these give

$$
\begin{aligned}
\sqrt{ms}\Delta
&\le8\sqrt2\left(\frac{1+\log m+2/v}{m^{3/2}}+1.25\cdot5\alpha\right)
+8.01(1+1.25\sqrt2\cdot3u)<22.3 .
\end{aligned}
$$

Here and below use $\sum i^{-3/2}\le3$, $\sum i^{-5/2}\le2$, $\sum i^{-2}\le2$, $\sum_{i\le m}1/i\le1+\log m$, and $u\le\alpha$. In particular the fourth term of (6) costs at most $\Delta$.

To control $\mathcal I$, replace every $W_i$ in $\Xi_{il}$ by $W_i'$. In the first part of the inner determinant sum take $l<i$, $k=m-l>j$ and use $|H_k|/H\le V_k/H$. Its magnitude is bounded by

$$
\sum_i Z_i\left[d_i^\ast\sum_{l<i}\frac{V_k}H |W_l'|
+|W_i'|\sum_{l<i}\frac{V_k}H d_l^\ast\right].
$$

The first inner sum is below $24$. To see this, extend to all $1\le l<m$. Using (1) gives the bound

$$
3.8\eta\sum_{k=1}^{m-1}
\frac{(1+1/k) b_k}{k\sqrt{1-k/m}}.
$$

If $r\le3$ take $b_k\le 2.34ku$ to obtain $3.8\cdot2.34\eta r(2+(3+\log m)/m)<24$. If $r>3$, the bound becomes

$$
3.8\eta\left[3.25(3+\log r)+2.34u(3+\log m)\right]<24.
$$

For this estimate, $\sum b_k/k\le3.25(1+\log r)$ by integrating $\min(2.34u,3.25/x)$ in $x$. The square-root inequality of Lemma 4 costs another $2\cdot3.25$. For the extra $1/k$ use $b_k\le2.34ku$. Finally $(3+\log r)/\sqrt r$ decreases above three and $\eta u\le0.73\sqrt{512}/m$.

The second inner sum is at most

$$
\begin{cases}
(3.8/m)(1/m+5u\sqrt{i/m}),&i\le m/2,\\
(7.6/m)(0.5/j+1.25u(3+\log m)),&i>m/2.
\end{cases}
$$

Indeed use (3) and sum $1/k^2$ over $k>j$ to get at most $1/j$. For the first range also use $k\ge m/2$ and $V_k/H\le3.8/k$. Thus after multiplication by $\sqrt s$, the terms of the first part with $d_i^\ast$ cost at most $24\cdot22.3/\sqrt m<8.37$. Those with $|W_i'|$ cost less than $1.1$. Explicitly, put $L=\log m$. The bound obtained by the two ranges of the table is

$$
\begin{aligned}
&\frac{8\sqrt2\cdot3.25\cdot3.8}m
\left[\frac{1}{\sqrt m}(3+2/v)+5\alpha(3+L)\right]\\
&+\frac{8.01\sqrt2\cdot7.6}{\sqrt m}q
\left[3.51+1.25(3+L)\cdot3.25\cdot3\right].
\end{aligned}
$$

Use $\sum b_j/j^{5/2}\le7.02u$ and $\sum b_j/j^{3/2}\le3.25\cdot3$.

In the second part interchange $i,l$, so $l>i$ and $k<j$. By (7) its magnitude is at most

$$
\sum_i \frac{11.4 Z_i}{\sqrt j}
\left[d_i^\ast\sum_{l>i}\frac{|W_l'|}{\sqrt k}
+|W_i'|\sum_{l>i}\frac{d_l^\ast}{\sqrt k}\right].
$$

Here $\sum_{l>i}\sqrt{m/(lk)}\le4.45\sqrt j$, by splitting at $j=m/2$ and using either $l>m/2$ or $\pi\sqrt m$. Thus the first inner sum is at most $4.45\eta b_j\sqrt j$ by (3) and monotonicity of $b_j$. Repeat the estimate of $\Delta$ with this extra $\eta b_j$ factor. For $i\le m/2$ use $b_j\le3.25$ and for $i>m/2$ use the same two sums as above. After multiplication by $\sqrt s$ the first contribution is at most

$$
\frac{11.4\cdot4.45}{\sqrt m}
\left[3.25(0.001+8\sqrt2\cdot1.25\cdot5q)+8.01q(3.51+1.25\sqrt2\cdot3.25\cdot3)\right]<1.3 .
$$

The second inner sum is at most $(1.5+5.57u\sqrt j)/m$ by (3). Applying the two ranges of the table, using $\sum b_j/j^2\le2.34u(1+L)$ and the earlier bound for $\sum b_j/j^{3/2}$, gives a cost after multiplication by $\sqrt s$ of at most

$$
\begin{aligned}
&\frac{8\sqrt2\cdot3.25\cdot11.4}{\sqrt m}
\left[\frac{2.13}{\sqrt m}(3+2/v)+5.57\cdot5q\right]\\
&+\frac{8.01\sqrt2\cdot11.4}{\sqrt m}q(3.51(1+L)+5.57\cdot3.25\cdot3)<2.6 .
\end{aligned}
$$

For these numerical comparisons use $m\ge mv=s\ge4096$. The four costs total less than $14$. By Lemma 4 and the preceding bounds, the magnitude of all terms after the leading one in (6), multiplied by $\sqrt s$, is below

$$
43+0.4+22.3/64+46/64+36.3/8+14 <64\le\sqrt s .
$$

This contradiction proves Lemma 5. $\square$

## 5. The region with both radii at least 512

We return to the complex estimate in the [equal-weight tail argument](../../axis/finite/tail.md). The larger of the two angular radii can make a mixed sum large. To handle that sum we subtract the **modified derivative at the top**, carrying along the Legendre value that comes with the unequal weights. The additional coefficient fits within the margin gained in its denominator.

**Lemma 6.** At a triple one must have $\min(r,s)<512$.

*Proof.* Suppose $512\le r\le s$. We allow $m\ge512$ in this section. Either row may come first. Normalize the two rows of (1) of the exchange argument by their respective top coefficients $A_m,V_m$. Write

$$
a_i=A_i/A_m,\quad b_k=V_k/V_m,\quad
\lambda_x=\ell_x/A_m,\quad \lambda_y=\ell_y/V_m.
$$

Then $a_m=b_m=1$. The bound on the inner endpoint sum in Lemma 2 with $m\ge512$ is $0.665$ by the same scalar estimate. It still gives $h<3$ and $V_m^{\mathrm{orig}}\ge0.335th$. Thus both $a_i,b_i$ for $i<m$ are at most $3.01\omega_i/i$, by the inner coefficient estimate there. Moreover

$$
\epsilon_x=1-a(M+\lambda_x)=\frac{\Gamma}{(1-b)A_m}\le3/z,\qquad
\epsilon_y=1-b(M+\lambda_y)=\frac{\Gamma}{(1-a)V_m}\le3/z.
$$

In particular $0\le\lambda_x\le D=1/a-M$ and the analogous bound holds at $y$.

Use $Z_n=Z_n^{\mathrm{real}}-\mathrm i\pi P_n/2$ as in Lemma 3. In the first variable write

$$
c_i=P_{2i}',\quad T_i=-u^2Z_{2i}',\quad
Q_i=T_i+1-a C_i,\quad
L_i=\frac{x T_i-(1/a-C_i)u^2 Z_{2i}}{1/a-B_{i-1}}\quad (0<i<m),\quad
L_0=-u^2 Z_0-a x .
$$

Use the same symbols at $y$, replacing $a,u$ by $b,v$. These $L_i$ now denote shifted divided differences. At the top in $x$ alone use

$$
c_m(x)=P_{2m}'(x)+\lambda_x P_{2m}(x)/x,\qquad
T_m(x)=-u^2(Z_{2m}'(x)+\lambda_x Z_{2m}(x)/x),\qquad
Q_m(x)=T_m(x)+\epsilon_x,
$$

and analogously at $y$. The quotient with zero numerator coefficient is understood as zero. The modified coordinate is nonzero at a triple by exchange Section 2. The Wronskian gives $|T_m(x)|\ge\sqrt{\pi r}$ because the added multiple of $Z_{2m}$ has real coefficient and $|Z_{2m}|\le\sqrt\pi/(2\sqrt r)$. Similarly $|T_m(y)|\ge\sqrt{\pi s}$.

Use the original odd row $\gamma q$ before multiplying it by its variable. The modified row is $G$ of the exchange argument before the optional reversal. The normalizations above yield the two tests

$$
\sum_i a_i c_i(x) U_j(y)=0,\qquad
\sum_k b_k c_k(y) W_l(x)=0,\qquad j=m-i,\quad l=m-k.
$$

Only the modified row requires division by its variable at the point. By the [shifted determinant calculation](../../odd-close/near.md#4-the-shifted-determinant), after multiplication by $u^2v^2$ and division by the modified coordinate, the product part of the determinant is

$$
\sum_{i,k=1}^m a_i b_k[Q_i(x)W_l(x)-c_i(x)L_l(x)]D^\ast _{kj},
\quad
D^\ast _{kj}=\begin{cases}
T_k(y)U_j(y)+(Q_k(y)-T_k(y))U_j(1), & j\le k,\\
c_k(y)L_j(y), & j>k .
\end{cases}
\tag{8}
$$

Indeed this calculation is linear in the columns. For the first case in $D^\ast _{kj}$ use reproduction by the derivative on the divided difference of $U_j$, and Legendre orthogonality for the added top value. For the second case use orthogonality of $U_j$ on the divided difference of $c_k$. The stated $L_i$ is the [shifted difference of the column](../../axis/finite/exchange-determinant.md), using $1/a$ or $1/b$ in place of its parameter. The endpoint correction has magnitude at most $2ab\gamma^2/(A_mV_m)<18$. Both original polynomials have nonnegative product Legendre coefficients and corner value one. Rationalizing the denominators in the corner average introduces factors $X+x,Y+y$ at $X,Y=\pm1$. In each product averaging over the modified coordinate supplies the required factor $x$ or $y$ by even parity in that variable.

In (8) replace $D^\ast _{kj}$ by $Q_k(y)U_j(y)$. The resulting sum factors as

$$
F_x F_y=\left(\sum_i a_i Q_i(x)U_j(y)\right)
\left(\sum_k b_k Q_k(y) W_l(x)\right)
$$

because $\sum_i a_i c_i(x)U_j(y)=0$.

Use $R(h)$, $D_j(v)$ and the sum $B(u,v)$ from Sections 1 and 2 of the equal-weight tail argument. In $B(u,v)$ use the coefficients $a_i$ and in $B(v,u)$ use $b_i$. The complex estimates (2)–(4) there, including the determinant estimate, hold for ordinary entries because $1/a,1/b\ge M$. In particular decreasing the endpoint weight preserves the proof using $a C_i\le C_i/M$. The bounds (5) and (7) there only use $3.01\omega_i/i$ as majorant. Thus

$$
B(u,v)\le13.10+1.16\frac{\sqrt{512r}}s<14.3,\qquad
|F_x|/\sqrt{\pi r}\ge1-14.3/\sqrt{\pi s}-0.001>0.64.
$$

To bound $F_y$ use the first test to infer $|c_m(x)|\le2\sqrt{u/v} B(u,v)/(\pi u^2)$ by taking imaginary parts of ordinary entries. We claim that for $1\le j<m$,

$$
\sqrt{\pi ju}\thinspace |W_j(x)|\le
1+\min(1.1,0.51/(iu))+
\frac{B(u,v)}{(2i+1)u\sqrt{\pi s}}.
\tag{9}
$$

Indeed $1+0.51/(iu)$ is already a bound by the column estimate in the tail argument. For the alternative, put $G_j=M-B_{j-1}=(2i+1)(m+j)$. Then

$$
(D+G_j)W_j(x)=(D+M-C_j)P_{2j}(x)+x(P_{2j}'(x)-P_{2m}'(x))
-\lambda_x P_{2m}(x)+x c_m(x).
$$

After multiplication by $\sqrt{\pi ju}$, the derivative difference costs at most $4.25i\sqrt{mj}\le1.063 G_j$ by the derivative expansion in the proof of (10) of the tail argument. The extra value costs at most $D$ since $\lambda_x\le D$. Together these two terms cost at most $1.063$ after division by $D+G_j$. The first term costs at most one, and the last uses the first test and $2\sqrt{mj}\le m+j$. This proves (9).

Now the estimates following (10) of the tail argument apply. The first term of (9) costs at most $13.10/\sqrt{\pi r}$ in $F_y/\sqrt{\pi s}$. Its minimum term costs at most $2.54/\sqrt{\pi r}$ by (6) there. For the last term, by (7) there, the numerator before division by $\sqrt{\pi r}$ is at most

$$
3.01\cdot0.381\sqrt{512/s}\ v \frac{14.3}{u\sqrt{\pi s}}<0.85 .
$$

Therefore $|F_y|/\sqrt{\pi s}>1-0.001-(13.10+2.54+0.85)/\sqrt{\pi r}>0.58$.

It remains to bound the error from the replacement in (8). For $j=0$ it vanishes. For ordinary indices $1\le i,k<m$ use (4) and Section 4 of the tail argument, with $1/a,1/b$ as column parameters. When $j>k$, $D^\ast _{kj}-Q_k U_j$ is the same determinant of two complex solutions up to sign. When $j\le k$ use $(1-b C_k)U_j(1)\le1$ and the positive Legendre coefficients of $U_j$. These estimates give a cost at most $2 B(u,v)B(v,u)$, or after division by $\pi\sqrt{rs}$ at most

$$
\frac{2\cdot14.3(13.10+1.16\sqrt{512s}/r)}{\pi\sqrt{rs}}<0.255 .
$$

For $k=m$ and $j>0$ the difference has modulus at most $2\epsilon_y U_j(1)\le(6/z)U_j(1)$. Here $i<m$, $l=0$ and only ordinary terms are used at $x$. Thus the last-row estimate of Section 4 there applies unchanged. It costs less than $0.02$ after normalization, using $U_j(1)\le1.001m/i$, $a_i\le3.01\omega_i/i$ and $\epsilon_y\le3/z$. The endpoint correction costs less than $18/(512\pi)<0.012$. These three costs total less than $0.64\cdot0.58$. Therefore a triple in this region is impossible. $\square$

If $m<512$, the first conclusion of Proposition 1 follows from $u,v\le1$. Otherwise it follows from Lemma 6. If $m<4096$, the second conclusion is automatic. For $m\ge4096$ order the smaller angular radius first and apply Lemma 5 to exclude $s\ge4096$. This proves the proposition.

## Reproduction and scope

The proof uses analytic inequalities. An optional [symbolic and numerical check](uniform_checks.py) verifies the normalized transfer form, the corrected-column recurrence, and the numerical margins using rational bounds. From this directory run the following command with Python 3 and SymPy. I used Python 3.13.5 and SymPy 1.14.0.

~~~sh
python3 -B uniform_checks.py
~~~

The expected final line is `The remaining mixed and central bounds pass.` The script assumes the reductions to those estimates. It does not check the argument in a proof assistant.

The corrected column bounds the part of the test that can grow even for large angular radii. The normalized quadratic form, supplied by the coordinating research agent, reduces the losses incurred when transferring between distant polynomial degrees. The explicit bounds still leave the compact radial region to control.
