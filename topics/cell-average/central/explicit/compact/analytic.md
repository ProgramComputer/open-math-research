# Interpolation in the half degree at fixed scaled angles

Supporting argument for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review of Sections 1–5](review/review.md) passed. Sections 6 and 7 are additional applications. No formal verification. We treat the even continuation in the bounded angular region.

A large-degree test at one order normally involves as many terms as the order itself. We show that its dependence on the order admits polynomial interpolation with a rigorous remainder. For each doubling of the order, the number of orders that must be sampled to give a fixed additive error grows at most logarithmically. The estimate concerns interpolation in one variable. It leaves the sign tests, the other variables and the infinite tail open.

## 1. Which quantity to continue

Use [the two orders of projection](../projection.md) with $N=n+1=2m+1$. Fix $1/4\le t\le1$, $1/4\le\delta\le6$ **independently**. Put $C_j=(2j+1)(j+1)$, $z=C_m+\delta$, $d=z-tC_m$, $s=\cos(A/N)$ and $r=\cos(B/N)$. Keep the scaled angles $A,B$ fixed. The [effective bend](../../effective-even/horizontal.md) and all the other scalars use this $z$. Use the full definition $L^2=t^2r^2+d^2v^2/N^2$ for the vertical projection for every $t$ considered here.

Define $Y_N$ by the formula $B_0+S_1+S_2$ in projection Lemma 2 and (4), choosing one order for the whole interpolation. Use these conventions away from a common node.

* In the first order use $g(r)/r$ in place of $F$ in $\mathcal T(1\otimes D_{n-2})$ and the column operation $\mathrm{ev}-FJ$.
* In the second order use $F=f(s)$ throughout.

In particular $B_\ast$, $X$ and $M_f$ always use the explicit scalar formulas. At a candidate triple with the actual secular value of $\delta$, both conventions give zero. We interpolate the tests, **not** the secular root. Any enclosing interval for $\delta$ must cover its value at the order under test. Testing just the secular root at each sample order would not suffice.

**Theorem 1.** Let $C\ge256$ be a real center and $0<A,B\le C/4$. There is a holomorphic function on a neighborhood of $|N-C|\le C/2$ agreeing with $Y_N$ at every odd integer in this disk, with modulus at most

$$
10^{40}C^{12}. \tag{1}
$$

The same holds for the secular sum in [the horizontal proof](../../even-axis/horizontal.md). The interpolation conclusion is given in Section 5.

**Idea.** The high Legendre frequencies have to cancel against the scaling of the angles. An estimate exponential in $C$ would defeat the purpose. We use the Laplace integral for the first solution and a divided difference of complex powers for the shifted second solution. In both integrals the real part of the dominant exponent has a favorable sign. A midpoint summation formula then replaces the moving number of terms by integrals with fixed parameter domains.

## 2. Legendre solutions with a complex index

Take $\phi=A/N$ or $B/N$, $x=\cos\phi$ and $w=\sin\phi$. Write $b(\xi)=x+\mathrm i w\xi$ for $-1\le\xi\le1$. In this section $\mathrm i$ denotes the imaginary unit. Average over $\xi=\cos\theta$ with $\theta$ uniform on $[0,\pi]$. A second variable $\xi'$ is independent with the same distribution. Powers use the logarithm real on the positive ray with argument in $(-\pi,\pi)$.

**Lemma 2.** For every $\xi$ we have

$$
1/2<|b(\xi)|<2,\quad |\arg b(\xi)|\le1/2,\qquad |b(\xi)^N|\le1.
$$

**Proof.** Since $|\arg N|\le\pi/6$ and $|\phi|\le1/2$, the first two bounds follow by convex combination of $\exp(\pm\mathrm i\phi)$. In particular the real part is at least $\exp(-1/2)\cos(1/2)>1/2$. For $0\le q\le1$ replace $\phi$ by $q\phi$ in $b$ and write the result as $b_q$. The second derivative with respect to $q$ of $N\log b_q$ equals

$$
-(1-\xi^2)N\phi^2/b_q^2.
$$

Its real part is nonpositive because $|\arg(N\phi^2/b_q^2)|\le\pi/6+1<\pi/2$. At zero the real part of the function and of its first derivative both vanish. This proves the last inequality. $\square$

Define

$$
P_\ell=\mathbb E[b(\xi)^\ell],\quad
Z_\ell=-\int_0^1\mathbb E\left[
\frac{b(\xi)^\ell-(a b(\xi'))^\ell}{b(\xi)-a b(\xi')}
\right]\thinspace  da . \tag{2}
$$

Use a continuous divided difference, with $Z_0=0$ at index zero. For positive integer indices these are the ordinary Legendre polynomial and the shifted solution with initial values $0,-1$. Indeed the generating function for $P$ is

$$
p(h)=\mathbb E[(1-hb(\xi))^{-1}]=(1-2xh+h^2)^{-1/2}
$$

near zero by the substitution $\tan(\theta/2)$. The geometric sum in (2) gives the generating function $-p(h)\int_0^h p(c)\thinspace dc$ for $Z$. Applying $(1-2xh+h^2)\frac{d}{dh}-(x-h)$ to the latter gives $-1$, exactly the Legendre recurrence with those initial values.

For the ordinary derivative use

$$
D(\ell)=\ell\thinspace \mathbb E[b^{\ell-1}]
+\ell(\ell-1)x\thinspace \mathbb E[(1-\xi^2)b^{\ell-2}].
$$

This follows at integer indices by differentiating $P_\ell$ in $x$ and integrating by parts in $\theta$. For the second solution we need its first derivative with its shift held constant. Put

$$
V(\ell)=\ell(Z_{\ell-1}-xZ_\ell).
$$

This is $w^2 Z_\ell'$ at integer indices by the Legendre derivative identity, valid for $\ell\ge1$ with constant shift. In particular $V(1)=x$.

**Lemma 3.** Suppose $\ell=\sigma N+c\pm 2\mathrm i y$ where $0\le\sigma\le1$, $|c|\le2$ is real, $y\ge0$ and $\Re\ell\ge1$. Write $E=\exp(y)$ and $b_1=1+y$. Then

$$
|P_\ell|\le4E,\qquad |Z_\ell|\le16 C b_1 E,\qquad
|D(\ell)|,\ |V(\ell)|\le200 C^2 b_1^2 E.
$$

For $V$ assume in addition $\Re\ell\ge2$ or $\ell=1$.

**Proof.** Lemma 2 gives $|b^{\ell-j}|\le 2^{2+j} E$ for $0\le j\le2$. We have $|\ell|,|\ell-1|\le2C b_1$ and $|x|,|w|<2$. These estimates prove the ordinary bounds.

Write the divided difference as the integral of $\ell b_0^{\ell-1}$ on the line segment between the two arguments, with parameter in $[0,1]$. A point $b_0$ on that segment has the form $a_0 b(\xi_0)$ with $0\le a_0\le1$ and $-1\le\xi_0\le1$ by linearity in $\xi$. Thus the same estimate works since $|a_0^{\ell-1}|\le1$. This proves the $Z$ bound. For $Z_{\ell-1}$ the same argument costs another factor two, proving the bound for $V$. These integrals are holomorphic in the parameters where needed. At $a_0=0$ the segment representation is locally dominated, even allowing $\Re\ell>1/2$, by a constant times $a_0^{-1/2}$, integrable in the segment parameter. $\square$

## 3. A fixed domain for the summation

In either order let $f(i)$ denote the mixed summand and $j=m-i$. Take $D_{2i}=D(2i+1)$, and similarly for the other indices. Put $a_0=1/2$ and $a_1=m-1/2$. We need estimates for

$$
i=a_0+\sigma(a_1-a_0)\pm\mathrm i y,\qquad 0\le\sigma\le1,\quad y\ge0.
$$

For example $2i=\sigma N+1-3\sigma\pm2\mathrm i y$ and $2j$ has $\sigma$ replaced by $1-\sigma$ and the opposite sign of $y$. These and their successors satisfy Lemma 3. Outside the sum use $N,N-2$ and their predecessors. For $P_{N-3}$ simply use $|P_{N-3}|\le8$.

**Lemma 4.** For $\alpha=t,1$, the numbers $T_k(\alpha)=z-\alpha C_k$ at $k=i,i-1,j,j-1$ have modulus at least $C/16$. Also $|1/L^2|<100$.

**Proof.** Write

$$
T_k(\alpha)=2\alpha (\eta-k-3/4)(\eta+k+3/4),
\quad
\eta=\sqrt{\frac{(m+3/4)^2+(\delta-(1-\alpha)/8)/2}{\alpha}} .
$$

The real part of the principal square root does not decrease when we add a nonnegative real to its argument. Thus $\Re\eta\ge\Re(m+3/4)> C/4$. The real parts of the two factors are at least $1/2$ and $C/4$ since $-1/2\le\Re k\le\Re m-1/2$. The bound also holds at $k=m-1$ by the same argument.

For $\phi=B/N$ we have

$$
d v/N=(B/2)\left((1-t)(1+1/N)+2\delta/N^2\right)\sin(\phi)/\phi.
$$

The argument of the parentheses has absolute value at most $\pi/3$ by convexity of that sector. The power series give $|\sin(\phi)/\phi-1|<.043$ and $|r-1|<.128$, so $|\arg(\sin(\phi)/\phi)|<.044$ and $|\arg r|<.129$. The angle between $dv/N$ and $tr$ is less than $1.23$. Projecting the two squares on their common bisector gives

$$
|L^2|\ge\cos(1.23)(|dv/N|^2+|tr|^2)>.01.
$$

This proves the lemma. $\square$

**Lemma 5.** On these contours,

$$
|f(i)|\le10^{31} C^{10}(1+y)^5\exp(2y). \tag{3}
$$

The bound also holds for the middle terms of the secular sum. The terms outside each sum have combined modulus at most $10^{31} C^{12}$.

**Proof.** On the disk, $C/2\le |N|\le3C/2$, $C^2/9\le |z|\le2C^2$ and $1/4\le|d|\le2C^2$. For the lower bound on $d$ use $\Re(N(N+1))>0$. Since $|d|\ge\delta$ we have $|\rho|<2$. Also $|\rho d|\le12$ and $|a|,|b|\le9/C^2$ for $a=1/z,b=t/z$. We have $|\zeta|=|2N-1+\delta|\ge C-1$, $3\le|K|\le5$ by its product formula, and

$$
|e\zeta K|\le20,\qquad |e|\le 7/C,\qquad |h|\le3.
$$

From the explicit expressions in [the projection](../projection.md) and [the matrix notation](../../even-axis/matrix.md) this gives

$$
|X_0|,|X|,|M_f|,|E_1|<10^4,\qquad
|f_0(s)|,|f(s)|,|g(r)/r|<10^5 C^2 .
$$

Here $f(s)$ denotes the horizontal polynomial of the projection. For instance $|\lambda|\le1+84/C$, $|1-hv^2|\le13$, $|X_0|\le1+48/C$ and
$X=\lambda X_0+e\zeta K(1-hv^2)(s^2-n/(2n+1))u^2/N$, where $n=N-1$.

Use Lemma 3 at $N$ in the definitions of $\beta,\gamma$. In the latter numerator use $V(N)$ in place of $v^2Z_N'$. We obtain $|\beta|,|\gamma|\le10^6 C^2$. On degree $k>0$ the two replacements for a Legendre entry are

$$
u^2(p Z_k-Z_N(s)P_k),\qquad rv^2(\beta Z_k-\gamma P_k),
$$

and on an ordinary derivative they are
$pV(k)-u^2 Z_N(s)D(k)$ and $r(\beta V(k)-v^2\gamma D(k))$. Evaluate in the appropriate coordinate. Use degree-one derivatives on the constant. Thus the following table bounds entries after removal of $(1+y)^2\exp(y)$, using Lemmas 3 and 4 and $W_j(\alpha)=P_{2j}+\alpha D_{2j}/T_j(\alpha)$.

| Entry | Ordinary | Under $H$ | Under $J$ |
|---|---|---|---|
| $D_{2i}$ or $W_j$ | $10^3 C^2$ | $10^5 C^3$ | $10^{10} C^4$ |

For example under $H$ the derivative costs at most $4\cdot200 C^2+4\cdot16 C\cdot200 C^2$. Under $J$ it costs at most $2\cdot10^6 C^2(200 C^2+4\cdot200 C^2)$. These estimates apply also at the terminal derivative entries with $y=0$. In the two orders the mixed sums combine into the tensor operation

$$
\mathcal T(A_1\otimes A_2)=H(A_1)A_2(r)+X A_1(s)J(A_2)-F H(A_1)J(A_2),
$$

with the first-order convention of Section 1. Thus before the scalar coefficient each combined summand costs at most $10^{21} C^9(1+y)^4\exp(2y)$. Since $|4j+1|\le5C(1+y)$, the coefficient costs at most $51200 C(1+y)$ by Lemma 4. These estimates prove (3). In $B_0$ the tensor term uses the same bound with $y=0$ and a coefficient bounded by 12. In $B_\ast$ the factors involving projections are only $X$, $tr^2/L^2$, $\beta$ and the top values $p,Z_N$. Inserting the preceding bounds in projection Lemma 2 gives the stated outside estimate.

For the secular sum the interior terms have form

$$
\frac{tz(4i+1) C_j}{T_i(1)T_{i-1}(1)T_j(t)}.
$$

Use $|C_j|\le 5 C^2(1+y)^2$ and Lemma 4. At the endpoints the denominator factors not treated there are $\delta,d,z,z-1,z-t$, all bounded away from zero as above. $\square$

## 4. Proof of Theorem 1

For the combined summand or the secular summand use the following expression in place of the sum over $1\le i\le m-1$.

$$
\int_{a_0}^{a_1} f(x)\thinspace dx+
\mathrm i\int_0^\infty
\frac{f(a_1+\mathrm i y)-f(a_1-\mathrm i y)-f(a_0+\mathrm i y)+f(a_0-\mathrm i y)}{\exp(2\pi y)+1}\thinspace dy . \tag{4}
$$

For odd integer $N$ in the disk this is the finite midpoint Abel–Plana formula. For completeness, integrate $\pi\cot(\pi x) f(x)$ counterclockwise on a rectangle with real endpoints $a_0,a_1$ and heights $\pm T$. Divide by $2\pi\mathrm i$. By the residue theorem the result is the desired sum. There are no poles of $f$ by Lemmas 3 and 4. In the upper half replace $\cot(\pi x)$ by $-\mathrm i$ plus the difference, and in the lower half use $+\mathrm i$. Deform the two constant parts onto the real segment by Cauchy's theorem. The differences are $O(\exp(-2\pi T))$ on the horizontal sides so those integrals tend to zero by (3). On the vertical sides the differences are $\pm2\mathrm i/(\exp(2\pi y)+1)$, with the plus sign above the axis. This gives (4).

For complex $N$ use the same expression, parametrizing the segment as in Section 3. Lemma 5 gives a locally uniform integrable bound on the vertical integrals. Indeed $(1+y)^5\exp(-(2\pi-2)y)$ has integral less than 2 by direct integration. Each integrand is holomorphic in $N$. The bounds and the strict sector margins in Lemmas 2–4 allow a neighborhood of the closed disk. Thus (4) is holomorphic there. The segment has length at most $C$. Together with the bound on the four vertical terms and the terms outside the sum this proves (1). $\square$

## 5. Sampling only at integer orders

Let $C,H,k$ be positive integers with $C+H$ odd and $C\ge256$. Choose $R=C/(2H)>2k-1$. Let $p$ of degree at most $2k-1$ interpolate the $2k$ values at odd orders $C\pm(2j+1)H$, $0\le j<k$, in the variable $x=(N-C)/H$.

**Corollary 6.** Under the assumptions of Theorem 1, for $|x|\le1$ real and $N=C+xH$ an odd integer, the error is bounded by

$$
|Y_N-p(x)|\le
10^{40} C^{12}\frac{R}{R-1}
\prod_{j=0}^{k-1}\frac{(2j+1)^2}{R^2-(2j+1)^2}. \tag{5}
$$

**Proof.** Use the holomorphic extension from Theorem 1. Put $\omega(x)=\prod_{j<k}(x^2-(2j+1)^2)$. The interpolation error is the contour integral of $Y_{C+Hz}\omega(x)/((z-x)\omega(z))$ over $|z|=R$, divided by $2\pi\mathrm i$, by summing residues. Use $|z-x|\ge R-1$ and bound each numerator and denominator factor separately. At an interpolation point the result follows directly. $\square$

Take $R\ge4k$. Each factor is then at most $1/3$. Hence for fixed additive tolerance and center size of order $M$, $k=O(\log M)$ suffices. On $[M,2M]$ for large integer $M$ take the same $H$ of order $M/(8k)$, rounded down, with centers spaced by $2H$ and the prescribed parity. For example take the first center in $[M,M+1]$. The samples of consecutive centers overlap in all but one point. This costs $O(\log M)$ distinct samples on the whole interval, with some samples lying outside the target interval. It applies for fixed $A,B\le M/4$. The product in (5) gives better constants than the uniform factor $1/3$.

For a sign certificate one still needs joint bounds on the interpolation polynomial at each scaled angle and weight. It is not enough for the values at sample orders to be positive.

## 6. A sufficient range test without polynomial root finding

Let $a_j=(2j+1)^2$ and let $l_j$ be the Lagrange basis on the $k$ squared nodes. Pairing opposite nodes gives

$$
p(x)=\sum_{j<k}l_j(x^2)
\left(\frac{1-x/(2j+1)}2Y_{C-(2j+1)H}+
\frac{1+x/(2j+1)}2Y_{C+(2j+1)H}\right).
$$

The polynomial has degree at most $2k-1$ and the right values. The inner coefficients give a convex combination for $|x|\le1$. For $0\le u\le1$ the product formula for $l_j(u)$ shows that its sign, when nonzero, is $(-1)^j$ and its magnitude is bounded by $|l_j(0)|$. Since the basis sums to one, a common enclosure $[l,h]$ for the samples therefore gives

$$
Y_N\ge l-(h-l)\sum_{0\le j<k,\ j\text{ odd}}|l_j(0)|-\epsilon
$$

where $\epsilon$ is the bound in (5). The letters $l,h$ here denote enclosure endpoints only. We may choose different enclosures for different angles and weights.

For a concrete test take $M=2^b$ for each $12\le b\le36$, $H=M/1024$, $k=128$ and centers from $M+1$ through $2M+1$ with spacing $2H$. Each interval $[M,2M]$ requires just 768 distinct odd sample orders. For every center we have $\epsilon<10^{-6}$ and the negative mass is below $.9$. Thus an enclosure $[l,2l]$ with $l\ge10^{-4}$ would suffice.

Run `python3 -B stencil.py` here with Python 3.9 or newer and assertions enabled. The [checker](stencil.py) evaluates the mass by rational products. For (5) it uses the smallest center for $R$ and the largest for $C^{12}$. The 25 lines list $M,H,k$, the number of samples, the extreme sample orders and rounded values of the error bound and mass. The first and last sample orders on the first line are 3,077 and 9,213. This checks the interpolation margins, not the sample values.

## 7. Small weights

Using the denominator estimate suggested in the review, the same statements hold when $0<t<1/4$, $t\le\delta\le6$ and $1\le B\le C/4$, with $0<A\le C/4$ as before. The lower bound on $B$ is available for large orders at common nodes by the [lower radius bound](../sharpen/small.md) and $\sin x\le x$ for $x\ge0$.

Here are the changes. In Lemma 4 put $h=m+3/4$ and $w=k+3/4$. Then

$$
T_k(\alpha)=2(h-\sqrt\alpha\thinspace w)(h+\sqrt\alpha\thinspace w)
+\delta-(1-\alpha)/8 .
$$

The real parts of the factors are at least $1/2$ and $C/4$ respectively. Thus $|T_k(\alpha)|\ge C/4-6>C/16$. In the formula for $dv/N$ the real part of the parentheses is at least $3/4$, since $|\arg N|\le\pi/6$. Therefore $|dv/N|\ge.957\cdot3/8$ and the bisector estimate gives $|L^2|>.01$ again.

For Lemma 5 use $\Re d\ge3C^2/64$ by $\Re(N^2)\ge C^2/8$. The other estimates persist. Where a division by $\delta$ occurs use $|e\zeta K/\delta|<2$ directly from the [bend formula](../../effective-even/horizontal.md) and $t/\delta\le1$ in the top secular summand. This removes the dependence on any lower bound on $\delta$.
