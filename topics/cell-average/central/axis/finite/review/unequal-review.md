# Independent audit of the mixed-scale bound

Agent-assisted open review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. **Pass for the [mixed-scale proposition](../unequal.md)** using the [revised tail proof](../tail.md) and its [independent audit](tail-review.md). No Lean or Rocq verification.

At an interior triple of the [deformation](../../../deformation.md) with $x\ge y$ the argument gives $a<512$ and $b<10^{10}$. This is a bound on the two radii $m\sqrt{1-x^2}$ and $m\sqrt{1-y^2}$. It gives no cutoff in $m$ and leaves the bounded region open.

## 1. Range and coefficients

Assume $b\ge10^{10}$. Then $m\ge b$ and the tail result gives $a<512$. The coefficient proof in Section 1 of that result needs only $m\ge512$. Its scalar sums give $\sum A_i\sqrt{i/j}<9.4564$ over inner indices. The factor $D_j(v)$ in the endpoint estimate is harmless because $(i/m)^{3/2}D_j(v)\le1+.501/b$. Thus the stated $.99M$ lower bound on $q(1,y)$ follows. Also $q(1,1)\le z+2(z-1)$ from the scalar kernel terms. At a zero the derivative bound yields $a^2\ge.99m^2/(3.01M)\ge33/301>1/16$.

For $h=iu\le1/3$, after dividing by $\sqrt{\pi h}$ the extra $C_i/z$ is at most $1.5 h/(\sqrt\pi a^{3/2})$. Adding $4h$ gives less than $12h$. For $h\ge1/3$ the direct estimate gives less than $4$. Thus $R_x$ is valid. In (1), $R_x(iu)D_j(v)\le4+6.012u/v$ and $u/v=a/b$. The normalized loss in $F_x$ is below $.000221$.

## 2. Partial sums

At $\theta=\pi/2$ for degree $2k-1$ the two lengths are $1/(2k b_k)$ and $\pi k b_k$. The Wallis bounds apply because $(k-1/2)(k+1/2)\le k^2$ and the terminal energy denominator is at least $4k(k-1/2)$. For $jv\ge1$ the normalized projected derivative bound is at most $\sqrt{1.5\pi(1+1/3+1/8)}<6$ in units of $\sqrt{jv}$. For $jv\le1$, integration from the endpoint uses $(2j+1)(2j+2)\le12j^2$ and gives $8\sqrt\pi<15$ in units of $(jv)^{3/2}$. In the latter range both $|1-y|$ and $B_j/z$ fit within $4\sqrt{jv}$ together. This proves the bound $40(m/i)\sqrt{jv}$ after multiplication by $z/(z-B_j)\le2.01m/i$. The $P_0^\ast$ exception is valid since $1/z\le\sqrt v$ and $v^2\log(2/v)\le2\sqrt v$.

Put $g_i=d_i f_i$. With $g_0=0$ the exact sum in (3) is

$$
\sum_{i=1}^r (g_i-g_{i-1})P_{m-i}^\ast-g_r P_{m-r-1}^\ast.
$$

The increment estimate uses $(d_i-d_{i-1})/d_i\le 2i/[m(j+1)]$ and the backward bound at $i-1$. The interior cost is $180\pi$ in units of $Cu\sqrt b/m$. The boundary cost in the same units is at most $60\min(\sqrt{i/j},\sqrt{mj}/i)\le120$. Their sum is below $1000$.

For the two applications, the derivative increments cost at most $4.25/\sqrt\pi$ and $4.25\sqrt\pi/2+16$ in units of $u\sqrt{iu}$ for $u^2 c_i$ and $U_i$ respectively. The first array in (2) then has increment constant at most $2.5+12/(a\sqrt\pi)<30$. For the second use $u^2\omega_i=(2/\pi)\Im(\overline U_i T_m)$ to obtain $120/\sqrt\pi<68$. Its terminal value has magnitude at most $3u/m$ by $|c_m|\le M$. This verifies the backward estimate with $C=100$. For the first array the two full kernel sums leave $-v^2 u^2 c_m(x)q(1,y)/(M\sqrt a)$. Dividing uses $u\sqrt b/(mv^2)=a/b^{3/2}$. For the second array use $a/(mu)=1$. These give (4) and (5) with the stated directions and scales.

## 3. Split and the second main term

Subtracting the top derivative gives the sign $T_l-T_m=u^2\sum_{h=l+1}^m(4h-1)Z_{2h-1}$. The relative cost is bounded by $4.25/4$, leaving the total below $2.1$. The imaginary part of $N_k$ equals $\pi u^2 V_k/2$. In the averaging formula for $V_k$ the numerator weights sum to $z-C_l$. The recurrence bounds adjacent Legendre differences by $2u$, so the inner differences cost at most $5ku$. The exceptional term costs at most $6u$. The change of denominator in the successive difference uses $B_{l-1}-B_{l-2}=4l-3\le4m$ and contributes at most $24u$. All together the successive difference costs at most $(4+3+24)u$. The integral in (8) gives coefficient $3.8\cdot4\sqrt{4.01\cdot2.5}<50$.

The extracted term in $F_y$, divided by $\sqrt{\pi b}$, is bounded by $50|c_m|v/(m\sqrt b)\le 50\cdot1.1\cdot10^5/(b\sqrt a)\le.0011$. The constant part costs less than $202$ before normalization. For the remaining terms the identity for $T_k$ follows from the three-term recurrence and the derivative identity. The bound on $p_k$ extends to real $1\le k\le m-1$ because the coefficient argument is algebraic on that interval. There are at most ten intervals of monotonicity and the two jumps to zero. Positivity and $p_k\le9.12$ give the stated total variation $120$. In summation by parts the two boundary terms use $V_1,V_{m-1}$. The bounds $|V_k Z_{2k\pm1}|\le24a/\sqrt b$ and $|V_{k+1}-V_k|\le100u$ give a combined cost at most $6880a/\sqrt b$. Thus the normalized loss in $F_y$ is below $.004388$.

## 4. Remainder and checks

The split of the first-coordinate determinant has the term $+x\omega_i/d_l^\ast$. Its regular part uses the single-product estimate from the tail proof since $\Im N_k=\pi u^2 V_k/2$. For $k\ge j$ the forward and backward versions of (2) give $u^2|\omega_i|/a\le150uj\sqrt{i/m}$. The sum in $k$ here is over $j\le k<m$ only. For $k<j$ the correct upper index in (5) is $i=m-k-1$. The two partial sums give a coefficient $(1+2/\pi)\sqrt\pi<4$, and (8) leaves $2\cdot10^7/(\pi b\sqrt a)$. For $k=m$, use the decreasing bound $156[2+2(\log(8m)+8)/\pi]/(m\sqrt{\pi b})$.

After division by $\pi\sqrt{ab}$ the regular part costs less than $.026$. The two regions of the extracted term cost less than $.221$ and $.002$. The last row and endpoint each cost less than $.001$. The total $.251$ is below $.99\cdot.98$. This rules out the assumed triple.

With Python 3.10 or newer, standard library and assertions enabled, run in this directory.

~~~sh
python3 -B check_tail.py
python3 -B check_unequal.py
~~~

I ran both with Python 3.13.5. The [first checker](check_tail.py) encloses $\pi$ and $\log 2$ and supplies integer rounding for rational square roots. The [second checker](check_unequal.py) passed the numerical comparisons and 30 exact algebraic tests of the endpoint kernels, partial summation, transfer formulas and derivative split. These use $m=2,\ldots,11$, $\delta=1/2$, three rational arguments and a free rational seed for the second solution. They test the identities independently of the large-radius estimates. Floating point is used only to display the results.

The reviewed draft has SHA-256 digest 7690920676f6b874e52dca9264a3ce61ad8df4307b66837017ac57721d7ba194.
