# Independent audit of the finite tail bound

Agent-assisted open review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. **Pass for the revised [tail proposition](../tail.md).** One gap in the proof of (6) was corrected during review. No Lean or Rocq verification.

The claim concerns the [deformation](../../../deformation.md) for the isotropic odd half-degree case of [Cui, Ding and Wu, Conjecture 3.2, v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). A real simultaneous zero of $A_z,B_z,W_z$ with $C_m<z\le\lambda$ and $0\le s,t<1$ must satisfy $\max(s,t)>1-512^2/m^2$. The conclusion controls one coordinate. It does not exclude triples in the remaining region or establish the uniform inequality from the [exchange analysis](../exchange-determinant.md).

## 1. Reduction and normalization

The proof uses the **ordinary-coordinate determinant** from [Section 2 of the localization proof](../../interior/corner.md#2-a-two-variable-determinant). At a triple this determinant has zero $L_z$ contraction, including on either axis. The averaged expression differs from the squared-coordinate test multiplied by $X^2$ by an annihilated multiple of $q(Y,X)$. The multiplier is proportional to $Y A_z(s,Y^2)/(Y^2-t)$ of degree at most $2m-3$. This uses $A_z(s,t)=0$ even when $x=0$. Swapping the path alters the determinant by multiples of $q,q^\ast$ with the same multiplier degree bound, so ordering $x\ge y$ is valid. The argument requires neither the separate axis proof nor division by $x,y$.

The coefficient $A_i$ multiplying $c_i(X)W_{m-i}(Y)$ in $q=\gamma Q_z$ is $\delta(z-1)(4j+1)/[(z-C_i)(z-B_j)]$, with $j=m-i$. In particular $A_m=1$. The [scalar estimates](../../../criterion.md#2-two-scalar-bounds) bound $\sum_{i<m}r_i(M)$ by a decreasing expression below $0.664801$ at $m=512$. At $z=M+3$ one has $r_m(z)<1/3$ by $4m-1<3(z-1)$. The decreasing equation for $\lambda$ gives $\delta<3$ throughout this range. Replacing $z$ by $M$ outside $\delta$ increases the remaining factor. The two gaps and $(m+i)(2m-i)\ge2m^2$ give the multiplier $3(1+1/(2m))\le3.00293$ times $2/(2i-1)$ and $1+1/(4j)$. Since $2/(2i-1)\le(1+1/i)/i$, (1) follows.

## 2. Complex Legendre bounds

For $Y=\sqrt{u}\thinspace Z_{2i}(\cos\theta)$, $u=\sin\theta$, each real unit projection has energy derivative $-K'(Y')^2/K^2\ge0$ in the notation of the draft. At $\theta=\pi/2$ the vectors $Y,Y'$ are perpendicular. The first has magnitude $\pi b_i/2$, the second $1/b_i$ by the Wronskian and parity. The Wallis inequalities give maximum projected energy at most $\pi/(4i)$ since $K(\pi/2)\ge4i(i+1/2)$. Taking the maximum over projections costs no additional factor of two.

For the chosen shift the Wronskian gives $\Im(\overline{Z_{2i}} T_i)=-\pi/2$. Thus the upper bound on $|Z_{2i}|$ gives the lower bound on $|T_i|$. Using $T_i=\sqrt{u}(Y'-xY/(2u))$, the square of the projected derivative bound after normalization simplifies to

$$
1+\frac1{2i}+\frac1{8h^2}\le (1+.36/h)^2,\qquad h=iu.
$$

For $h\ge1/2$ the extra constant in $U_i$ is absorbed because $.36\sqrt2+1/\sqrt\pi<1.1$. For $h\le1$, $T_i(1)=-1$ in the limiting sense, and integration of $T_i'=2i(2i+1)Z_{2i}$ gives the stated $4h$ bound after division by $\sqrt{\pi h}$. The additional $C_i/z$ costs at most $1.5h^{3/2}/(\sqrt\pi\thinspace a^2)<.01h$. Both bounds hold in the overlap. The minimum defining $R$ is below $2.5$ by splitting at $h=.6$.

For (3), after extracting the displayed prefactor the bound on $L_j$ is at most

$$
\frac{z-C_j+(2j+1/u)/u}{z-B_{j-1}}
\le 1+\frac{1+1/a}{(2i+1)u}.
$$

This gives $1.002$ for $a\ge512$. The imaginary parts of $U_i,L_l$ are respectively $\pi u^2c_i/2,\pi u^2W_l/2$. Hence $U_iW_l-c_i L_l$ is real and equals $2\Im(\overline U_i L_l)/(\pi u^2)$, giving (4).

## 3. Sums and the repair of (6)

Both $P=mp$ and $Q=mq$ must be at least $512$. By symmetry the cost of the extra weights, before using $R\le2.5$, is $(5/4+1/(2m))\sum_{i<m}1/(i\sqrt{ij})$. The remaining excess is bounded by $3/\sqrt{P-1}$ from the first range and $1.1(3+\log P)/\sqrt P$ from the second. Both bounds decrease for $P\ge512$. With the factor $3.01$ the total first contribution is below $13.088081$.

The original derivation of (6) integrated the first term to infinity and left $\pi B/P$ from the second. This did not imply the claimed $2B/P$ remainder. I raised the issue with the author, who revised the proof. When $B/(Ap)<m$, the decreasing first term integrates over $(0,m)$ to $4\sqrt{AB/P}-2B/P$. The remaining correction is at most $\pi B/P$, so the net remainder is at most $(\pi-2)B/P<2B/P$. When $B/(Ap)\ge m$ one has $\pi A<4\sqrt{AB/P}$. I checked both cases in the revised file.

For (7), the factor $(1+1/i)/(2i+1)\le2/(3i)$ leaves $\min(4.01,2.5/(ip))$. Multiplying the resulting bound by $\sqrt{P/512}$ gives a nonincreasing upper bound in both $P,m$. At $512$ it is below $.380359$. The second coefficient in (5) can therefore be taken to be $3.01\cdot1.002\cdot.381<1.16$. The scaling is $(p/q)\sqrt{512/P}=\sqrt{512P}/Q$.

## 4. Main terms and unequal angles

The forward sum costs at most $\sqrt{a/b}\thinspace B(u,v)$ before division by $\sqrt{\pi a}$. The terminal shift $\delta/z$ contributes less than $.001$ after division. The resulting normalized lower bound exceeds $.64$. Taking imaginary parts in the lower-index sum and using $q(x,y)=0$ gives the factor $2\sqrt{a/b}/(\pi u^2)$ multiplying $B(u,v)$ in the bound for $|c_m(x)|$. Substitution into $W_m$ gives (9), including the factor $1/u$.

For the derivative difference in (10), the revised proof uses $|P_{2k-1}'(0)|=2k b_k$. The upper Wallis bound at $k$ works because $(2k-1/2)^2+1/4\ge4k(k-1/2)$. Moreover $(4k-1)^2/(k-1/2)=16k+1/(k-1/2)\le18m$. The contribution of the difference is at most $4.25/4$. The only exceptional undifferentiated term is at $j=1$, where the additional amount is less than $.001$. Combining this estimate with (3) gives the minimum in (10) since $.501/(iu)<.51/(iu)$.

The minimum contributes less than $2.528359$ before division by $\sqrt{\pi a}$. The potentially growing term instead uses

$$
\sqrt{512/b}\thinspace \frac{v}{u\sqrt{\pi b}}=\frac{\sqrt{512}}{a\sqrt{\pi}}.
$$

Together with $\sqrt{512/b}\thinspace v\le1$, this gives the upper bound $.828644$ for the last part before division. The normalized loss in $F_y$ is less than $.412160$, so (8) holds.

## 5. Determinant errors

In the ordinary-coordinate divided difference of $c_kW_j$ the $j\le k$ case follows by testing $\Delta_y W_j$ against $c_k$, the odd endpoint kernel for $I$ through degree $2k-1$. It contributes $(1-C_k/z)(W_j(1)-W_j(y))$ beyond $U_kW_j(y)$. If $j>k$, place $\Delta_y c_k$ against $W_j$. Orthogonality kills this term, leaving $c_k(y)L_j(y)$. The shifts by the first solution cancel from the full contraction at the two kernel zeros. For $j\le k$, $(1-C_k/z)W_j(1)\le1$ since $C_k\ge B_{j-1}$. Nonnegative Legendre coefficients give the relative difference bound $\min(2,3(jv)^2)\le2R(kv)$.

Replacing the paired entry by $U_kW_j$ leaves $F_xF_y-q(x,y)\sum_k A_k L_{m-k}(x)U_k(y)=F_xF_y$. The inner error factors into the two indicated sums since $\sqrt{i/l}\sqrt{k/j}=\sqrt{i/j}\sqrt{k/l}$. After division by $\pi\sqrt{ab}$ its upper bound decreases in $a,b$ and is below $.253552$.

The remainder at $j=0$ is zero. For $k=m$ the estimate $W_j(1)\le1.001m/i$ and $\sum i^{-2}\le1+1/4+1/9+1/3$ give $\sum_{i<m}A_iW_j(1)<13m$. Using $2\delta/z<3/m^2$ and $\log(2m/a)\le m/512$, the normalized error is bounded by

$$
\frac{3\cdot13\cdot2.5}{512\sqrt{512\pi}}(2+4/\pi)<.015542.
$$

Finally the endpoint term uses $\gamma q(1,1)=\gamma^2 Q_z(1,1)$ and $Q_z(1,1)=z^2\sum_i r_i(z)$. The exact scaled last term is $(1-1/z)(4m-1)/(\delta(4m-1+\delta))<1/\delta$. Thus the normalized endpoint cost is below $.011191$. The rounded total allowance $.287$ is strictly below the normalized main product $.64\cdot.58=.3712$. The determinant cannot vanish.

## 6. Reproduction

With Python 3.10 or newer, standard library and assertions enabled, run in this directory.

~~~sh
python3 -B check_tail.py
~~~

I ran the [independent checker](check_tail.py) with Python 3.13.5. It passed all numerical comparisons and 852 paired contractions. The comparisons use rational bounds for $\pi$ from Machin's identity, for $\log 2$ from the series for $2\mathrm{arctanh}(1/3)$ and for square roots by integer rounding. Only display values use floating point. For the contractions it evaluates Rodrigues polynomials by divided differences of monomial moments and compares to the two cases of $D^{\ast}_{kj}$ at $m=2,\ldots,9$, $\delta=1/2$, three rational arguments including zero, and a rational second-solution seed. These algebraic checks supplement the uniform argument.

The reviewed revision has SHA-256 digest 8f3679981c0ba3f72b1e13348a1408f5998fce385e3f57a6ce1441330a852e85. The earlier version with the incomplete derivation of (6) has digest c94f7b65589eb18afd2d1ec8dfb5a0e5adec92d42c18d9a2fae03786c57ac212.
