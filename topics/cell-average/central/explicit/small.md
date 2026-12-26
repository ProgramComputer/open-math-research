# Completing the path at small weights

The [strip theorem](../../strip.md) proves the square conjecture for $0<t\le1/4$ by a different integration rule. Nevertheless continuation with the effective bend also crosses those parameters, so we must exclude large-radius triples along this part of the path as well.

**Proposition.** The localization conclusion of this folder holds also for $0<t<1/4$.

**Proof.** Use the same formulas. The linear identities in [the projection argument](projection.md) hold for every $t>0$ by the Wronskian, and the scalar bound $\delta<5.6$ in [the leading-term estimates](heads.md) holds by monotonicity. Here $d\ge 3N^2/8$. Assume a triple with $R\ge2^{24}$.

First $Nv>1$. This is automatic in the second order. In the first suppose $Nv\le1$. Then $1-r=v^2/(1+r)\le0.501/N^2$. The Legendre derivative bound $|P_k'|\le k(k+1)/2$ for $0\le k\le N$ follows by expansion in Legendre polynomials of lower degree and their bound by one. Thus $P_k(r)\ge0.74$ throughout, so $D_n(r)>0$ as well. This gives

$$
g(r)/r\ge0.74 d\ge0.27N^2.
$$

But in this order $Nu=R$ and (1) of the projection argument gives

$$
|F|\le1.001\cdot1.4\sqrt N/u^{3/2}+21
\le 1.402\thinspace N^2/R^{3/2}+21
$$

where the final expression rounds up, using transfer (4). The scalar bounds on $X,M_f$ use only the definitions of the bend and $\delta<6$. This contradicts $F=g(r)/r$.

Now $L\ge dv/N>3/8$, so $r/L<4$ and $|\beta|\le1/L<8$. Also $L^2/r^2\ge t^2+(1-t)^2(Nv)^2/4$ as before. These replace the uses of $1/t\le4$ in the terminal norm bounds and in the [mixed sum estimates](mixed.md). All other transfer estimates are unchanged. For the first-order cancellation (5) one uses $tr\le L$ and $dv/N\le L$ just as before.

For $r>1/2$ use Section 4 of the leading-term estimates with $L>3/8$ in place of $L\ge1/8$ and $T\ge d>(2N-1)/4$. For $r\le1/2$, equation (1) of those estimates holds with $r/L<4$. The negative term has magnitude at most $1.000001\rho/v^{3/2}<0.001$ since $\rho d<5.600001$, $d\ge3N^2/8$ and $v\ge\sqrt3/2$. Neither the phase estimate nor a lower bound on $tr$ is needed. Thus $B_0>.90$ everywhere here, contradicting the mixed bound $.22$. $\square$
