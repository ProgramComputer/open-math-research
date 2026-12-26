# Limits of extending the finite polynomial test to every order

Exact obstruction to one sufficient inequality in [the odd exchange proof](../exchange.md). [Independent review](review/README.md) passed. No Lean or Rocq verification.

**Proposition 1.** Use the original order and notation of (10) of that proof. For the specific parameters

$$
m=4096,\qquad t=3/4,\qquad x^2=y^2=8187/8192
$$

the spectral root gives

$$
-0.087<F<-0.086,\qquad -393318<P-G<-393317.
$$

Hence (10) cannot remain positive on the whole triangle at every order. The two rows differ, so this example does not exhibit a triple. The conjecture remains open. The finite theorem concerns $9\le m\le16$, so the obstruction leaves those cases unchanged.

A simpler alternative uses

$$
F_\ast= \mathcal A\mathcal B + \mathcal E + d\mathcal J+\mathcal K-T\mathcal Q.
$$

This deletes the first correction in (10) and uses coefficient one for the second. At a common zero, $T=0$ gives $F_\ast=F$. At the point above $F_\ast>1$. Uniform positivity of $F_\ast$ in the original order on the upper triangle is unresolved.

## Exact certificate

Run `python3 -B obstruction.py` in this directory with Python 3.10 or newer, standard library only. The [checker](obstruction.py) reports intervals for $F$, $P-G$ and $F_\ast$ and checks all three strict comparisons. Each printed numerator is in units of $1/L$ where $L=2^{128}$. All arithmetic uses unbounded integers. Addition and subtraction are exact. Products use all four endpoint products. For division the denominator is checked positive and each quotient endpoint uses the extremizing denominator. Products and quotients round outwards by integer floor and ceiling.

The left side of (12) is strictly decreasing in $h$. The checker verifies that it exceeds one at $1600767489421228/10^{15}$ and is below one at $1600767489421230/10^{15}$. Subsequent operations use their enclosing interval. Only the Legendre and projection recurrences center intermediate values. They use the following independent error bounds.

Put $s=x^2$ and $u=\sqrt{1-s}$. Then $x>1/2$ and $1/u<41$. Compute $p_k=P_k(x)$ for even $k$ and $p_k=P_k(x)/x$ for odd $k$. Start with $p_0=p_1=1$. The Legendre recurrence becomes

$$
p_{k+1}=\frac{(2k+1)e_k p_k-k p_{k-1}}{k+1},\qquad
e_k=\begin{cases}1&k\text{ even},\\
s&k\text{ odd}.\end{cases}
$$

Floor the right side at scale $L$ once per step. In ordinary Legendre values this adds an error of modulus below $1/L$. The unrounded transition on $(u P_k,P_{k-1}-xP_k)$ scales the second entry by $k/(k+1)$ and applies the orthogonal matrix with rows $(x,-u),(u,x)$. Each local error adds a vector of norm below $1/L$. Thus the value error through degree $2m$ is at most $82m/L$. Double that bound on the stored odd entries to allow division by $x$. Recover $S_i$ by $2is(p_{2i-1}-p_{2i})/(1-s)$.

For (4), the row vector $(\Theta_i,xJ_i/u)$ multiplies the product of two contractions, as in the proof of exchange Lemma 3. The initial pair $(1,-2m\tau)$ is exact at this scale. Each backward step floors the two right sides in (4) separately and adds a vector of norm at most $42/L$ since $x/u<41$. Each stored component therefore has error at most $42(m-i)/L$, using $u/x<1$ for the second one.

The remaining operations are interval substitutions in (1), (2), (4) and (10). Four prefix sums evaluate $\mathcal K$ in the order of the exchange certificate. This proves the comparisons.
