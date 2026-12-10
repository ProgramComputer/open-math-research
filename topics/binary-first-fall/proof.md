# Sharpness by separating cyclic Frobenius windows

Let $K=\mathbb F_{2^n}$, $3\le m\le k\le n$, $r=m-1$, $d=mr$. Assume

$$
n-1\le m(k-r)r.
$$

Choose $z\in K$ of degree $n$ and let $W$ have basis $1,z,\ldots,z^{k-1}$. Consider the ordinary curve $y^2+xy=x^3+a_2 x^2+a$ with $a\ne0$. For every $c\ne0$, the binary coordinate system of $S_{m+1}(x_1,\ldots,x_m,c)$ on $W^m$ has first fall degree **exactly** $d+1$. This holds in any output basis. In particular $k=\lceil n/m\rceil$ works for $n\ge2m^2$, since $k\ge2m$ gives $r(k-r)\ge2(k-r)\ge k$.

This establishes attainment of the bound for every $m\ge3$. The first fall degree concerns the first nontrivial homogeneous relation. It does not determine the degree of regularity in equation (4.1) of [Kousidis and Wiemers](https://doi.org/10.1515/jmc-2017-0022).

## From the summation polynomial to the leading form

Write $x_b=\sum_{l=0}^{k-1}z^l y_{bl}$ for Boolean inputs. Work with polynomial functions, where $y^2=y$. The filtration by degree has associated graded ring with $y^2=0$. Indeed, squarefree monomials span by reduction and are independent by evaluation on indicator vectors in increasing order of support size.

Here is the corner computation behind the leading form in Lemma 3.1 of the source. Start with $S_2(X,T)=X+T$. The recursion adjoins a new variable $X$ by eliminating $Y$ against

$$
A Y^2+B Y+C,\qquad A=X^2+T^2,\quad B=XT,\quad C=X^2T^2+a.
$$

If the preceding polynomial is $P(Y)=\sum_{i=0}^D p_iY^i$, the quadratic resultant in characteristic two is

$$
\sum_i p_i^2 A^{D-i}C^i+
\sum_{i<j} p_i p_j A^{D-j}C^i L_{j-i},
\qquad L_0=0,\quad L_1=B,\quad L_{h+2}=B L_{h+1}+AC L_h.
$$

To see this, over the splitting field of the rational function field take roots $u,v$. Expand $A^D P(u)P(v)$ and pair the cross terms, using $L_h=(Au)^h+(Av)^h$. This polynomial identity holds before any specialization, even when the specialized $A$ vanishes. The old free variables have degree at most $2D$ after pairing. Each of $X,T$ also has degree at most $2D$, by the displayed recurrence. In degree $2D$ in $T$ the diagonal terms give $P(X)^2\ne0$. Every cross term has smaller degree since $\deg_T L_h<2h$ for $h>0$. This proves the exact degree needed at the next step. The formal expansion numbers free blocks by prepending the new block. This merely renames the Boolean variables.

Keep terms where every free exponent is at least its individual bound minus one. At the preceding stage these terms are exactly $(\prod_b x_b)^D+Y(\prod_b x_b)^{D-1}$, starting at $D=1$. Every other term has a deficit of at least two in some old variable, which pairing cannot repair. Squaring the second retained term also loses two. The square of the first uses $A^D$, where only $X^{2D}$ survives. The cross term uses $A^{D-1}B$, where only $X^{2D-1}T$ survives. This proves the assertion at $2D$.

At the final stage the bound is $2^r$. A power $x_b^e$ has Boolean degree at most the binary weight of $e$, since each Frobenius power is linear. For $0\le e\le 2^r$ only $e=2^r-1$ has weight $r$ when $r\ge2$. Thus the descended field-valued function $f$ satisfies

$$
f\equiv c\prod_{b=1}^m\prod_{a=0}^{r-1} x_b^{2^a}\pmod{\text{degree at most }d-1}.
$$

## Separating the conjugates

Put $\alpha_i=z^{2^i}$, with indices modulo $n$. These $n$ elements are distinct. The leading product of $f^{2^i}$ has, in each block, the $r$ coefficient vectors

$$
(1,\alpha_j,\ldots,\alpha_j^{k-1}),\qquad j=i,\ldots,i+r-1.
$$

Frobenius acts on coefficients without increasing Boolean degree. Fix the target window starting at $i$. We construct $r$ directions in each block, identified with coefficient lists of polynomials of degree below $k$. Pairing with a vector above evaluates the polynomial at $\alpha_j$.

Mark offsets $r,2r,3r,\ldots$ up to $n-1$, including $n-1$ as a final mark if necessary. The marks lie outside the target window. Every other window meets a mark. Indeed, starting at relative position $s\in[1,n-1]$, the next mark is at most $r-1$ steps away. There are $\lceil(n-1)/r\rceil\le m(k-r)$ marks. Distribute them among $m$ blocks, at most $k-r$ per block.

For direction $a$ in a block multiply the linear factors vanishing at the other $r-1$ target nodes and at the assigned marked nodes. Normalize its value at $\alpha_{i+a}$ to one. The degree is at most $k-1$. Extend each direction by zero outside its block. The pairing matrix for the target product is the identity. Every other product has a column of zeros, from a marked node in its assigned block.

For clarity, the directions act on Boolean functions through $\sum_j v_j\Delta_j$, where $\Delta_j$ flips bit $j$ and subtracts the original value. Each difference lowers degree by one. On a product of linear forms the terms of highest remaining degree come from differencing exactly one factor. Iterating $d$ times therefore kills lower degrees and gives the permanent of the pairing matrix on a product of $d$ forms. This remains valid over $K$ since the weights multiply differences, without evaluating a Boolean function at nonbinary arguments. The result is $c^{2^i}\ne0$ for the target conjugate and zero for all others.

## Returning to the binary equations

Consequently the conjugates are independent modulo degree $d-1$. In any binary basis $(e_j)$ write $f=\sum_j e_j s_j$. The change from $s_j$ to the conjugates has entries $e_j^{2^i}$ and is invertible by independence of the distinct Frobenius embeddings. Thus the binary equations have independent leading parts, even over $K$. In Definitions 2.1 and 2.2 projection loses no dimension, and no relation with constant multipliers exists.

Finally $x_1 f$ has degree at most $d$. Multiplying the displayed leading product replaces the first block power $2^r-1$ by $2^r$, of Boolean degree one. Projecting $x_1 f$ onto output coordinate $j$ gives a binary relation with linear multipliers on the $s_t$. The coefficient of $y_{10}$ in the multiplier of $s_j$ is one because the first input basis element is one. This is a nonzero relation in degree $d+1$. The trivial syzygies have multiplier degree at least $d>1$, so none can account for it. This proves the exact first fall degree.
