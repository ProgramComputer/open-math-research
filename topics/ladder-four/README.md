# Proposed strict interlacing at cap four

**Research draft · ⬜ None.** Independent review and Lean or Rocq verification are pending. This is a finite-cap extension in [issue #450](https://github.com/ProgramComputer/open-math-research/issues/450) of [Alexandersson’s two-row ladder model](https://github.com/PerAlexandersson/RealRooted/issues/2646).

Let $F_n(x)$ count unordered vertex-disjoint packings of connected sets of one through four edges in the ordinary ladder of $n$ columns, with weight $-x$ per piece. Different edge sets count separately. The proposed theorem is that for every $n\ge1$ the polynomial has $n$ simple positive roots, one in each gap of the next row. This is strict negative interlacing in the original variable.

## Proposed proof

Sum over edge subsets by identifying their nontrivial connected components with the pieces. At a column boundary the two frontier vertices belong either to separate components with edge counts $a,b$ (zero for an unused site), or to one component with count $a$. Symmetry permits sorting separate counts. At each step choose either subset of the two new rails and choose whether to take the new rung. Merge incident components, discard any exceeding the cap and charge each disappearing component once. Start with the two choices for the first rung and finish by closing all active components.

The [integer certificate](verify.py) finds 19 states. Newton identities give the coefficients of the transfer determinant. The last four vanish, leaving 15 lags. Cayley–Hamilton applies from index 20 because the transfer starts at the first rung. The checker verifies indices 15 through 19 separately, so the recurrence starts at index 15.

Let $C$ advance the 15 consecutive values and put $D_n=F_n^2-F_{n-1}F_{n+1}$. Two consecutive companion vectors give these determinants up to sign among their minors. For stride $k$ equal to one or two define

$$
\det(I-z(\bigwedge^2 C)^k)=1-\sum_{j=1}^{105}a_j z^j.
$$

Traces for the Newton computation are $((\mathrm{tr}(C^{ki}))^2-\mathrm{tr}(C^{2ki}))/2$. Hence $D_n=\sum_{j=1}^{105}a_j D_{n-jk}$ for $n\ge1+105k$. The unit-stride strategy has a specific obstruction at $x=1$. There $a_1=14$ and $a_2=-51$, so $a_2-s+r(a_1-r)=-(r-7)^2-2-s<0$ whenever $s\ge0$.

For a fixed interval choose the stride and nonnegative weights $r,s$. Define $E_n=D_n-rD_{n-k}-sD_{n-2k}$, $b_{-1}=0$, $b_0=-1$ and $b_j=a_j+rb_{j-1}+sb_{j-2}$. Cancellation gives

$$
E_n=\sum_{j=1}^{103}b_jE_{n-jk}+b_{104}(D_{n-104k}-rD_{n-105k})+b_{105}D_{n-105k}.
$$

The first interval is $0<x\le1/128$ with $k=1,r=0,s=10x$. Each subsequent tuple $(a,b,k,u,v)$ in the checker uses $a\le4096x\le b$, $r=ux^k/16$ and $s=vx^{2k}/16$. These 32 intervals cover $0<x\le108$. The checker verifies positive $b_j$ for $1\le j\le105$, positive $D_n$ for $8\le n<8+2k$ and positive $E_n$ for $8+2k\le n<8+107k$. For $n\ge8+107k$ the parenthesis equals $E_{n-104k}+sD_{n-106k}$. The identity now propagates positivity of $E_n$ and then $D_n$. Each interval test maps the interval to $[0,1]$ and checks that the constant term exceeds the sum of absolute values of negative coefficients after removing powers of $x$ at zero.

Use successive bounds $2,7,14,20,27,33,38$ for lengths one through seven and 108 thereafter. The checker handles the first seven determinants up to their respective bounds and the signed endpoint values directly. At 108 let $U_n=(-1)^n F_n(108)$ and let $d_j$ be its recurrence lags at stride four. Put $q=367376368$, $V_n=U_n-qU_{n-4}$, $g_0=-1$ and $g_j=d_j+qg_{j-1}$. Then

$$
V_n=\sum_{j=1}^{14}g_j V_{n-4j}+g_{15}U_{n-60}.
$$

The certificate checks positivity of all 15 weights, $U_0$ through $U_{64}$ and $V_4$ through $V_{64}$. Induction gives all subsequent signs. Since $F_0=1$ and $F_1=1-x$, the positive determinants force alternating signs of each next polynomial at the current zeros. The constant one and the signed endpoint supply the exterior signs. This gives one root per gap including both ends. Degree, which equals the length by the all-rung packing, forces simplicity.

Run `uv run --with python-flint==0.9.0 python verify.py` from this directory with assertions enabled.
