# Sharp coefficient of the two strengthened coloring inequalities

This is a numerical check for the proposed Tuza bound. It takes the selector savings as hypotheses. It does not construct a graph or verify a coloring rule.

Use the pinned [AaKanrui sources](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza/TuzaLean). Let $M,Q,C$ denote `matchingSlack`, `chargeSlack`, and `critical` in `Certificate.lean` lines 39–50. Write $T=m-p$, $J=j-D$, $z=y-\ell$, and $n$ for the number of charged sites. In `GroupedState.lean` lines 38–50 the local variables `j` and `z` stand for $J$ and $u-x$. The two original right sides minus left sides are $g$ and $Q-4(r-n)$. The proposed savings give $g\ge z$ and $Q\ge z+4(r-n)$. The first saving suffices.

The first displayed equation follows by eliminating $h$ from the equations `hr` and `hd`. The second follows by substituting the definitions in the pinned sources.

$$
z=r+d+2\tau+p-6(k-\eta)+b-J.
$$

$$
215k-81\tau =
65\eta+2(\alpha+\sigma-T)+17r+4d+v+(g-z)+3M
+4(D-D_0)+5w+2Q+(b-J)+(u-x)+2C.
$$

Every summand has nonnegative expectation. In fact `FaceState.lean` lines 177–187 and `FaceAverage.lean` lines 116–131 use a single score maximizer, so $C\ge0$ there. The expression is a dual certificate of the upper bound.

For the reverse direction, the following coordinates satisfy both strengthened inequalities with equality.

| Coordinates | Values |
|---|---|
| $k,\tau,a,m,p$ | $972,2580,243,729,672$ |
| $D_0,D,c_3$ | $46,46,46$ |
| $\alpha,\sigma,u,x$ | $0,57,93,93$ |
| $\eta,r,d,v,n$ | All zero |
| $y,\ell,h,b,J$ | $104,104,232,104,104$ |
| $T,j,c_p,c_u$ | $57,150,93,139$ |

All summands in the dual identity vanish. The auxiliary inequalities of `matchingSlack_nonnegative` also hold with $\rho=0$. Since $z=0$, even larger savings on nonsingletons alone cannot improve this coefficient.

If only groups of sizes at least three improve, use $k=235$, $\tau=624$, $a=54$, $p=m=181$, $u=x=27$, $D=D_0=c_3=6$, $b=J=\ell=21$, $h=60$, $y=40$. Take $\alpha=\sigma=r=d=v=n=0$. All 19 nonsingleton groups may be pairs in this relaxation. Thus the original coefficient survives that weaker change.

Run `python3 verify.py` with the standard library. It checks the linear identities on a basis, then checks the primal examples with exact arithmetic. No Lean or Rocq coverage is claimed for this check.

## Scope after the additional cover

This relaxation ends at Theorem 1 of the [manuscript](../paper.pdf). Section 6 adds a new inequality. The script now also checks the identity for Theorem 5 and confirms that the earlier equality family has $N\le-35$. The final coefficient is $913/344$. We do not claim it is optimal.
