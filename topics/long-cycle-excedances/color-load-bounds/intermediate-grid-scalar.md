# Intermediate exterior grid budget

Let $\alpha=[t^q]E_{n,k}(t)/q^n$ for the original permutation enumerator. Suppose $1000\le n<10000$, $4k\le n\le20k$, $p,q\ge1$, $4p^2\le n$, and $q\le\lfloor7\sqrt n/20\rfloor+1$. The scalar bounds are

$$
\frac{p}{n+1}+\frac{47}{100\sqrt k}+10^{-6}<\frac{46}{100}\alpha,
\qquad
10^{-6}<\frac{1}{1000}\alpha.
$$

The Lean statement also gives $\alpha>0$, so the two inequalities are equivalent to the corresponding ratio bounds. [Lean declaration](IntermediateGridScalar.lean) · [Central coefficient lower bound](intermediate-lower.md) · [Exterior application](../bounded-aspect/exterior.md)

Write $v=\sqrt n$, $u=\sqrt k$, and $\varepsilon=10^{-6}$. The size and aspect bounds give $31\le v\le100$, $7\le u$, $2u\le v$, and $k/v\le25$. The floor bound gives $q\le(153/400)v$. For the denominator $D=1+(8/3)kq/n$ in the coefficient lower bound and the upper budget $U=1/(2v)+47/(100u)+\varepsilon$, put $R=1+(51/50)k/v$. Then $D\le R\le27$, and the mesh condition gives $p/(n+1)\le1/(2v)$.

Expanding the product gives

$$
UR=\frac{1}{2v}+\frac{47}{100u}+\varepsilon+
\frac{51}{100}\frac{k}{n}+\frac{2397}{5000}\frac{u}{v}+
\varepsilon\frac{51}{50}\frac{k}{v}.
$$

The bounds above give $UR\le 97758259/217000000< (46/100)(99/100)$ and $\varepsilon D\le27\varepsilon<(1/1000)(99/100)$. The coefficient lower bound is $\alpha D\ge99/100$. Positivity of $D$ allows it to be canceled on both inequalities.

The scalar calculation takes the binomial-grid and word-error margins as inputs for the exterior application. The pinned Lean build and replay are pending.
