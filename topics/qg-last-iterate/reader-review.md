# Independent review of the decreasing subgradient schedule

24 December 2026 · Agent-assisted mathematical and exposition review

**Verdict.** The manuscript proves the exact upper bound in Conjecture A.3 for every admissible choice of subgradients. The one-dimensional example attains the constant at each fixed horizon. I found no mathematical gap. I recommend a short explanation of how the endpoint determines the weights and more precise references.

I reviewed an anonymized copy of *A sharp last-iterate bound for decreasing subgradient steps under quadratic upper growth* without consulting formal proofs or earlier reports. This review covers the written argument only.

## Comparison with the sources

I checked [Goujaud, Taylor and Dieuleveut, arXiv:2205.15033v1](https://arxiv.org/abs/2205.15033v1), dated 30 May 2022, including [Definition 1.1, p. 2](https://arxiv.org/pdf/2205.15033v1#page=2) and [Algorithm 6 and Conjecture A.3, Appendix A.3, p. 18](https://arxiv.org/pdf/2205.15033v1#page=18). The draft starts with $u_0=1$ and uses the new $u_{i+1}$ for the step from $x_i$. This is the indexing of (27)–(28). Equation (26) is an upper bound despite the introductory wording. Table 1 on p. 3 also puts the conjecture in the upper-bound column.

I checked [Baptiste Goujaud’s thesis, HAL tel-04746799v1](https://theses.hal.science/tel-04746799v1/document#page=155), §6.A.3, printed p. 146, PDF p. 155. Algorithm 14 and Conjecture 6.A.3, (6.26)–(6.28), give the same update and inequality. The cover identifies the thesis as *Constructive approaches to worst-case complexity analyses of gradient methods for convex optimization: contributions, new insights, and novel results*, Institut Polytechnique de Paris, 2024, NNT 2024IPPAX039. HAL records the submission on 21 October 2024.

The original distance hypothesis implies the growth inequality about each fixed minimizer. The trajectory is independent of that choice. Taking the infimum over minimizers in the resulting conclusion gives (26) with its stated distance and constant. The proof for one fixed comparator works in a real inner product space whenever the given trajectory exists. It requires no projection or completeness assumption.

## Reconstruction and edge cases

1. The recurrence gives $u_{i+1}-u_i=2/u_{i+1}$. On the branch $B_i\ge1$, subtraction of the two defining quadratics gives $q_{i+1}(B_i+B_{i+1}-1)=2U$. The denominator in the resulting expression for $q_{i+1}$ is positive and decreases from a value less than $2U$. Thus the convex weights are admissible, including the first step. Substituting $B_i=B_{i+1}+a_i$ gives $2c_{i+1}=q_{i+1}(1-a_i)$.
2. For $b=B_{i+1}$ and $s=u_{i+1}$, monotonicity of $t(t-1)$ on $[1,\infty)$ gives $b\ge 1+U-s$. Since $(b-1)(s-1)\ge0$, we have $bs\ge U$. This proves $a_i(2b+a_i-1)\le2b$, hence $0<a_i\le1$. The sign of the correction is therefore justified.
3. The argument of the next comparison reduces to $x_i+(y-z_i)/q_{i+1}$. Convexity with weight $q_i/q_{i+1}$ produces exactly the increment in $H_i$. The inequality holds for every $y$ at each stage, so choosing $p+v_i$ after applying the supporting inequality is legitimate. The normalized coefficient of $\lVert v_i\rVert^2$ left on the support side is $1/2$.
4. In the squared-distance difference the residual is $a_i(1-a_i)\lVert v_i\rVert^2$. It dominates $2c_{i+1}(F_i-F_{i+1})$ by the supporting inequality at $x_i$, even when $F_{i+1}>F_i$. In the potential difference the $H_i$ coefficient vanishes because $B_i-B_{i+1}=a_i$. The remaining $F_i$ coefficient vanishes because $c_{i+1}-c_i=B_{i+1}(q_{i+1}-q_i)-a_iq_i$.
5. At $n=0$ the claim is the assumed bound. At $n=1$ the weights are $B_0=2$, $B_1=1$, $a_0=1$, $q_1=2$ and both corrections vanish. Generally the last step has $a_{n-1}=1$ for $n>0$. Taking $y=z_n$ yields $2UF_n\le P_n\le P_0$ without a subgradient at $x_n$. If the initial distance is zero, the bound forces a zero gap.
6. For the symmetric Huber function, $x_n=(U+1)/2\ge1$. The positive branch has derivative $L$ throughout the trajectory, including at the join. The gap is $LU/2$, equal to the right side since $x_0=U$ and the unique minimizer is zero. The starting point may depend on the horizon.

## Readability and recommended edits

The introduction explains why an average is insufficient. The numbered lemmas separate the scalar inequalities, convexity argument and potential. The sharpness calculation is short enough to check directly. The formal discussion is separate. I could follow the proof without outside machinery or a notation table.

- The least motivated step is the introduction of $B_i$ and $c_i$ before the reader knows what they multiply. Preview the endpoint $2UF_n\le\lVert z_n-p\rVert^2+2H_n$. Explain that $B_n=1$ keeps this accumulated term and $c_0=c_n=0$ removes both endpoint corrections. The quadratic for $B_i$ then has a purpose before its algebra is checked.
- A concrete test of the sign issue is $L=1$ and $f(y)=\max\lbrace \lVert y\rVert^2/32,y_1+2|y_2|-5/2\rbrace$. The affine pieces are tangent to $\lVert y\rVert^2/2$ at $(1,\pm2)$, and zero is the unique minimizer. From $(3,0)$ the subgradient $(1,2)$ gives $(5/2,-1)$. The value rises from $1/2$ to $2$. This illustrates why the potential must allow a negative function difference.
- For the rate in (29), $u_{i+1}^2-u_i^2=4-4/u_{i+1}^2\ge3$. Thus the increments of the squares tend to four. Taking their averages gives $u_n\sim2\sqrt n$. This explains the rate comparison with [Table 1](https://arxiv.org/pdf/2205.15033v1#page=3).
- Give the full thesis title and identify the symmetric Huber formula by [Remark A.2, (11), p. 15](https://arxiv.org/pdf/2205.15033v1#page=15). [Appendix A.3, p. 17](https://arxiv.org/pdf/2205.15033v1#page=17) supplies the variable-step starting point and refers to the one-sided formula (12). The initial fixed-point support estimate also appears in [Theorem 2.6, (9), p. 6](https://arxiv.org/pdf/2205.15033v1#page=6). The paper derives the moving version independently.
