# Independent manuscript review of the five-thirds row bound

22 December 2026. Agent-assisted reading of the README, manuscript and all seven inputs at `2148c7e6` without using earlier reviews or any formal proof.

## Finding

The written argument supports the bound $n\ge Cd^{5/3}$ and its corollary for $\min(r,d-r)\le c n^{1/5}$ at sufficiently large $n$. Both concern the labeled binary arrays of [Per Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays), with simplicity asserted for $d\ge2$. The absolute constants are existential.

## Mathematical checks

- After applying the fixed positive aspect theorem, a failure sequence would have $b=d^2/n\to\infty$ and $b=o(d^{1/3})$. Splitting by $r/b$ and then by $(d-r)/b$ covers every subsequential regime. When $r=O(b)$ the normalized variance either gives an alternating Gaussian sum or tends to zero. In the latter case the scalar curvature diverges, with the deficit argument covering an exactly saturated neighbor.
- In the lower and complementary upper windows I checked the separate switching estimates for actual arrays and the conditional profile weights. With typical row cutoff $L=O(b+\log n)$, the maximum margin product is $O(dL)=o((d^2)^{2/3})$. Constant columns and the bound $O(L)$ on normalized row variance meet [Greenhill, McKay and Wang, Corollary 5.2](https://web.maths.unsw.edu.au/~csg/papers/irregular-final.pdf#page=33). The concentration exponents dominate both the conditioning cost and the factor $\exp(O(L))$.
- The convex comparison for $|x|^5$ and the independent-row concentration bounds agree with [Hoeffding, Theorems 4 and 2, pp. 28 and 16](https://doi.org/10.1080/01621459.1963.10500830). After cancellation in the fourth cumulant, the radial error is $O(d^{5/2}/n^{3/2})=o(1)$. The estimates for individual phase contributions do not require $nV/d^2\to\infty$. This permits the sum over reinforcing odd phases when that ratio is bounded. The limiting log gaps at the two joins are $1$ and $1/(\gamma+1)$.
- Outside the height range $b>C^{-6/5}n^{1/5}$. The orientation inequality handles small caps. At small positive corank, reflection preserves the unrestricted variance bound. With $j_0=\lfloor d/10\rfloor$ and $i_0=n-j_0$, the first $i_0$ root disks lie below the first capped upper test radius. The remaining $D-i_0$ roots come from disjoint sign intervals. Full rank and $d>n$ have separate coverage.

## Exposition and limits

Define $D=\lfloor nr/d\rfloor$ before the height reduction. Remove both private-note lines and correct the reference to (U6). The [cited scalar inequality](../very-tall/very-tall-upper-quota.md) gives the sufficient bound $d^2(n-1)/((e+d)(n+e+d))$ in both applications with $h\to0$. If keeping the logarithmic refinement, integrate the forward log increment derivative over each interval of length $d$ ending at most at $e+d$.

Refer to the height theorem directly in the corank appendix. Limit its discussion of larger corank to what that transfer proves. The [later uniform theorem](../eventual-all/README.md) covers every cap at sufficiently large $n$. Add a date, AI disclosure and bibliography alongside the ProgramComputer byline.

I checked the applications of the cited lattice and root-circle estimates, taking those results and the earlier orientation, unrestricted and fixed-aspect theorems as inputs. This review concerns the manuscript alone.

## Editorial follow-up, 22 December 2026

The introduction defines the degree before the height reduction. Both small-deficit comparisons now use the displayed scalar estimate, including exact saturation. The proof links (U6) to its label. The corank appendix cites Theorem 1 directly and distinguishes the range of the transfer from the later uniform result. Both private headings are removed.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
