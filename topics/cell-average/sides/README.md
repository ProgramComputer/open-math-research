# All four sides are excluded in the optimal cell-average problem

**Partial theorem.** Fix $k\ge4$ and $n=\lfloor k/2\rfloor$. Take the [specified polynomials](../lean/spatial.md) at any positive unequal weight $0<u<1$. Every common zero in the closed square lies in the open square. At odd $n$ we also have the uniform bounds $q(1,y)>1/16$ and $H(x,\pm1)>1/16$ on those sides.

**🟩 Full Lean verification of the boundary theorem.** See [vertical positivity](../lean/VerticalResult.lean), the [odd](../lean/OddSide.lean) and [even](../lean/EvenSide.lean) horizontal estimates, [their combination](../lean/Interior.lean), and the [verification record and instructions](../lean/verification.md). The [original conjecture](https://arxiv.org/pdf/2212.05045v1#page=20) has partial formal coverage. The [one remaining test](../lean/InteriorTest.lean) for these degrees asks whether the divided-difference residual is nonzero at each interior common zero. There is no formal proof of that test here.

## Reading order

1. [Find the rate and first polynomial](kernel.md) by representing corner evaluation under a product functional.
2. [Exclude vertical zeros](vertical.md) by controlling Legendre derivatives and bounding the weights of the nonconstant terms. The [odd scalar sum](wall_uniform.md) is also used on the horizontal sides.
3. [Exclude horizontal boundary intersections](horizontal.md) and combine the estimates with [continuation](../lean/continuation.md).

Independent agent-assisted reviews cover the [vertical and kernel argument](side-review.md) and [horizontal and interior argument](horizontal-review.md). We incorporated their suggestions on the polynomial identities, the weight sum in the odd estimate and the sign of the first side coefficient.

## Check the fixed polynomial identities

With Python 3 and SymPy installed, run these commands in this folder with assertions enabled.

~~~sh
python3 -B side_check.py
python3 -B wall_uniform.py
~~~

Expect seven coefficient counts ending with 83 and one count of 97, respectively. Lean checks the inequalities directly without importing the Python output.
