# Plain-box coverage on elliptic curves

[Distinct two-point chord sums with one coefficient fixed](vertical-coverage/README.md) bounds the exceptional constant coefficients for any prescribed set of abscissas. Lean 4.37.0 checks the entire integer inequality. Uniform coverage for each individual model remains open.

[Issue #467, scope and literature](https://github.com/ProgramComputer/open-math-research/issues/467) · [Kaarelson v2, §11, problem 1, p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56)

**Experiment · ⬜ None.** For fixed $m\ge2$, is a positive fraction of targets always representable by generic sums of $m$ points on the prescribed model for all sufficiently large primes? We tested $m=2$. The general question remains open here.

[Exact second moments in the cubic family](cubic-moments/README.md) evaluate the small-coordinate point counts over all nonzero constant coefficients and bound the lower tail in each sixth-power parameter orbit.

[A necessary short-interval condition](nonresidues/README.md) gives an explicit nonsingular model whose number of admissible abscissas is bounded by three times the count of small quadratic nonresidues.

## Two counts

Let $E:y^2=f(x)=x^3+Ax+B$ be nonsingular over $\mathbb F_p$, $p>3$. Take affine points with $1\le x\le\lfloor\sqrt p\rfloor$. The [first count](check.py) enumerates pairs with distinct abscissas and adds by the group law.

The [second count](independent.py) tests abscissas directly. For distinct allowed abscissas $u,v$ with points above them, form

$$
h=u+v+z,\qquad k=B+uvz,\qquad d=A-uv-z(u+v).
$$

An abscissa $z$ is covered by this pair exactly when $h,k$ are squares (zero allowed) and $d^2=4hk$. Indeed a chord $y=ax+b$ yields

$$
f(x)-(ax+b)^2=(x-u)(x-v)(x-z).
$$

Comparing coefficients gives $a^2=h$, $b^2=k$, $2ab=d$. Conversely the tests let us choose the two square roots with that product, including when either is zero. The resulting chord gives the required sum after reflection. This includes tangencies at an input. Negating both inputs covers both signs, so each distinct successful $z$ contributes two targets unless $f(z)=0$, when it contributes one.

## Exact checks

Every nonsingular coefficient pair was tested, counting isomorphic models separately. The two implementations agreed on the number of covered targets for all 32,330 models. Empty coverage is equivalent here to fewer than two distinct allowed abscissas carrying points. The last column restricts to models with at least $\lfloor\sqrt p\rfloor$ allowed affine points, counting both signs.

| Prime | Models | Empty coverage | Minimum covered targets under size condition |
|---:|---:|---:|---:|
| 43 | 1,806 | 173 | 6 |
| 67 | 4,422 | 124 | 11 |
| 101 | 10,100 | 86 | 18 |
| 127 | 16,002 | 73 | 26 |

These finite exceptions cannot refute the asymptotic assertion. The next obstacle is a uniform lower bound on the number of distinct successful $z$ across all pairs, including control of the number of admissible inputs. No ECDLP running-time improvement follows.

Run from this folder with Python 3.10 or newer and assertions enabled. Use a fresh output directory.

```sh
src="$PWD"
out=$(mktemp -d)
(cd "$out" && python3 "$src/check.py" && python3 "$src/independent.py")
```

Each generated JSON row contains $A,B$, the number of allowed points, the number of unordered admissible pairs, the number of distinct target points and the sum of squared unordered representation counts.
