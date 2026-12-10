"""Check the optimized integer identity tests with cached exact FLINT arithmetic."""

from flint import fmpz

from independent_check import ONE, Poly, SOURCE, exterior_table, matched_lists


def odd_base(width):
    return fmpz(2)**(width + 1) + 1_000_000_007


def mass(poly):
    return sum(abs(coefficient) for coefficient in poly)


def scalar_rows(initial, lags, last):
    rows = list(initial)
    for n in range(len(lags), last + 1):
        rows.append(sum(lag * rows[n-j] for j, lag in enumerate(lags, 1)))
    return rows


def coefficient_lags(stride):
    return [Poly(coeffs) for coeffs in exterior_table(SOURCE / "FiveLags.lean", stride)]


def verify_residuals(coefficients, width=2315):
    base = odd_base(width)
    initial = matched_lists("FiveData.lean", "def initial ")
    lags = matched_lists("FiveData.lean", "def lagCoeffs ")
    assert len(initial) == len(lags) == 21
    values = scalar_rows([row(base) for row in initial], [lag(base) for lag in lags], 421)
    masses = scalar_rows(list(map(mass, initial)), list(map(mass, lags)), 421)
    det = [center**2 - left*right
           for left, center, right in zip(values, values[1:], values[2:])]
    det_mass = [center**2 + left*right
                for left, center, right in zip(masses, masses[1:], masses[2:])]
    lag_values = [p(base) for p in coefficients]
    lag_masses = list(map(mass, coefficients))
    for n in range(210):
        rhs = sum(lag * det[n+209-i] for i, lag in enumerate(lag_values))
        size = det_mass[n+210] + sum(lag * det_mass[n+209-i] for i, lag in enumerate(lag_masses))
        assert rhs == det[n+210] and size < 2**width, n
    print("All 210 stride-one residual values and conservative mass tests passed.", flush=True)


def verify_product(once, twice, width=225):
    base = odd_base(width)
    p = [-coefficient for coefficient in reversed(once)] + [ONE]
    qistride = [-coefficient for coefficient in reversed(twice)] + [ONE]
    p_values = [coeff(base) for coeff in p]
    p_masses = list(map(mass, p))
    reflected = [(-1)**i * coeff for i, coeff in enumerate(p_values)]
    for n in range(421):
        lo = max(0, n-210)
        hi = min(210, n)
        q = qistride[n//2] if n % 2 == 0 else Poly()
        actual = sum(reflected[i] * p_values[n-i] for i in range(lo, hi+1))
        size = mass(q) + sum(p_masses[i] * p_masses[n-i] for i in range(lo, hi+1))
        assert actual == q(base) and size < 2**width, n
    print("All 421 reflected-product integer values and conservative mass tests passed.", flush=True)


def main():
    assert __debug__
    once = coefficient_lags(1)
    twice = coefficient_lags(2)
    verify_product(once, twice)
    verify_residuals(once)


if __name__ == "__main__":
    main()
