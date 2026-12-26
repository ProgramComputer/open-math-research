"""Alternate checks for the Bessel exclusion.

The cardinal estimates are exact. The independent Bessel and quadrature
calculation is a diagnostic. It does not bound the error of libm.
"""
from ctypes import CDLL, c_double
from fractions import Fraction
from math import comb, pi
import platform

import numpy as np


def interpolation():
    # On the integer nodes -15,...,16 use Newton forward interpolation.
    # Column r consists of coefficients of binom(x+15,r) in power basis.
    n = 31
    columns = [[Fraction(1)]]
    for r in range(n):
        prev = columns[-1]
        columns.append([((15 - r) * a + b) / (r + 1)
                        for a, b in zip(prev + [0], [0] + prev)])
    pnorm = p2norm = 0
    for k in range(n + 1):
        coeff = [Fraction(0)] * (n + 1)
        for r, col in enumerate(columns):
            # Convert powers to Bernstein coefficients of degree n.
            ck = sum(c * comb(k, j) / comb(n, j) for j, c in enumerate(col))
            for i in range(r + 1):
                coeff[i] += (-1) ** (r - i) * comb(r, i) * ck
        pnorm = max(pnorm, sum(map(abs, coeff)))
        coeff[15] -= Fraction(n - k, n)
        coeff[16] -= Fraction(k, n)
        # Invert the transposed centered second-difference map for P-B.
        weights = [0, 0]
        for c in coeff:
            weights.append(c + 2 * weights[-1] - weights[-2])
        assert weights[-2:] == [0, 0]
        p2norm = max(p2norm, sum(map(abs, weights)))
    assert pnorm < 2 and 100 * p2norm < 35
    print("Cardinal norms", float(pnorm), float(p2norm))


def bessel(name):
    fn = getattr(CDLL(None), name)
    fn.argtypes, fn.restype = [c_double], c_double
    return np.vectorize(fn, otypes=[float])


j0, j1, y0, y1 = map(bessel, ("j0", "j1", "y0", "y1"))


def wave(x):
    return pi * x * (y1(2 * x) + 1j * j1(2 * x))


def profiles(grid, panels, order):
    # Integrate directly in h. Bisect more often at t=0 to resolve a logarithmic term.
    g, w = np.polynomial.legendre.leggauss(order)
    end = 2.0 ** (-np.arange(1, 25, dtype=float)) / panels
    cuts = np.sort(np.r_[np.linspace(0, 1, panels + 1), end[:10], 1 - end])
    width = np.diff(cuts)[:, None] / 2
    h = (cuts[:-1, None] + width * (1 + g)).reshape(-1)
    t = 1 - h
    weight = (width * w).reshape(-1)
    x = grid[:, None]
    a = wave(x)
    A = wave(x * h)
    B = wave(x * t)
    dB = 2 * pi * t * x**2 * (y0(2 * x * t) + 1j * j0(2 * x * t))
    # Derivative of D(xt)/(1-t^2).
    db = (dB + B * (2*t / (1 - t*t))) / (1 - t*t)
    dp = (db * a.conj()).imag / (pi * x*x)
    A *= weight / (1 - h*h)
    return a * a.T, A @ dp.T + (a / (pi * x*x)) * (A.imag @ db.T)


def checks(F, S, xs, ys):
    a, b = xs[:, None], ys[None, :]
    root = np.sqrt(a * b)
    step_a, step_b = xs[1] - xs[0], ys[1] - ys[0]
    # Use direct cell-center phases from libm.
    ca, cb = a[15:-16] + step_a / 2, b[:, 15:-16] + step_b / 2
    direction = wave(ca) * wave(cb)
    direction /= np.abs(direction)
    # Include diagonal cells and all other cells meeting b <= a.
    cells = cb - step_b / 2 <= ca + step_a / 2
    # A cell with b0<=a0+step_a needs at most 16 additional steps in
    # either direction. Use an extra step on both sides.
    stencils = b <= a + 17 * (step_a + step_b)
    out = []
    for d in (0.0, 2.8):
        Z = F + d * S
        proj = np.inf
        for i in (0, 1):
            for j in (0, 1):
                IJ = np.s_[15+i:-16+i, 15+j:-16+j]
                q = (Z[IJ] * direction.conj()).real / root[IJ]
                proj = min(proj, q[cells].min())
        dxx = Z[2:] - 2*Z[1:-1] + Z[:-2]
        dyy = Z[:, 2:] - 2*Z[:, 1:-1] + Z[:, :-2]
        m = (np.abs(dxx) / root[1:-1])[stencils[1:-1]].max()
        n = (np.abs(dyy) / root[:, 1:-1])[stencils[:, 1:-1]].max()
        # Tensor interpolation minus bilinear interpolation by a
        # telescoping expansion. No fourth differences are needed.
        out.append(float(proj - 1.25 * .35 * (m + n + min(m, n))))
    return out


def replay():
    grids = [(np.arange(-15, end + 16) + 64) / (64 >> i)
             for i, end in enumerate((64, 64, 64, 1984))]
    union = np.unique(np.concatenate(grids))
    F, S = profiles(union, 64, 16)
    print("Gauss-Legendre samples", len(union), "parameters", 98 * 16, "nodes")
    # Cross-check order/resolution on disparate radii.
    ix = np.searchsorted(union, [.765625, 1., 1.5, 2., 4., 6.125, 8., 16.,
                                 64., 160., 251., 256., 257.875])
    sample = union[ix]
    _, S2 = profiles(sample, 96, 20)
    err = abs(S2 - S[np.ix_(ix, ix)]) / np.sqrt(np.outer(sample, sample))
    print("Maximum change on refinement", err.max())
    assert err.max() < 1e-6
    margins = []
    for i, xs in enumerate(grids):
        for j, ys in enumerate(grids[:i+1]):
            ij = np.ix_(np.searchsorted(union, xs), np.searchsorted(union, ys))
            margin = checks(F[ij], S[ij], xs, ys)
            print(i, j, "%.7f %.7f" % tuple(margin))
            margins.extend(margin)
    assert min(margins) > 1.5
    print("Diagnostic minimum", min(margins))


if __name__ == "__main__":
    assert __debug__
    print("Python", platform.python_version(), "NumPy", np.__version__)
    interpolation()
    replay()
