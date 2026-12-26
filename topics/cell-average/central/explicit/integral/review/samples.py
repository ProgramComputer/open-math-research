"""Independent numerical spot check. Run from integral with Python -B.

Uses the system libm Bessel functions and composite Gauss-Legendre quadrature.
This is a regression test. It supplies no certified error bound.
"""
import ctypes
import ctypes.util
import math
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import panels
import plain

libm = ctypes.CDLL(ctypes.util.find_library("m"))
for name in ("j0", "j1", "y0", "y1"):
    func = getattr(libm, name)
    func.argtypes = [ctypes.c_double]
    func.restype = ctypes.c_double


def basis(c, s):
    # The two columns solve H'=c Q, Q'=Q/s-c H.
    def column(f):
        return s * np.fromiter(map(f, c*s), float, count=len(s))
    values = np.array([[column(libm.j1), column(libm.y1)],
                       [column(libm.j0), column(libm.y0)]])
    at_one = np.array([[libm.j1(c), libm.y1(c)],
                       [libm.j0(c), libm.y0(c)]])
    return np.einsum("ijk,jl->ilk", values, np.linalg.inv(at_one)), values[0, 0]/c


def quadrature():
    # Equal panels plus dyadic subdivisions towards both endpoints.
    near = 2.0**np.arange(-24, -6)
    ends = np.r_[0., near, np.arange(1, 64)/64., 1.-near[::-1], 1.]
    u, w = np.polynomial.legendre.leggauss(24)
    half = np.diff(ends)*0.5
    return (ends[:-1, None] + np.outer(half, 1+u)).ravel(), np.outer(half, w).ravel()


def reference(a, b, x, weights, weights_k):
    # Evaluate (1) of ../limitgap/README.md directly, including t outside I.
    y = 1-x
    row, D = basis(a, x)
    col, _ = basis(b, y)
    for second in (False, True):
        for k in weights_k:
            odds = math.exp(k/8)
            t = 1/(1+odds)
            rest = odds*t
            d = rest*(a if second else b)/2
            norm = t*t+d*d
            U = np.array([t, d])/norm
            fixed = np.array([1., 0.])
            if second:
                R, C = U, fixed
                E = np.array([0., libm.j0(b)])
                J = (rest + t*y*(1+x))/2
                K = x*(1+y)/2
                alpha = 1.
            else:
                R, C = fixed, U
                E = (t*libm.j0(b)-d*libm.j1(b))*np.array([-d, t])/norm
                J = y*(1+x)/2
                K = (rest + t*x*(1+y))/2
                alpha = t

            def Z(vector):
                h, q = np.einsum("ijk,j->ik", col, vector)
                return b*q/y + alpha*h/K

            f = (R@row[0])*Z(E)/b + D*Z(C)
            yield second, k, t*math.fsum(weights*y*f/(2*J*K))


def check_blocks():
    # Exact products through both padded dimensions, with variable worker counts.
    fn = plain.library()
    rng = np.random.default_rng(211)
    for a, b, n, workers in [(1, 1, 3, 3), (8, 16, 5, 1), (33, 31, 4101, 3),
                              (41, 33, 4101, 4), (137, 65, 41, 16)]:
        arrays = [rng.integers(-8, 9, size=(i, n)) for i in (a, a, b, b)]
        H, D, T, V = arrays
        result = plain.explicit(fn, workers)([x.astype(float) for x in arrays])
        assert np.array_equal(result, H@T.T + D@V.T)
    print("Five exact matrix products passed")


def check():
    cases = [(49/64, 49/64), (1., 1.), (3.90625, 4.), (4., 4.),
             (13.5, 13.5), (28., 23.5), (57.5, 57.5), (513., 1.),
             (513., 513.), (520.5, 516.75)]
    indices = [-447, -232, -55, -32, -24, -12, -2, 0, 8, 24, 231]
    x, w = quadrature()
    grid, h, l = panels.nodes()
    rows = panels.profiles(np.array([a for a, _ in cases]), grid)
    cols = panels.profiles(np.array([b for _, b in cases]), grid, True)
    observed = {(mode, k): panels.prod(panels.factors(k, mode, rows, cols, h, l))
                for mode in (False, True) for k in indices}
    errors = []
    for i, (a, b) in enumerate(cases):
        for mode, k, value in reference(a, b, x, w, indices):
            got = observed[mode, k][i, i]
            errors.append(abs(got-value))
            if (a, b, mode, k) == (3.90625, 4., False, -2):
                print("First-order corner at k=-2, sample and reference", got, value)
    assert all(error < 0.004 for error in errors)
    print("Comparisons", len(errors), "maximum absolute discrepancy", max(errors))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_blocks()
    check()
