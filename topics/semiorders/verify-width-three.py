"""Reproduce the exact algebra in width-three.md with SymPy."""
from itertools import combinations
import sympy as s

u, z, x = s.symbols("u z x")
transition = s.Matrix([
    [1, -u, u**2 - 2*u, u**2],
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
])
pairs = list(combinations(range(4), 2))
compound = s.Matrix([
    [transition.extract(rows, columns).det() for columns in pairs]
    for rows in pairs
])
characteristic = compound.charpoly(z).all_coeffs()
expected_characteristic = [
    1, -u, 2*u*(u-1), -u**2*(u**2-2*u+3),
    -2*u**3*(u-1), -u**5, -u**6,
]
assert all(s.expand(a-b) == 0 for a,b in zip(characteristic, expected_characteristic))
values = [s.Integer(1), s.Integer(1), 1-u, 1-4*u+u**2]
for n in range(4, 8):
    values.append(s.expand((transition * s.Matrix(values[-1:-5:-1]))[0]))
delta = [0, 0] + [s.expand(values[n-1]**2-values[n]*values[n-2]) for n in range(2,8)]
actual_numerator = [s.expand(sum(characteristic[j]*delta[n-j] for j in range(min(n,6)+1))) for n in range(8)]
expected_numerator = [
    0, 0, u, 2*u-u**2, u**2*(u**2-2*u+3), 2*u**3*(u-1), u**5, u**6,
]
assert all(s.expand(a-b) == 0 for a,b in zip(actual_numerator, expected_numerator))
c, A, q, k = s.symbols('c A q k')
Q = 1-z+c*z**2-A*z**3-c*z**4-z**5-z**6
cu, Au = 2-2/u, u-2+3/u
assert s.cancel(sum(characteristic[j]*(z/u)**j for j in range(7))-Q.subs({c:cu,A:Au})) == 0
assert s.cancel(sum(expected_numerator[j]*(z/u)**j for j in range(8))-(z/u)*(1+z*z-Q.subs({c:cu,A:Au}))) == 0

R = 1+z+(1-c)*z**2+q*z**3+k*z**4
M = A-2*c+1
expected_product = [
    1,0,0,q-M,k-q-A-c*c,A*(c-1)+c*q-c-k-1,
    -A*q+c*c+c*k-c-2,-A*k-c*q+c-2,-c*k+c-q-1,-k-q,-k,
]
actual_product = s.Poly(Q*R,z)
assert all(s.expand(actual_product.nth(i)-term) == 0 for i, term in enumerate(expected_product))
expressions = [
    A-c*c,
    M,
    A*M-(2*c*c-2*c-2),
    (A-c*c)*M-(A*c*(c-1)-2*c-2),
    2*A-(2*c*c-2*c-2),
    2*(A-c*c)-(A*c*(c-1)-2*c-2),
]
expected_numerators = [
    x**3-x+2,
    x*x-x+1,
    x**4+x**3+3*x+11,
    x**5-3*x**4+25*x*x+47*x+34,
    2*x**3+6*x*x+18*x+20,
    4*x**3+20*x*x+50*x+40,
]
for expression, expected in zip(expressions,expected_numerators):
    numerator, denominator = s.cancel(expression.subs({c:cu,A:Au})).as_numer_denom()
    assert s.expand(numerator.subs(u,x+2)-expected) == 0
    assert denominator in (u,u**2,u**3)
print('Verified characteristic polynomial, numerator, multiplier, and bound numerators.')
