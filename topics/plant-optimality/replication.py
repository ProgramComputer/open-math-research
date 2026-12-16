"""Independent exact checks. Run with Python 3 and optionally a Lean export path."""
import hashlib
import json
import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def check(ok):
    if not ok:
        raise ArithmeticError("independent check failed")


def horizon(n):
    # A polynomial of total degree at most two is determined by
    # 0, e_i, 2e_i and e_i+e_j. Include the five controller parameters.
    for i, j in combinations_with_replacement(range(n + 6), 2):
        point = [Q(0)] * (n + 6)
        point[i] += 1
        point[j] += 1
        w, d, m, v, L, *u = point[1:]

        def objective(inputs):
            x, total = w, Q(0)
            for control in inputs:
                y = x + d + m * (control - v)
                total += (control - 1)**2 + y - control
                x = control
            return total + L * x

        # Backward stationarity from (6) with terminal multiplier L.
        lam, optimum = L, []
        for _ in range(n):
            optimum.append((3 - m - lam) / 2)
            lam = Q(1)
        optimum.reverse()
        gap = sum((x - y)**2 for x, y in zip(u, optimum))
        check(objective(u) - objective(optimum) == gap)
        center = 1 - m / 2
        exceptions = sum((x, y) != (center, center)
                         for x, y in zip([w] + optimum, optimum))
        check(exceptions <= 2)
        if n >= 4 and n % 2 == 0:
            check(optimum[0] == optimum[n // 2] == center)


def taylor(f, b):
    # Newton interpolation from 11 consecutive values at b,...,b+10.
    # Return just the coefficients through degree two around b.
    values = [f(b + i) for i in range(11)]
    terms, basis = [Q(0)] * 3, [Q(1), Q(0), Q(0)]
    for k in range(11):
        terms = [t + values[0]*c for t, c in zip(terms, basis)]
        values = [v - u for u, v in zip(values, values[1:])]
        basis = [(p - k*c)/(k+1) for p, c in zip([Q(0)] + basis, basis)]
    return terms


def plants(a):
    # Both identities are affine in a and have degree at most ten in x.
    for j in [1, 2]:
        def output(x):
            z = x*(x-1)
            if j == 1:
                return x + z**2*(a*(z-3) - Q(1, 6))
            return x + z**4*(a*(2*z-5) - Q(1, 48))

        def value(x):
            return (x-1)**2 + output(x) - x

        check(value(2) == (Q(1, 3) - 4*a if j == 1 else Q(2, 3) - 16*a))
        for x in range(-5, 6):
            z = x*(x-1)
            r = a*(z+1) if j == 1 else a*(2*z**3+3*z**2+4*z+4) - Q((z+2)**2, 48)
            check(value(x) - value(2) == Q((x-2)**2*(2-(x+1)**2), 6) + (z-2)**2*r)
        for b in (0, 1):
            check(taylor(output, b) == [b, 1, -3*a-Q(1, 6) if j == 1 else 0])
        check(taylor(value, 1) == [0, 0, Q(5, 6)-3*a if j == 1 else 1])


def exported_type(path):
    # Structural check on a trusted export, independent of the repository parser.
    names = {0: ""}
    constants, axioms = set(), []
    definition = theorem = False
    digest = hashlib.sha256()
    with open(path, "rb") as source:
        for line in source:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"const":', b'{"def":',
                                    b'{"thm":', b'{"axiom":')):
                continue
            e = json.loads(line)
            if "in" in e:
                n = e.get("str") or e["num"]
                prefix = names[n["pre"]]
                names[e["in"]] = (prefix + "." if prefix else "") + str(n.get("str", n.get("i")))
            if "axiom" in e:
                axioms.append(names[e["axiom"]["name"]])
            if "def" in e and names[e["def"]["name"]] == "Economic.Claim":
                definition = True
            if "const" in e and names[e["const"]["name"]] == "Economic.Claim":
                check(e["const"]["us"] == [])
                constants.add(e["ie"])
            if "thm" in e and names[e["thm"]["name"]] == "Economic.resolution":
                check(e["thm"]["type"] in constants and e["thm"]["levelParams"] == [])
                theorem = True
    check(definition and theorem)
    check(sorted(axioms) == ["Classical.choice", "Quot.sound", "propext"])
    print("PASS Economic.resolution : Economic.Claim", sorted(axioms), digest.hexdigest())


if __name__ == "__main__":
    for n in range(13):
        horizon(n)
    for parameter in (1, 2):
        plants(parameter)
    print("PASS exact objective identities for N = 0 through 12 and plant polynomial identities")
    if len(sys.argv) == 2:
        exported_type(sys.argv[1])
