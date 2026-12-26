"""Exact local check of the two estimates in Lemma 9. Python 3, standard library."""

from fractions import Fraction as F
from itertools import product
from statistics import mean


# A state gives membership in Q in estimates 1 and 2. Enumerating the
# equiprobable outcomes models the choices outside the balanced paths.
states = {
    "fixed": [(1, 1)],
    "ordinary": list(product((0, 1), repeat=2)),
    "forced": [(0, 1), (1, 1)],  # the member without isolated-edge contacts
    "star": [(0, 0)],           # one of the 3s small-star vertices
    "other": [(0, 0)],
}
allowance = {
    "fixed": 2,
    "ordinary": F(1, 2),
    "forced": F(5, 4),
    "star": 0,
    "other": 0,
}


def edge(x, y, i, left_star=False, right_star=False):
    """Pay charges from (4) for one edge with no endpoint in L_0."""
    return 2 * x * y + F(i, 2) * (x * right_star + y * left_star)


def direct(left, right, x, y):
    return sum(edge(x[i], y[i], i, left == "star", right == "star")
               for i in range(2))


def path(left, right, x, y):
    """Choose which end belongs to Q separately in each estimate.

    This assigns the whole alternating path. The internal conflicts have
    cost zero for either direction, regardless of path length.
    """
    return sum(
        min(edge(x[i], 1, i, left_star=left == "star"),
            edge(1, y[i], i, right_star=right == "star"))
        for i in range(2)
    )


def require(actual, bound, context):
    if actual > bound:
        raise ValueError((context, actual, bound))


def audit():
    # Check isolated-edge contact payments and the resulting allowances.
    for contacts in (0, 1):
        price = contacts * mean(2 * y for _, y in states["ordinary"])
        require(price + (4 - contacts) * allowance["ordinary"],
                F(5, 2), ("ordinary", contacts))
    require(2 * allowance["forced"], F(5, 2), "forced")
    require(2 + F(1, 2), F(5, 2), "balanced")

    independent = 0
    same = 0
    for left, right in product(states, repeat=2):
        outcomes = list(product(states[left], states[right]))
        budget = allowance[left] + allowance[right]
        for cost, reserve in ((direct, 0), (path, F(1, 2))):
            expected = mean(cost(left, right, x, y) for x, y in outcomes)
            require(expected, budget + reserve, (left, right, cost.__name__))
        independent += 1

    # A coincident endpoint has two incidences but one random state.
    # Triangle-freeness forces at least two balanced pairs in this case.
    for name, outcomes in states.items():
        expected = mean(path(name, name, x, x) for x in outcomes)
        require(expected, 2 * allowance[name] + 1, (name, "coincident"))
        same += 1

    # Distinct members of one ordinary pair have opposite states. The
    # member of a forced pair with two isolated-edge contacts cannot occur.
    for x in states["ordinary"]:
        y = tuple(1 - bit for bit in x)
        require(path("ordinary", "ordinary", x, y), 0, "opposite")

    print(f"PASS: {independent} ordered independent profiles for edges and paths, "
          f"{same} coincident profiles, {len(states['ordinary'])} opposite states")


if __name__ == "__main__":
    audit()
