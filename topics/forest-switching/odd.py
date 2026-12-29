"""Check the odd-length family using the original costs, before normalization.

Python 3.10 or later, standard library. No input is needed.
"""
from functools import cache

# The last service has weight 1. Each earlier service has twice the next weight.
@cache
def plan(a, c, b, last):
    weight = 3*a + 2*c + b
    if not weight:
        return 0, ""
    hold = a + 23*c + b
    first = []
    for letter, length, successor, fee in (
            ("A", a, (a-1, c+1, b), 1),
            ("C", c, (a, c-1, b+1), 1),
            ("B", b, (a, c, b-1), 13)):
        if length:
            suffix = plan(*successor, letter)[0]
            charge = hold + (0 if letter == last else fee)
            first.append((suffix + (charge << (weight-1)), letter))
    optimum = min(first)[0]
    return optimum, "".join(x for value, x in first if value == optimum)


def test(m):
    a, c, b, prev = m, 1, 1, ""
    target = "C" + "BBACAC"*((m-1)//2) + "ACBBB"
    value = plan(a, c, b, prev)[0]
    paid = 0
    for j in target:
        assert plan(a, c, b, prev)[1] == j
        charge = a+23*c+b+(0 if prev == j else 13 if j == "B" else 1)
        paid = 2*paid + charge
        a, c, b = a-(j=="A"), c+(j=="A")-(j=="C"), b+(j=="C")-(j=="B")
        prev = j
    assert a == c == b == 0 and paid == value
    if m == 3:
        assert value == 83605


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for count in range(1, 66, 2):
        test(count)
    print("Unique predicted order for all 33 odd lengths from 1 to 65.")
    print("Cached states", plan.cache_info().currsize)
