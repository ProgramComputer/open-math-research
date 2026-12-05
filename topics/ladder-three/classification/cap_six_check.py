from json import dumps
from pathlib import Path
from components import homogenized, laguerre_numerator, rows


def wronskian_numerator(p, q, a, b):
    dp = [k * c for k, c in enumerate(p) if k]
    dq = [k * c for k, c in enumerate(q) if k]
    return (homogenized(dq, a, b) * homogenized(p, a, b)
            - homogenized(dp, a, b) * homogenized(q, a, b))


p = {n: v for n, v in rows(6, 89) if n in (84, 85, 89)}
laguerre = laguerre_numerator(p[89], -33, 5)
wronskian = wronskian_numerator(p[84], p[85], -659, 100)
origin = wronskian_numerator(p[84], p[85], 0, 1)
assert laguerre < 0 and wronskian < 0 < origin
out = {
    "cap": 6,
    "ascending_coefficients_by_length": p,
    "laguerre": {"n": 89, "a": -33, "b": 5, "numerator": laguerre,
                 "denominator_power": 176},
    "wronskian": {"p": 84, "q": 85, "a": -659, "b": 100,
                  "numerator": wronskian, "origin": origin,
                  "denominator_power": 168},
}
Path('six-review.json').write_text(dumps(out, indent=2) + '\n')
print(laguerre, wronskian, origin)
