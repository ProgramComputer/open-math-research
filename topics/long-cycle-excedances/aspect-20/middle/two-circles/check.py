"""Check the original numerator on the two-candidate contour with Arb."""
from pathlib import Path
import runpy

from flint import arb

SOURCE = Path(__file__).resolve().parents[1] / "check_amplitude.py"
amplitude = runpy.run_path(str(SOURCE))
pi = amplitude["pi"]
upper_max = amplitude["upperbound_max"]
lower_max = amplitude["lower"]


def audit():
    groups = [group for group in amplitude["kblocks"](20) if group[1] >= 8]
    assert groups[0][0] == 8 and groups[-1][1] == 499
    assert all(left[1] + 1 == right[0] for left, right in zip(groups, groups[1:]))
    counts = {"isolated": 0, "two candidates": 0}
    largest = {}
    for i in range(630):
        u, v = arb(i) / 2, arb(i + 1) / 2
        radius_lo = (u*u + pi*pi).sqrt()
        radius_hi = (v*v + pi*pi).sqrt()
        costs = amplitude["height_bounds"](u, v, groups[-1][1] - 1)
        size_lo = lower_max(arb(1000), radius_lo**2 / pi**2)
        for k, last, factors, _, _ in groups:
            log_amplitude = sum(cost*factor for cost, factor in zip(costs[1:last], factors))
            if 1 + 8*(pi/radius_hi)**2 > (1 + arb(4)/k)**2:
                name = "isolated"
                gain = arb(3)
                prefactor = upper_max(4*radius_hi**2/pi, 2*last*radius_hi/pi)
            else:
                name = "two candidates"
                gain = arb(14)/5
                prefactor = upper_max(4*radius_hi**2/pi, (arb(200)/3)*last*radius_hi/pi)
                prefactor = upper_max(prefactor, 2*radius_hi**3/pi**3)
            penalty = lower_max(size_lo*(1 + gain/last).log(), 20*k*(1 + gain/k).log())
            log_error = prefactor.log() + log_amplitude - penalty
            if not log_error < -arb(100).log():
                raise ArithmeticError((name, i, k, last, log_error))
            counts[name] += 1
            # Arbitration above uses exact enclosures. This maximum is descriptive.
            diagnostic = float(log_error.upper()), (i, k, last)
            if name not in largest or diagnostic > largest[name]:
                largest[name] = diagnostic
    print("All upper bounds on circle error divided by S are strictly below 1/100.")
    print("Cutoff groups:", len(groups), "height intervals:", 630)
    print("Certified boxes:", counts)
    print("Largest diagnostic log bounds and (height index, first cutoff, last cutoff):", largest)


if __name__ == "__main__":
    audit()
