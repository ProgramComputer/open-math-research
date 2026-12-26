"""Optional difference against the primary profiles on every padded pair."""
import os
from pathlib import Path
import sys

import numpy as np
from replay import profiles


def compare():
    folder = Path(__file__).resolve().parent.parent / 'bessel'
    os.chdir(folder)
    sys.path.insert(0, str(folder))
    from grid import arrays, getfunc, compute

    grids = [(np.arange(-15, end + 16) + 64) / (64 >> i)
             for i, end in enumerate((64, 64, 64, 1984))]
    x = np.unique(np.concatenate(grids))
    F, S = profiles(x, 64, 16)
    f, s = compute(x, *arrays(), getfunc())
    root = np.sqrt(np.outer(x, x))
    for label, P, Q in [('F', F, f), ('S', S, s)]:
        e = abs(P-Q)/root
        i, j = np.unravel_index(np.argmax(e), e.shape)
        print(label, e[i, j], "at", x[i], x[j], "pairs", e.size)
        assert e[i, j] < .001


if __name__ == '__main__':
    assert __debug__
    compare()
