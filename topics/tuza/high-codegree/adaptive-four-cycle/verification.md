# Verification of the four-cycle reduction

The verified claim is the local packing–covering reduction stated in the [proof](README.md). It gives one additional exclusion in an edge-minimal Tuza counterexample at maximum degree eleven and book number five. Formal verification is ⬜ None.

The producer replay checked 42,684 exterior types and eliminated 31,599 by single-center reductions. For the 11,085 retained types it checked the bounds on 88,680 oriented instances and the adaptive tree on all 3,139,714,705,707 ordered bounding-profile triples. The 1,181 core templates generate 3,347 decision nodes, 2,063 direct leaves, and maximum depth 13. The regenerated [producer result](results.json) matched byte for byte.

The independent domain replay regenerated the 42,684 types and checked every retained join and all 31,599 positive singleton witnesses. A separate rediscovery rerun reconstructed all 31,599 witnesses without taking them from the retained hints. The independent adaptive transfer regenerated all 2,837,760 site and boundary recipes on the literal local graphs, checked 22,702,080 coordinates in the frozen domination witnesses, and replayed the adaptive tree. The two reviews are agent-assisted and non-blind. Their scopes and retained data are in their reports. [Domain review](review-sites/README.md) · [Adaptive transfer](review-transfer/README.md)

The independent transfer sources were compared byte for byte with the transferred review originals. The research package uses relative input paths. The portable replay needs no external price table. An optional comparison against the preserved producer price table matched all 2,837,760 local costs and its previously recorded digest. The package includes the [transfer report](review-transfer/results.json) and [input hashes](review-transfer/sha256.json).

## Commands and measured replay

Run these commands from `topics/tuza/high-codegree/adaptive-four-cycle`. The replays used Python 3.13.5 and Apple clang 21.0.0, one command at a time, with temporary C++ executables. Verification used the default read-only modes, plus explicit report outputs directed to a scratch directory.

~~~sh
python3 -B verify.py
python3 -B review-sites/check.py
python3 -B review-transfer/check.py
python3 -B review-transfer/regression.py
python3 -B ../three-missing/verify.py
python3 -B review-sites/check.py --rediscover-singletons
~~~

| Replay | Wall seconds | Peak RSS bytes |
| --- | ---: | ---: |
| Producer certificate | 10.44 | 143,278,080 |
| Independent domain and witness replay | 4.20 | 45,449,216 |
| Independent adaptive transfer | 6.59 | 169,623,552 |
| Old-method regression | 3.22 | 145,096,704 |
| Three-missing regression | 3.05 | 144,687,104 |
| Independent singleton rediscovery | 61.88 | 114,753,536 |

Peak RSS is reported by `/usr/bin/time -l` on macOS. The old-method replay matched its [stored regression](review-transfer/regression-results.json) byte for byte. After sharing exterior-site enumeration and the local evaluator, the three-missing replay matched its [stored arithmetic](../three-missing/results.json) byte for byte, including all three strict budgets and 54 singleton cases.
