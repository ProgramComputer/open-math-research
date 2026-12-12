# Verification record

The independent mathematical review checked the December 1 argument for the three exceptional pairs, including the word count, the polynomial factorization, the tiling recurrence and the final odd-parity estimate at every interior index. The inequalities are strict there. The external argument also covers length zero and the ends of the support. [Primary proof at the reviewed revision](https://github.com/FlareZ123/sniper/blob/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Independent report](review.md)

## Upstream replay

The proof was first committed on December 1, 2026 in revision `76f7a25d8d44fad282408a9b6483424069c1fff0`. The reviewed snapshot is `733c4cc7a00182540f02c6fa315406fce43f4a97` from the same day. The proof file's SHA-256 is `d73fe0d7bd9792eba5bde8b1714b1f56004f5fbe838493aa625be08a4a4af0bb`. The Python verifier uses the standard library. To reproduce in an empty temporary directory, run

~~~sh
curl -fsSLO https://raw.githubusercontent.com/FlareZ123/sniper/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/sims/exceptional_lc_tiling_agent14.py
shasum -a 256 exceptional_lc_tiling_agent14.py
python3 exceptional_lc_tiling_agent14.py
~~~

The SHA-256 returned `77137c63a06044c315f2bf0c0609c387b77149b8cac118a31c50c1aaa718fa0f`. The run checked 42,925 adjacent coefficient ratio inequalities for $N\le50$, 4,602 strict deficits through $n=120$, 67,002 decomposition identities and 31,980 odd-parity estimates.

## Independent permutation census

Run `python3 original_definition_census.py` in this directory to enumerate every permutation of lengths zero through eight. The counts agreed for all three pattern pairs with the word statistic and with the coefficient formula in Python 3.13.5. [Census source](original_definition_census.py)

## Formal status

There are no Lean or Rocq sources in the pinned external topic. The review did not involve a kernel build or axiom audit. A local formalization started before the earlier proof was found checked the permutation-to-word correspondence for one pair. It supplies no formal verification of the log-concavity theorem.
