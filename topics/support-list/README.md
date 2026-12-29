# An omitted support size in the Kikuta–Ruckle problem

🟩 **Full · Lean 4.37.1** for the 37-site disproof of [Csóka’s Conjecture 4.5, p. 139](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=139), including the [longer list in v2, Conjecture 3.5](https://arxiv.org/pdf/1505.06984v2#page=5). The [v3 list, Conjecture 4.7](https://arxiv.org/pdf/1505.06984v3#page=20) agrees with the published list.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25742414.svg)](https://doi.org/10.5281/zenodo.25742414)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Finite proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Distribute one unit of mass among 37 sites. A uniform random set of six sites wins when its mass strictly exceeds $11/64$. Equal mass on 29 sites wins on 1,425,060 samples, exceeding the best proposed allocation by 6,468 out of 2,324,784 samples.

Theorem 2 of the paper also gives a 22-site example for the shorter list. Theorem 1 proves that both lists fail for every $m\ge6$ when

$$
n=6m+1,\qquad k=m,\qquad
\frac{m}{6m-1}\le d<\frac{m-1}{6m-7}.
$$

The unique best uniform size is $n-8$. These two extensions have written proofs only. The unrestricted Kikuta–Ruckle question asks whether some uniform allocation is always optimal. It remains open.

## Reproduce

1. In this folder run `python3 verify.py` with Python 3.10 or later. Compare with [the exact output](verified.txt). Independent checks cover [22 sites](independent.py), [37 sites](independent37.py) and [the seven polynomial identities](independent_family.py).
2. Follow the [Linux build](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Alloc.resolution : Alloc.Claim`.
3. From the repository root use Python 3 and Tectonic to run `python3 shared/manuscripts/check.py --build topics/support-list/paper.tex`. Expect a clean build and matching records. The separate `--links` check requires network access. The proceedings PDF is about 10 MB and can exceed the default timeout.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #910](https://github.com/ProgramComputer/open-math-research/issues/910).
