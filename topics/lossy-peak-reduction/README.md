# Online peak reduction with lossy storage and power limits

**Proof.** Both online threshold rules in Johnson, Bar-Noy, Liu and Feng’s [2011 conjecture](https://doi.org/10.1016/j.suscom.2011.05.001) guarantee at least $1/H_n$ of the best offline peak reduction. Capacity limits the energy stored **after** conversion. Rule 2.b uses the latest full start **including** the current one.

**Formal verification — 🟩 Full · Lean 4.37.1** for [the two rules](lean/BResolution.lean), [the power limits](lean/BPowerResolution.lean) and [two examples separating the conventions](lean/BFailures.lean). See the [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25650474.svg)](https://doi.org/10.5281/zenodo.25650474)

## The guarantee

A site knows the number $n$ of slots and the maximum effective demand $D$ in advance. Individual demands, possibly negative after free supply, arrive one at a time. The battery starts full and has no terminal constraint. If the policy’s highest purchase is $R$ and the minimum offline peak is $R_*$, then

$$
H_n(D-R)\ge D-R_*,\qquad H_n=\sum_{j=1}^n\frac1j.
$$

The result covers each fixed charging efficiency in $(0,1]$ and also efficiencies that vary by slot. It applies both to signed requests and to purchases floored at zero. It assumes exact knowledge of $D$. It makes no claim about savings on an actual bill.

## Proof and sources

- [Theorem 1](paper.pdf#page=3) and [its proof](paper.pdf#page=4) give the all-horizon bound. Each interval test uses the actual slopes on earlier slots and slope one on the last. The resulting fractions sum to at most $H_n$.
- [Theorem 5](paper.pdf#page=5) allows separate charge and discharge limits and a class of concave charging curves. It uses nonnegative purchases and permits curtailment.
- [Proposition 6](paper.pdf#page=6) explains why changing the reset time or capping input at the empty space before applying efficiency can eliminate all savings.
- [Complete manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Search record](literature.md) · [Issue #729](https://github.com/ProgramComputer/open-math-research/issues/729)

The [journal abstract](https://www.sciencedirect.com/science/article/pii/S2210537911000357) states the conjecture. See [Table 3 and Definitions 6.1–6.2](https://citeseerx.ist.psu.edu/document?doi=9c2f0659f1fec5ff815c4e76bd849b3aa48b65e9&repid=rep1&type=pdf#page=19) and §9 of the 2 July 2011 preprint, checked in indexed text. The [2008 conference paper, p. 4](https://people.cs.pitt.edu/~kirk/cs3150spring2010/BarNoy1.pdf#page=4) gives the same two thresholds. The storage balance and the pseudocode require care. See [the convention checks](companion-review.md).

## Rebuild the paper

Use Python 3.10 or later, Tectonic 0.17.0 with its default bundle, and a checkout of this repository. From the repository root run

```sh
python3 -B shared/manuscripts/check.py --build topics/lossy-peak-reduction/paper.tex
```

Expect `PASS` and a match to the checked PDF. Add `--links` to test external citation targets with curl.

ProgramComputer directed the research with assistance from OpenAI Codex. The reviews are agent-assisted.
