# Original wide middle join from size 1000

Let $E_{n,k}$ count strict excedances in permutations whose cycles have length at least $k$. For $n\ge1000$, $k\ge8$ and $25k\le n$, the Lean theorem `RepositoryQuotientAudit.original_wide_interlacing_of_centered_and_exterior` joins the original centered-row estimates to an exterior list. The exterior hypothesis gives $H=\lfloor7\sqrt n/20\rfloor$ strictly increasing positive moduli $f_i$ below the fractional seam, with $E_{n,k}(-f_i)=0$ and $(-1)^{i+2}E_{n+1,k}(-f_i)>0$ for indices starting at zero. The conclusion is strict negative interlacing of the two quotients by their common simple zero, and weak interlacing of $E_{n,k}$ and $E_{n+1,k}$. [Conditional proof](RepositoryMediumWideRootTransfer.lean)

The entrance uses $\theta=(H+5/6)\pi/n$ and $b=\pi/\tan\theta$, so the seam modulus is $\exp(-b)$. The widened geometry gives $0<\theta<1/25$, $n\sin^2\theta>1$ and $2\sqrt n<b$. In particular $b^2+\pi^2<n\pi^2$. The phase at the seam stays below $(H+1)\pi$ because $\theta+12/25<\pi/6$. The original centered-row estimate selects the middle roots between complete integer phase levels. Those moduli lie strictly above the seam, and their successor signs follow the exterior list in the same index order. [Seam geometry](../front-middle-join/MediumWideJoinAngle.lean)

At $k\ge100$ and $48k\le n$, the existing centered theorem discharges the centered hypothesis. The specialization `RepositoryQuotientAudit.original_medium_wide_interlacing_of_exterior` needs only the exterior list. The interval $n<10000$ contains 284,272 pairs in this specialization. The checked theorem is conditional on supplying those witnesses.

## Verification

The [generalized hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46938561859) passed at `3c8e9970883f42783753aa53bd0cb7f75b927337`. All 193 repository source and staged-input hashes were matched by regenerating the dependency plan and compiler inputs. The run used eight authenticated frozen imports and replayed both new modules with Lean’s bundled kernel checker. The six exported declaration audits list only `propext`, `Classical.choice`, and `Quot.sound`. The geometry also compiled and replayed on native Lean 4.33.1. [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46938561859/artifacts/15639248442)

The raw log SHA-256 is `242163c2dd8851452c1c360b401534c888bd881f33d7f4360958ccc01a72822e`. The pins are Lean v4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Bowen Zuo’s supplying project at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Run from the repository root with the pinned Lean binaries on the path and an unused staging directory.

```sh
python3 -B topics/long-cycle-excedances/lean/fourier-wide-interlacing/check-medium-wide-join.py --plan
python3 -Bu topics/long-cycle-excedances/lean/fourier-wide-interlacing/check-medium-wide-join.py /tmp/medium-wide-middle
```

The narrower proof at size 4,800 first compiled and replayed at `c63dbead09f219021656c7afcc1d0bbc894f7931`. The generalized source has an independent agent-assisted review of the seam, phase signs, root-list join, and literal theorem scope. The reviewer disclosed work on existing supplying results. [Earlier run](https://github.com/ProgramComputer/open-math-research/actions/runs/46936907685) · [Independent review](https://github.com/ProgramComputer/open-math-research/pull/387#pullrequestreview-6156548363)

## Fractional seam at aspect twenty

For $n\ge1000$, the same fractional seam satisfies
$b>(12/5)\sqrt n$. Use $\cos\theta>99/100$ and
$\theta\sqrt n\le(19/50)\pi$ in
$b=\pi\cos\theta/\sin\theta$. If $20k\le n$, then
$(12/5)\sqrt n\ge10\sqrt k$, so the principal phase estimate applies
at the seam. The existing phase cells supply the signed middle list.

`RepositoryQuotientAudit.original_wide_interlacing_of_centered_and_exterior_of_aspect20`
gives the original strict quotient and weak literal interlacing conclusions
for $n\ge1000$, $k\ge8$ and $20k\le n$, with the centered rows and the
ordered exterior witnesses as hypotheses.

The aspect-twenty replay checked source commit
`fcc90ee744fee22402e0187fc03ba8670e936e25` with Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The 193 repository compiler inputs, eight Fourier patch digests and
effective staged inputs match. The bundled checker replayed both
changed modules. The nine declaration audits, including the
aspect-twenty theorem, use `propext`, `Classical.choice`, and `Quot.sound`.
[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46945458809) ·
[Independent source and scope review](https://github.com/ProgramComputer/open-math-research/pull/395#pullrequestreview-6157219905)

The log SHA-256 is
`a23f79de659a28c84f4dce40dd5a724c00f2a51d2a0366026a6325f253819ec3`.
Artifact `15641533436` has archive SHA-256
`4076cebde71abae97b939989d3238ba4d4000ed57388c0785d64d337150a3fd3`.
