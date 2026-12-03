# Exact finite two-cycle verification

Let $E_{n,k}(t)$ be the strict-excedance polynomial of permutations on $n$ labels whose cycles all have length at least $k$. For every $192\le n\le250$ with $2k\le n\le3k-2$, the quotients $E_{n,k}(t)/t$ and $E_{n+1,k}(t)/t$ have simple negative roots in strict interlacing order. The original rows weakly interlace. The range contains 2,159 pairs.

For each pair, the proof uses eight exact coefficients of each row to enclose four or five exterior roots. The integer check supplies both strict old endpoint signs and a strict successor sign throughout each window. The ordered windows precede the first middle phase sample. The original two-cycle determinant supplies the remaining roots, including the central and reciprocal arrangements. The 10,369 windows require 31,107 exact sign checks.

- [Complete original theorem](FiniteTwoCycleRange.lean) in `RepositoryQuotientAudit.original_interlacing_two_cycle_through250`
- [Checked window transfer](FiniteTwoCycleCertificate.lean), [exact coefficient recurrence](FiniteTwoCyclePrefixRows.lean), and [the original determinant](../two-cycle-determinant/TwoCycleOriginalDeterminant.lean)
- [Eight-coefficient interval checker and first fixed-cutoff proof](../finite-two-cycle-prefix/README.md)

The cutoff-95 throughput test checked 59 original pairs and 282 exterior windows. The numerical module compiled in 57.48 seconds and replayed in 56.14 seconds, measured from adjacent workflow log timestamps. The quantified original proof compiled and replayed in about 17.7 further seconds. [Pinned cutoff-95 check](https://github.com/ProgramComputer/open-math-research/actions/runs/47002114015)

## Reproduce

Use Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The checker generates every numerical input directly from the pinned source. Four lanes can build in separate fresh project directories. They share an evidence directory, and the final stage regenerates the expected input hashes before loading the audited object files. An optional `--retained-imports` argument takes the pinned common import archive.

```sh
driver=topics/long-cycle-excedances/lean/finite-two-cycle-cohort/check-domain.py
evidence=/tmp/finite-two-cycle-evidence
python3 -Bu "$driver" --plan
for lane in 0 1 2 3; do
  python3 -Bu "$driver" "/tmp/finite-two-cycle-lane-$lane" --evidence "$evidence" --lane "$lane"
done
python3 -Bu "$driver" /tmp/finite-two-cycle-join --evidence "$evidence"
```

## Independent review

An independent agent-assisted source review checked the generated final theorem at `1e410d02f12fcb2cb8076c349020ebe4a136c106`. The 61 cutoff groups run from 65 through 125. Their old sizes run from $\max(192,2k)$ through $\min(250,3k-2)$, inclusive. The reviewer confirmed the unchanged cutoff, the next-size successor, and both forms of interlacing. The generated theorem source has SHA-256 `5df22b2fd9ddc131912fb3985f69574682bb666483ca5b809367e9c74057d713`. The reviewer also checked the same-run artifact download, exact module list, regenerated source hashes and object hashes used before the final replay.

## Production verification

The [hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/47004465224) used proof commit `1e410d02f12fcb2cb8076c349020ebe4a136c106`. Lean 4.33.1 reported `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The four lanes checked 541, 537, 544 and 537 pairs, respectively. Each compiled and replayed its coefficient and root-window modules. The final job regenerated and authenticated all 122 source and object hash pairs and compiled and replayed the quantified original theorem. Its axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`. The raw final log has SHA-256 `a9479dc1f5c1029ac68c5a69e1305e50f23e59c9db8c1210529d95d85635569f`. [Final report](https://github.com/ProgramComputer/open-math-research/actions/runs/47004465224/artifacts/15674084061)

An independent arithmetic implementation used the cycle containing the least label to reconstruct the coefficients. It matched the 10,369 ordered dyadic windows and all 31,107 interval checks. The ordered window digest is `d3ff3567ebebfb73163fdbe3ef86a740042f0c929088cd675a45e62605dd71ea`. The proof covers 2,157 pairs beyond the two cutoff-65 pairs checked in [research PR #422](https://github.com/ProgramComputer/open-math-research/pull/422).

## Lower sizes 144 through 191

For every $144\le n\le191$ with $2k\le n\le3k-2$, the two original quotients have simple negative roots in strict interlacing order. The original rows weakly interlace. The [quantified Lean theorem](LowerTwoCycleRange.lean) is `RepositoryQuotientAudit.original_interlacing_two_cycle_144_through191`. This is 1,328 pairs beyond the upper-size proof, including the two pairs at cutoff 49 already checked in the [determinant and original-pair pilot](../finite-two-cycle-lower/README.md).

The same checked eight-coefficient windows supply four original exterior roots per pair. A separate positive determinant from size 144 supplies the remaining old and successor roots. The independent agent-assisted scope review enumerated the two-cycle cases from $\lfloor n/k\rfloor=\lfloor(n+1)/k\rfloor=2$ and compared the 47 cutoff imports and boundary conditions. It checked that the exact insertion recurrence binds both eight-coefficient rows to the same cutoff, and that the determinant partitions its shared companions at $\lfloor n/2\rfloor$ and handles the successor boundary separately. [Independent scope review](https://github.com/ProgramComputer/open-math-research/pull/426#pullrequestreview-6162477944)

Independent rational reconstruction by the cycle containing the least label agreed on all 5,312 exterior windows and their 15,936 signed interval checks. The ordered window digest is `51fd645e09d134a319828aea876559ca32029969bf1ebff5e6036e52c595e453`.

The [hosted proof](https://github.com/ProgramComputer/open-math-research/actions/runs/47014369403) built commit `7de316cf55d22b691a8f9b1e5a19bbd7c8a9e11d` on Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The three lanes checked 442, 443 and 443 pairs. The final job authenticated all 94 source and object pairs, compiled the quantified theorem and replayed it with the stock Lean kernel. The axiom report contains `propext`, `Classical.choice`, and `Quot.sound`. The tracked quantified source is byte-for-byte identical to the final job input. Its SHA-256 is `3c204bd3ca827e80529469a6333a6bd67007ec99231f13955cf6b50bc468aa75`. The raw final log has SHA-256 `db4556025416c8e3a9b1cb9ce11f637b2058ddfd5143f4f154d1128c5bb78abb`. [Final verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/47014369403/artifacts/15676798204)

```sh
driver=topics/long-cycle-excedances/lean/finite-two-cycle-cohort/check-domain.py
evidence=/tmp/lower-finite-two-cycle-evidence
python3 -Bu "$driver" --lower-range --plan
for lane in 0 1 2; do
  python3 -Bu "$driver" "/tmp/lower-finite-two-cycle-lane-$lane" --lower-range --evidence "$evidence" --lane "$lane"
done
python3 -Bu "$driver" /tmp/lower-finite-two-cycle-join --lower-range --evidence "$evidence"
```
