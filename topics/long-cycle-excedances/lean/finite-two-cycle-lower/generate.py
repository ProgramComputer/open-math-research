"""Generate a bounded original two-cycle certificate for lower sizes 144 through 191."""

from argparse import ArgumentParser
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COHORT = runpy.run_path(str(HERE.parent / 'finite-two-cycle-cohort/generate.py'))

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('cutoff', type=int)
    parser.add_argument('lower', type=int)
    parser.add_argument('upper', type=int)
    parser.add_argument('--output', type=Path, default=Path('.'))
    args = parser.parse_args()
    k, first, last = args.cutoff, args.lower, args.upper
    if not (144 <= first <= last < 192 and 2*k <= first and last+1 < 3*k):
        parser.error('expected a finite two-cycle range between lower sizes 144 and 191')
    args.output.mkdir(parents=True, exist_ok=True)
    stem = 'LowerSizeTwoCycle'
    (args.output / f'{stem}DataK{k}.lean').write_text(COHORT['group_numeric'](k, first, last, stem=stem))
    (args.output / f'{stem}ProofK{k}.lean').write_text(COHORT['group_proof'](k, first, last, stem=stem,
        certificate_module='LowerSizeTwoCycleCertificate',
        certificate_theorem='original_lower_size_two_cycle_interlacing_of_checked_windows'))
