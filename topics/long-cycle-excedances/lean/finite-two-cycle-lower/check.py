"""Check the lower-size determinant and two original cutoff-49 pairs."""

from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / 'fourier-wide-interlacing/check.py'))

if __name__ == '__main__':
    WIDE['main'](
        root='LowerSizeTwoCycleProofK49',
        checked={
            'LowerSizeTwoCycleDeterminant', 'FiniteTwoCycleCertificate', 'LowerSizeTwoCycleCertificate',
            'LowerSizeTwoCycleDataK49', 'LowerSizeTwoCycleProofK49',
        },
        final='RepositoryQuotientAudit.LowerSizeTwoCycleCutoff49.original_pairs',
        extra_dirs=(HERE, LEAN / 'finite-two-cycle-prefix', LEAN / 'finite-two-cycle-cohort',
                    LEAN / 'finite-halfaxis', LEAN / 'finite-halfaxis-block', LEAN / 'compact-rows',
                    LEAN / 'two-cycle-determinant'),
    )
