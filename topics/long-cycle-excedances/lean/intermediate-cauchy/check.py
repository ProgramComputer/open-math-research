"""Check the two original-row Fourier boundary errors at intermediate sizes."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
WIDE = runpy.run_path(str(HERE.parent / "fourier-wide-interlacing/check.py"))

if __name__ == "__main__":
    root = "IntermediateCauchyOriginal"
    WIDE["main"](
        root=root,
        checked={root, "IntermediateCauchyDecay", "IntermediateCauchyPair", "SmallCutoffCircle"},
        final="OpenMathResearch.LongCycleExcedances.original_intermediate_normalized_fourier_errors",
        extra_dirs=(HERE,),
    )
