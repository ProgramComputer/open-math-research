#!/usr/bin/env python3
"""Check the original wide-aspect middle join with supplied exterior witnesses."""

from pathlib import Path
import runpy

WIDE = runpy.run_path(str(Path(__file__).with_name("check.py")))

if __name__ == "__main__":
    root = "RepositoryMediumWideRootTransfer"
    WIDE["main"](
        root=root,
        checked={root, "MediumWideJoinAngle"},
        final="RepositoryQuotientAudit.original_wide_interlacing_of_centered_and_exterior_of_aspect20",
    )
