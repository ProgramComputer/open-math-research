"""Add the small wide range after verify_outer.py and retain the actual dependencies."""
from argparse import ArgumentParser
from pathlib import Path
import runpy

from pack_modules import pack


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("topic", type=Path)
    parser.add_argument("project", type=Path)
    args = parser.parse_args()
    topic = args.topic.resolve()
    project = args.project.resolve()
    circles = runpy.run_path(str(topic / "aspect-20/middle/two-circles/check-original.py"))
    ordered, frozen = circles["plan"]()
    small = circles["FINAL"]
    circles["BASE"]["compile_closure"](
        project, ordered, frozen, new={small}, final=circles["FINAL_THEOREM"], reuse=True, strict=True,
    )
    pack(project, {"OriginalOuterOccupation", small},
         [project / "generated-outer-aspect18", project / "generated-outer-aspect20"],
         project.parent / "outer.tar.gz")


if __name__ == "__main__":
    main()
