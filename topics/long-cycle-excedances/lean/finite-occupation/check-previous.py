"""Bring the earlier pinned finite proofs into the final small-size checker."""

from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent


def recover_two_cycle_leaves(driver, size_range, directory, project, objects):
    modules = 0
    for lane,domain in enumerate(driver["lane_ranges"](size_range)):
        folder = driver["lane_directory"](directory,lane)
        manifest = json.loads((folder/"manifest.json").read_text())
        expected = {name:source.encode()
                    for name,source,_ in driver["staged_sources"](size_range,domain)}
        if set(manifest) != set(expected):
            raise ValueError(f"Different {size_range.stem} two-cycle lane {lane}")
        for name,source in expected.items():
            obj = folder/(name+".olean")
            if manifest[name] != {"source":sha256(source).hexdigest(),"object":sha256(obj.read_bytes()).hexdigest()}:
                raise ValueError(f"Different two-cycle proof at {name}")
            (project/(name+".lean")).write_bytes(source)
            shutil.copyfile(obj,objects/obj.name)
            modules += 1
    print(f"Authenticated {modules} {size_range.stem} proof objects",flush=True)


def load_two_cycle(project, evidence, checked, objects):
    driver = runpy.run_path(str(LEAN/"finite-two-cycle-cohort/check-domain.py"))
    ordered, frozen, inputs = {}, set(), set()
    for size_range in (driver["UPPER"],driver["LOWER"]):
        sources, pinned = driver["plan"](size_range)
        ordered.update(sources)
        frozen.update(pinned)
        inputs.add(size_range.certificate_module)
    inputs.update(driver["CHECKED"]|{"LowerSizeTwoCycleDeterminant"})
    driver["BASE"]["compile_closure"](project,ordered,frozen,new=inputs,strict=True,reuse=True,
        final="RepositoryQuotientAudit.original_lower_size_two_cycle_interlacing_of_checked_windows")

    for group in ("UPPER","LOWER"):
        size_range = driver[group]
        directory = evidence / group.lower()
        recover_two_cycle_leaves(driver,size_range,directory,project,objects)
        name = size_range.joined_module
        payload = driver["join_source"](size_range)
        if (LEAN/"finite-two-cycle-cohort"/(name+".lean")).read_text() != payload:
            raise ValueError(f"Different tracked quantified theorem for {name}")
        (project/(name+".lean")).write_text(payload)
        checked(name,["RepositoryQuotientAudit."+size_range.endpoint])


def build_direct(project, base):
    dirs = (LEAN/"finite-residual", LEAN/"finite-halfaxis-block", LEAN/"finite-halfaxis",
            LEAN/"compact-rows", *base["SOURCE_DIRS"])
    ordered, frozen = {}, set()
    for root in ("FiniteResidualRange","ActiveCutoffNineProof","HalfAxisBlock",
                 "ArithmeticBlocks","SplitHalfAxis"):
        sources,pinned = base["plan"](root,set(),tuple(dict.fromkeys(dirs)))
        ordered.update(sources)
        frozen.update(pinned)
    new = {"FiniteResidualRange","ActiveCutoffNineProof","ActiveCutoffNineData"}
    new.update(f"FiniteResidualCutoff{k}" for k in range(8,12))
    new.update(f"FiniteResidualDataK{k}" for k in range(8,12))
    base["compile_closure"](project,ordered,frozen,new=new,strict=True,reuse=True,
                            final="RepositoryQuotientAudit.original_short_finite_residual")


def load_cutoff_eight(evidence, project, objects):
    folder = LEAN/"finite-halfaxis-block"
    driver = runpy.run_path(str(folder/"check_prefix.py"))
    expected_archives = dict(re.findall(r"^\| `(common|lane-\d+|final)` \| \d+ \| `([a-f0-9]{64})`",
                            (folder/"prefix-verification.md").read_text(),flags=re.M))
    if len(expected_archives)!=18:
        raise ValueError("Unexpected archived cutoff-eight checkpoint roster")

    with TemporaryDirectory() as temporary:
        archived = Path(temporary)
        for name,expected in expected_archives.items():
            artifact = "final-attempt-1" if name=="final" else name
            source = evidence/artifact
            if (source/(name+".sha256")).read_text().strip()!=expected:
                raise ValueError(f"Different documented cutoff-eight digest for {name}")
            driver["restore"](archived,source,name)
        plan = json.loads((archived/"prefix-plan.json").read_text())
        count = 0
        for lane,names in enumerate(plan):
            receipts = json.loads((archived/f"lane-{lane}.json").read_text())
            if list(receipts)!=names:
                raise ValueError(f"Different cutoff-eight cutoff lane {lane}")
            for name,record in receipts.items():
                paths = driver["associated_objects"](archived,name)
                if record!={str(path):driver["digest"](archived/path) for path in paths}:
                    raise ValueError(f"Different original cutoff-eight object for {name}")
                count += 1
        if count!=1186:
            raise ValueError("Unexpected number of cutoff-eight lane modules")
        print(f"Authenticated {count} archived cutoff-eight lane objects",flush=True)
        for source in (archived/driver["GENERATED"]).glob("*.lean"):
            target = project/source.name
            if target.exists() and target.read_bytes()!=source.read_bytes():
                raise ValueError(f"Conflicting generated cutoff-eight source for {source.name}")
            shutil.copyfile(source,target)
        for source in (archived/driver["OBJECTS"]).rglob("*.olean*"):
            relative = source.relative_to(archived/driver["OBJECTS"])
            target = objects/relative
            if not target.exists():
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(source,target)


def complete(project, evidence, checked, objects, base):
    build_direct(project,base)
    load_two_cycle(project,evidence,checked,objects)
    load_cutoff_eight(evidence/"cutoff-eight",project,objects)
    for module, theorem in (
        ("OriginalFiniteCoverDispatch","original_finite_scope_dispatch"),
        ("OriginalShortComplete","original_short_complete"),
    ):
        shutil.copyfile(HERE/(module+".lean"),project/(module+".lean"))
        checked(module,["RepositoryQuotientAudit."+theorem])
