"""Stage the supplying cutoff proofs and check the original all-cutoff join."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
EXTERNAL = LEAN.parent / 'external-verification'
PACKER = LEAN.parent / 'all-cutoffs/lean/pack_modules.py'
V12_COMMIT = '46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554'
V12_URL = 'https://github.com/AlexZander-666/long-cycle-excedance-interlacing.git'
EARLY = (
    ('LongCycleBounds.FixedThreeAllSizes', '.', 282),
    ('LongCycleBounds.FixedFourAllSizes', '.', 423),
    ('LongCycleBounds.FiveCutoffVerified', 'cutoff-five/formal', 179),
)
SIX = 'LongCycleBounds.SixCutoffVerified'
SEVEN = 'LongCycleBounds.SevenCutoffAllSizes'
SOURCE_MODULES = (
    (LEAN / 'all-large-sizes/LiteralCycleLengthStatement.lean', 'LiteralCycleLengthStatement'),
    (HERE / 'OriginalLongCycleExcedanceStatement.lean', 'OriginalLongCycleExcedanceStatement'),
    (HERE / 'RepositoryOriginalAllCutoffs.lean', 'RepositoryOriginalAllCutoffs'),
)
MAIN_DECLARATION = 'RepositoryQuotientAudit.original_long_cycle_excedance_conjecture_of_at_least_eight'
IMPORT = re.compile(r'^(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\r\n]+)', re.M)


def module_path(module):
    return Path(*module.split('.')).with_suffix('.lean')


def closure(root, module):
    found = {}

    def visit(name):
        if name in found:
            return
        path = root / module_path(name)
        if not path.is_file():
            if name.split('.')[0] in {'Cluster', 'LongCycleBounds', 'LongCycleFinite', 'LongCycles'}:
                raise ValueError(f'missing supplying source for {name} in {root}')
            return
        data = path.read_bytes()
        found[name] = data
        for group in IMPORT.findall(data.decode()):
            for name in group.partition('--')[0].split():
                visit(name)

    visit(module)
    return found


def stage_sources(project, modules):
    added = 0
    for name,data in modules.items():
        destination = project / module_path(name)
        if destination.exists():
            if destination.read_bytes() != data:
                raise ValueError(f'supplying source versions disagree for {name}')
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            added += 1
    return added


def check_prior_inventory(name, modules):
    manifest = {
        EARLY[0][0]: EXTERNAL / 'cutoff-three/sources.json',
        EARLY[1][0]: EXTERNAL / 'cutoff-4-sources.json',
    }.get(name)
    if manifest is None:
        return
    recorded = json.loads(manifest.read_bytes())
    audit_only = {'IndependentCutoffThreeAudit', 'LongCycleBounds.IndependentCutoffThreeClaim'}
    expected = {name.removesuffix('.lean').replace('/','.'): digest
                for name,digest in recorded.items() if name not in audit_only}
    actual = {name: sha256(data).hexdigest() for name,data in modules.items()}
    if expected != actual:
        raise ValueError(f'{name} differs from its independently audited source inventory')


def stage_external_sources(project):
    """Add only the supplying import closures to the common pinned project."""
    with TemporaryDirectory(prefix='long-cycle-suppliers-') as temp:
        root = Path(temp)
        tag = root / 'v12'
        subprocess.run(['git','clone','--quiet','--depth','1','--branch','v1.2.0',V12_URL,str(tag)],
                       check=True)
        commit = subprocess.check_output(['git','rev-parse','HEAD'],cwd=tag,text=True).strip()
        if commit != V12_COMMIT:
            raise ValueError(f'unexpected supplying cutoff-three-through-six tag {commit}')
        earlier_added = 0
        for name,prefix,count in EARLY:
            modules = closure(tag / prefix, name)
            if len(modules) != count:
                raise ValueError(f'{name} requires {len(modules)} modules, expected {count}')
            check_prior_inventory(name, modules)
            earlier_added += stage_sources(project, modules)
            print(f'{name}: {count} supplying modules',flush=True)
        if earlier_added != 510:
            raise ValueError(f'expected 510 new earlier sources, added {earlier_added}')
        later = root / 'v13'
        cutoff_seven = runpy.run_path(str(EXTERNAL/'cutoff-seven/check.py'))
        cutoff_seven['prepare'](later)
        seven_modules = closure(later, SEVEN)
        if len(seven_modules) != 199 or stage_sources(project,seven_modules) != 44:
            raise ValueError('the checked cutoff-seven closure should have 155 common and 44 new modules')
        print(f'{SEVEN}: 199 supplying modules, 155 shared and 44 new',flush=True)


def audit_project(project, common):
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS','2'))

    def run(*args, **kw):
        return subprocess.run(args,cwd=project,env=env,check=True,**kw)

    version = run('lean','--version',capture_output=True,text=True).stdout.strip()
    if common['COMPILER'] not in version:
        raise ValueError(f'unexpected Lean compiler {version}')
    print(version,flush=True)
    run('lake','exe','cache','get')
    actual = run('git','-C','.lake/packages/mathlib','rev-parse','HEAD',capture_output=True,text=True).stdout.strip()
    if actual != common['MATHLIB']:
        raise ValueError(f'unexpected mathlib revision {actual}')
    print(f'mathlib {actual}',flush=True)
    run('lake','--wfail','build',*(f'+{name}:olean' for name,_,_ in EARLY),f'+{SIX}:olean',f'+{SEVEN}:olean')
    output = project/'.lake/build/lib/lean'
    for _,name in SOURCE_MODULES:
        compiled = run('lake','env','lean','-DwarningAsError=true','-o',str(output/f'{name}.olean'),
                       str(module_path(name)),capture_output=True,text=True)
        print(compiled.stdout,end='',flush=True)
        print(compiled.stderr,end='',flush=True)
    run('lake','env','leanchecker','--verbose','RepositoryOriginalAllCutoffs')
    check = project/'AllCutoffsAxiomCheck.lean'
    check.write_text('import RepositoryOriginalAllCutoffs\n'
                     '#print RepositoryQuotientAudit.OriginalLongCycleExcedanceConjecture\n'
                     '#print LiteralCycleLengthStatement.row\n'
                     '#print LiteralCycleLengthStatement.consecutive\n'
                     f'#print axioms {MAIN_DECLARATION}\n')
    audit = run('lake','env','lean',str(check),capture_output=True,text=True).stdout
    print(audit,end='',flush=True)
    match = re.search(rf"'{re.escape(MAIN_DECLARATION)}' depends on axioms:\s*\[([^]]+)\]",audit)
    if not match or set(map(str.strip,match.group(1).split(','))) - common['ALLOWED']:
        raise ValueError('all-cutoff axiom audit is missing or contains unexpected axioms')
    print('Conditional original all-cutoff theorem compiled and replayed',flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('project',type=Path,help='fresh build directory')
    parser.add_argument('--source-only',action='store_true')
    parser.add_argument('--archive',type=Path,help='save the checked import closure as a .tar.gz')
    args = parser.parse_args()
    if args.source_only and args.archive is not None:
        parser.error('--archive requires a compiled and replayed build')
    project = args.project.resolve()
    project.mkdir(parents=True)
    common = runpy.run_path(str(LEAN/'common-pin/check.py'))
    common['prepare'](project)
    stage_external_sources(project)
    stage_sources(project,{name: path.read_bytes() for path,name in SOURCE_MODULES})
    if not args.source_only:
        audit_project(project,common)
    if args.archive is not None:
        pack = runpy.run_path(str(PACKER))['pack']
        pack(project, {'RepositoryOriginalAllCutoffs'}, [], args.archive.resolve())


if __name__ == '__main__':
    main()
