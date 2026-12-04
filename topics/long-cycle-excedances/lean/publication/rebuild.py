"""Rebuild the all-cutoff source package without Actions receipts or prebuilt proof objects."""
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, os, shutil, subprocess, re
from source_package import unpack, read, path

HERE = Path(__file__).resolve().parent
PINS = HERE.parents[3] / 'shared/lean/publication'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
IMPORT = re.compile(r'(?m)^(?:(?:public|meta|private)[ \t]+)*import[ \t]+([^\n]+)')

def prepare(src,wd):
    unpack(src,wd)
    for f in ('lean-toolchain','lake-manifest.json'):
        shutil.copyfile(PINS/f,wd/f)
    (wd/'lakefile.toml').write_text(f'''name = "all_cutoffs"
version = "0.1.0"
[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"
''')

def graph(wd,manifest):
    deps={}
    for n,b in read(wd,manifest):
        deps[n]={i for line in IMPORT.findall(b.decode()) for i in line.partition('--')[0].split()
                 if i.split('.')[0] not in {'Mathlib','Lean','Init','Batteries','Std','Qq','Aesop','ProofWidgets'}}
    seen=set()
    pending=['AuditLongCycleAll']
    while pending:
        n=pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(deps[n])
    if seen!=set(deps):
        raise ValueError('The proof inventory differs from the audit import closure')
    return deps

def build(wd,manifest,jobs):
    os.chdir(wd)
    if LEAN not in subprocess.check_output(['lean','--version'],text=True):
        raise RuntimeError('Wrong Lean release')
    if subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()!=MATHLIB:
        raise RuntimeError('Wrong mathlib revision')
    for f in ('lean-toolchain','lake-manifest.json'):
        if (PINS/f).read_bytes()!=(wd/f).read_bytes():
            raise RuntimeError('Changed pin: '+f)
    deps=graph(wd,manifest)
    obj=wd/'.lake/build/lib/lean'
    obj.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_PATH=str(obj)+os.pathsep+os.environ['LEAN_PATH'])
    def compile(n):
        out=obj/Path(path(n)).with_suffix('.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        p=subprocess.run(['lean','-DmaxHeartbeats=2000000','-DmaxRecDepth=6000','-o',str(out),path(n)],
                         env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or "declaration uses 'sorry'" in p.stdout:
            print(p.stdout,flush=True)
            raise RuntimeError(n)
        print('Checked',n,flush=True)
    order=TopologicalSorter(deps)
    order.prepare()
    queue=[]
    active={}
    with ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            queue.extend(order.get_ready())
            while queue and len(active)<jobs:
                n=queue.pop()
                active[pool.submit(compile,n)]=n
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                f.result()
                order.done(active.pop(f))
    print('Complete:',len(deps))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('prepare','build'))
    parser.add_argument('source',type=Path)
    parser.add_argument('workspace',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    wd=args.workspace.resolve()
    manifest=args.source.resolve()/'modules.json'
    if args.action=='prepare':
        prepare(args.source.resolve(),wd)
        print(len(graph(wd,manifest)),'checked source hashes in the theorem import closure')
    else:
        build(wd,manifest,args.jobs)
