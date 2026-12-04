"""Rebuild the authenticated research source tree with the stable Lean kernel."""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, sys, subprocess, time, json, re, tarfile, shutil, tempfile
from prepare import HERE, IMPORT, MATHLIB, RENAMES, PUBLICATION

RAW = 'd095ecbd42b2eca075c60f268d22feb948cfceb985d4dba4018669eca4b0f83f'
ROOT = 'AuditLongCycleAll'
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def stage(archive, wd):
    assert digest(archive)==RAW
    wd.mkdir()
    with tarfile.open(archive) as tar:
        for m in tar:
            assert m.isfile() and re.fullmatch(r'\w+(?:/\w+)*\.lean',m.name)
            p=wd/m.name
            assert not p.exists()
            p.parent.mkdir(parents=True,exist_ok=True)
            data=tar.extractfile(m).read()
            for a,b in RENAMES.items():
                if a.encode() in data:
                    data=re.sub(rb'(?<![\w.])'+re.escape(a.encode())+rb'(?![\w.])' if '.' in a else rb'\b'+a.encode()+rb'\b',b.encode(),data)
            p.write_bytes(data)
    assert len(list(wd.rglob('*.lean')))==9613
    shutil.copy(HERE/(ROOT+'.lean'),wd)
    for patch in sorted((HERE/'ports').glob('*.patch')):
        p=wd/(patch.stem.replace('.','/')+'.lean')
        subprocess.run(['patch','-s','--batch','--fuzz=0',str(p),str(patch)],check=True)
    import compatibility
    compatibility.apply(wd)
    for f in ('lean-toolchain','lake-manifest.json'):shutil.copy(PUBLICATION/f,wd)
    (wd/'lakefile.toml').write_text(f'''name = "all_cutoffs"
version = "0.1.0"
[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{MATHLIB}"
''')
    (wd/'modules.json').write_text(json.dumps({'.'.join(p.relative_to(wd).with_suffix('').parts):digest(p) for p in sorted(wd.rglob('*.lean'))}))

def rel(n):
    return Path(n.replace('.','/')+'.lean')

def graph(wd):
    hashes=json.loads((wd/'modules.json').read_text())
    deps={}
    for n in hashes:
        p=wd/rel(n)
        assert digest(p)==hashes[n]
        deps[n]={i for line in IMPORT.findall(p.read_text()) for i in line.partition('--')[0].split() if i.split('.')[0] not in {'Mathlib','Lean','Init','Batteries','Std','Qq','Aesop','ProofWidgets'}}
        assert deps[n]<=hashes.keys(),(n,deps[n]-hashes.keys())
    keys={}
    for n in TopologicalSorter(deps).static_order():
        keys[n]=sha256((hashes[n]+''.join(keys[m] for m in sorted(deps[n]))).encode()).hexdigest()
    return deps,keys

def closure(d,roots):
    pending=list(roots)
    seen=set()
    while pending:
        n=pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(d[n])
    return seen

def selections(d):
    groups={}
    def add(key,roots):
        groups[key]=closure(d,roots)
    add('low',['RepositoryOriginalAllCutoffs'])
    add('analytic',['CertifiedPhysicalRows','OriginalProjectionInterlacing','ProjectionFourierBox','OriginalSmallOccupationPhaseTail','OriginalAdaptiveOccupationRange','OriginalEarlyOccupationRanges'])
    add('eight',['CutoffEightFinitePrefix','FiniteResidualRange','ActiveCutoffNineProof'])
    add('two',['FiniteTwoCycleRange','LowerTwoCycleRange'])
    for i in range(5):
        add(f'sign{i}',[f'PhysicalLedgerCutoff{k}Original' for k in range(20+i,100,5)])
    for i in range(8):
        add(f'slab{i}',[n for n in d if re.fullmatch('OccupationSlab[0-9]+',n) and int(n[14:])%8==i])
    for key,root in [('outer','OriginalOuterOccupation'),('mid','OriginalMidAspectInterlacing'),('companion','OriginalCompanionBands'),('projection','OriginalProjectionRanges'),('lower','OriginalLowerAspect13Interlacing'),('circle','OriginalSmallTwoCircleInterlacing')]:
        add(key,[root])
    for i in range(5):
        add(f'physical{i}',[f'PhysicalLedgerCutoff{k}RootLists' for k in range(20+i,100,5)])
    for i in range(5):
        add(f'short{i}',[f'FiniteOccupationCutoff{k}' for k in range(9+i,84,5)])
    add('shortProbe',['FiniteOccupationCutoff83','FiniteOccupationCutoff81'])
    for i in range(15):
        add(f'shortLane{i}',[f'FiniteOccupationCutoff{k}' for k in range(9+i,84,15)])
    add('early',[n for n in d if re.fullmatch('FiniteOccupationDataK[0-9]+',n)]+['ExactInsertionTable','FinitePrefixPhaseWindows'])
    add('angles',['RationalAmplitudeWeights','ProjectionNumericCap','LowerAspect13Box','RationalAmplitudeSelection'])
    for i in range(4):
        add(f'repair{i}',[n for n in d if re.fullmatch('OccupationSlab[0-9]+',n) and int(n[14:])%32==4+8*i])
    for group in ('mid','companion','projection','outer','lower'):
        add(group+'Data',[n for n in groups[group] if re.fullmatch(
            r'(?:MidAspect|CompanionAspect|Projection|LowerAspect)\d+(?:Fourier)?Height\d+Trace|Projection\d+FourierArithmetic\d+|Aspect18Height\d+Link|RationalAmplitudeHeight\d+',n)])
    add('rounding',['LiteralLinearTable'])
    add('locate',['OriginalSmallOccupationPhaseTail','CertifiedPhysicalRows','PhysicalLedgerCutoff20RootLists','FiniteOccupationCutoff9'])
    add('residual',['OriginalPhysicalResidual'])
    groups['join']=set(d)
    return groups

if __name__=='__main__' and sys.argv[1]=='stage':
    stage(Path(sys.argv[2]),Path(sys.argv[3]))

def build(wd, group, dest, workers):
    assert PIN in subprocess.check_output(['lean','--version'],text=True)
    assert subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()==MATHLIB
    d,keys=graph(wd)
    obj=wd/'.lake/build/lib/lean'
    obj.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=str(obj)+os.pathsep+os.environ['LEAN_PATH'])
    selected=selections(d)[group] if group!='final' else set(d)
    good=set()
    for archive in sorted(dest.parent.glob('previous/*/*.tar')):
        with tarfile.open(archive) as tar:
            manifest=json.load(tar.extractfile('receipt.json'))
            for n,(key,h) in manifest.items():
                if n in good or key!=keys[n]:continue
                path=rel(n).with_suffix('.olean')
                data=tar.extractfile(str(path)).read()
                assert sha256(data).hexdigest()==h
                (obj/path).parent.mkdir(parents=True,exist_ok=True)
                (obj/path).write_bytes(data)
                good.add(n)
    for n in TopologicalSorter(d).static_order():
        if n in good and not d[n]<=good:
            good.remove(n)
            (obj/rel(n).with_suffix('.olean')).unlink()
    original=set(good)
    print('Selected',len(selected),'prior',len(good),'shared',len(selected&good),flush=True)
    failed=[]
    stop=time.monotonic()+17200
    def compile(n):
        target=obj/rel(n).with_suffix('.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        r=subprocess.run(['lean','-DmaxHeartbeats=2000000','-DmaxRecDepth=6000','-o',str(target),str(rel(n))],cwd=wd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode or n in ('OriginalLongCycleExcedance','AuditLongCycleAll') or 'sorry' in r.stdout:
            print(n,r.returncode,r.stdout[:30000],flush=True)
        if r.returncode or "declaration uses 'sorry'" in r.stdout:return False
        print('Checked',n,flush=True)
        return True
    g=TopologicalSorter({n:(d[n]&selected)-good for n in selected-good})
    g.prepare()
    ready=[]
    work={}
    with ThreadPoolExecutor(workers) as pool:
        while g.is_active() and time.monotonic()<stop:
            ready.extend(g.get_ready())
            ready.sort(reverse=True)
            while len(work)<workers and ready:
                n=ready.pop()
                if not d[n]<=good:
                    g.done(n)
                    continue
                work[pool.submit(compile,n)]=n
            if work:
                for f in wait(work,return_when=FIRST_COMPLETED).done:
                    n=work.pop(f)
                    if f.result():good.add(n)
                    else:failed.append(n)
                    g.done(n)
    dest.mkdir(exist_ok=True)
    receipt={}
    with tarfile.open(dest/(group+'.tar'),'w') as tar:
        for n in sorted(good-original):
            path=rel(n).with_suffix('.olean')
            receipt[n]=[keys[n],digest(obj/path)]
            tar.add(obj/path,arcname=str(path))
        p=dest/'receipt.json'
        p.write_text(json.dumps(receipt,sort_keys=True))
        tar.add(p,arcname='receipt.json')
    print('New',len(receipt),'missing',len(selected-good),'errors',failed,flush=True)
    if failed or selected-good:sys.exit(1)

if __name__=='__main__' and sys.argv[1]=='build':
    build(Path.cwd(),sys.argv[2],Path(sys.argv[3]).resolve(),int(sys.argv[4]))
