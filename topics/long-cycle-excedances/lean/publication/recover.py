"""Recover only stable-source checkpoints pinned to authenticated hosted builds."""
import json, os, subprocess, sys, time, tarfile, zipfile, shutil
from tempfile import TemporaryDirectory
from pathlib import Path
from full import HERE, digest

def restore(dest):
    data=json.loads((HERE/'round.json').read_text())
    g=os.environ['GROUP']
    for a in data.get('previous',[]):
        if g not in a['use'] and '*' not in a['use']:continue
        target=dest/str(a['id'])
        target.mkdir(parents=True)
        with TemporaryDirectory() as td:
            z=Path(td)/'source.zip'
            for delay in (0,5,15,30,60):
                time.sleep(delay)
                with z.open('wb') as stream:
                    p=subprocess.run(['gh','api',f"repos/ProgramComputer/open-math-research/actions/artifacts/{int(a['id'])}/zip"],stdout=stream)
                if p.returncode==0:break
            p.check_returncode()
            if digest(z)!=a['sha256']:raise ValueError(a)
            with zipfile.ZipFile(z) as packed:
                member,=[m for m in packed.namelist() if m.endswith('.tar')]
                with packed.open(member) as src,(target/'proof.tar').open('wb') as dst:
                    shutil.copyfileobj(src,dst)
        print('Recovered',a['id'],a['group'],flush=True)

if __name__=='__main__':restore(Path(sys.argv[1]))
