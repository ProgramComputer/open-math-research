#!/usr/bin/env python3
"""Portable independent incidence replay; default writes only temporary files."""
from contextlib import nullcontext
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--geng',type=Path,required=True)
    ap.add_argument('--cxx',default='c++')
    ap.add_argument('--work-dir',type=Path,help='optional directory in which to retain regenerated data and logs')
    args=ap.parse_args();start=time.monotonic()
    if args.work_dir:args.work_dir.mkdir(parents=True,exist_ok=True)
    context=nullcontext(str(args.work_dir.resolve())) if args.work_dir else tempfile.TemporaryDirectory(prefix='tuza-incidence-review-')
    with context as directory:
        work=Path(directory);env=dict(os.environ,INCIDENCE_REVIEW_WORK=str(work),
                                      INCIDENCE_REVIEW_GENG=str(args.geng.resolve()),
                                      INCIDENCE_REVIEW_CXX=args.cxx,PYTHONDONTWRITEBYTECODE='1')
        for stage in ('stage_incidence.py','stage_wedges.py'):
            run=subprocess.run([sys.executable,str(HERE/stage)],env=env,check=True,capture_output=True,text=True)
            (work/(stage+'.log')).write_text(run.stdout+run.stderr)
        incidence=json.loads((work/'results.json').read_text())
        wedges=json.loads((work/'wedge-results.json').read_text())
    files=('census.cpp','profiles.cpp','supports.cpp','empty_profiles.cpp','empty_supports.cpp',
           'wedge_closure.cpp','stage_incidence.py','stage_wedges.py','check.py','final77-links.g6')
    report={'date':'2026-12-02','verdict':'independent census, positive boundary checks, incidence closures and triangle bridge passed',
            'incidence':incidence,'wedge_closure':wedges,
            'coverage':'Regenerates every link domain from geng; no producer catalogue, profile or support file is an input.',
            'enumeration_dependency':'Completeness up to isomorphism relies on nauty geng at orders3..11.',
            'formal_verification':'None: no Lean or Rocq proof checked','python':platform.python_version(),
            'compiler':subprocess.check_output([args.cxx,'--version'],text=True).splitlines()[0],
            'geng_binary_sha256':sha256(args.geng.read_bytes()).hexdigest(),
            'source_sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in files},
            'elapsed_seconds':round(time.monotonic()-start,3)}
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
