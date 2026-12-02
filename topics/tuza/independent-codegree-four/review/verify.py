#!/usr/bin/env python3
"""Independent end-to-end computational review of the stated partial theorem."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import time

import pruning
import models

HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--geng',type=Path,required=True)
    ap.add_argument('--cxx',default='c++')
    ap.add_argument('--output',type=Path,help='optional path for the environment-specific run record')
    args=ap.parse_args();started=time.monotonic()
    prune_report,final=pruning.run(args.geng.resolve(),args.cxx)
    print('Independent full-singleton and root/wedge pruning passed.',flush=True)
    model_report=models.run(final)
    sources=['verify.py','pruning.py','models.py','singleton.cpp','profiles.cpp','maps.cpp',
             'pruning-data.json','certificates.json']
    result={'date':'2026-12-02','status':'Independent computational and paper-bridge review passed',
            'claim':'Every finite simple graph with maximum degree<=11, maximum edge triangle-codegree<=4, and independent common neighborhoods on every codegree-four edge satisfies tau<=2nu.',
            'pruning':prune_report,'models':model_report,
            'mathematical_bridge':'The peer report checks ambient completeness of the fixed-angle models, certificate extension over invisible/outside edges, heredity and edge-count induction.',
            'formal_verification':'None: no Lean or Rocq theorem checked; this is an agent-assisted independent review.',
            'enumeration_limit':'Connected graph isomorphism classes through order11 rely on nauty geng. All eliminations, root/glue arithmetic, model coverage and positive witnesses are checked by separately written programs.',
            'python':platform.python_version(),
            'compiler':subprocess.check_output([args.cxx,'--version'],text=True).splitlines()[0],
            'geng_binary_sha256':sha256(args.geng.read_bytes()).hexdigest(),
            'source_sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in sources},
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
