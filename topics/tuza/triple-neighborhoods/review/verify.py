"""Audit the six positive templates, plus optional direct five-cycle certificates."""
import argparse
import json
from pathlib import Path
import sys
sys.dont_write_bytecode=True
import paths
import squares


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('square_certificates',type=Path)
    p.add_argument('path_certificates',type=Path)
    p.add_argument('--pentagon',type=Path,help='also verify two direct certificates on a closed five-cycle')
    p.add_argument('--record',type=Path);args=p.parse_args()
    if not __debug__:p.error('enable assertions')
    result=dict(square=squares.audit(args.square_certificates),path=paths.audit(args.path_certificates))
    if args.pentagon:
        import wheels
        result['additional_pentagon']=wheels.audit(args.pentagon)
    if args.record:args.record.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))

if __name__=='__main__':main()
