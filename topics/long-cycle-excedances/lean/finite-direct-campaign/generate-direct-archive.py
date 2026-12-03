"""Create and authenticate one cutoff's dyadic archive for a finite roster."""

from argparse import ArgumentParser
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent.parent.parent / "finite-prefix/dyadic-windows"


def select(path, cutoff):
    with path.open(newline='') as source:
        keys = [(int(k),int(n)) for k,n in csv.reader(source)]
    sizes = [n for k,n in keys if k==cutoff]
    if sizes != sorted(set(sizes)) or not sizes or min(sizes)<2*cutoff or max(sizes)>250:
        raise ValueError(f'invalid old-size roster at cutoff {cutoff}')
    return sizes


def check_and_select(source, destination, cutoff, sizes, verifier):
    report = verifier(source,cutoff,sizes[0],sizes[-1])
    chosen = set(sizes)
    observed = {n:0 for n in sizes}
    digest = sha256()
    with gzip.open(source,'rb') as raw, destination.open('wb') as archive:
        with gzip.GzipFile(filename='',fileobj=archive,mode='wb',mtime=0) as filtered:
            for line in raw:
                n,rank,*_ = json.loads(line)
                if n in chosen:
                    if rank != observed[n]:
                        raise ValueError((cutoff,n,rank))
                    observed[n]+=1
                    digest.update(line)
                    filtered.write(line)
    if any(observed[n]!=(n-2)//2 for n in sizes):
        raise ValueError(f'incomplete old-size roster at cutoff {cutoff}')
    return {'cutoff':cutoff,'pairs':len(sizes),'windows':sum(observed.values()),
            'strict_signs':4*sum(observed.values())+sum(n%2 for n in sizes),
            'uncompressed_sha256':digest.hexdigest(), 'unfiltered':report}


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('roster',type=Path)
    parser.add_argument('cutoff',type=int)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--generator',type=Path,default=SOURCE/'generate.py')
    parser.add_argument('--verifier',type=Path,default=SOURCE/'verify.py')
    parser.add_argument('--unfiltered',type=Path)
    args=parser.parse_args()
    sizes=select(args.roster,args.cutoff)
    verifier=run_path(str(args.verifier))['check']
    with TemporaryDirectory(dir=args.destination.parent) as temp:
        candidate=Path(temp)/'selected.jsonl.gz'
        if args.unfiltered is not None:
            report=check_and_select(args.unfiltered,candidate,args.cutoff,sizes,verifier)
        else:
            generator=run_path(str(args.generator))['generate']
            unfiltered=Path(temp)/'windows.jsonl.gz'
            with unfiltered.open('wb') as source:
                with gzip.GzipFile(filename='',fileobj=source,mode='wb',mtime=0) as stream:
                    generation=generator(args.cutoff,sizes[0],sizes[-1],stream)
            report=check_and_select(unfiltered,candidate,args.cutoff,sizes,verifier)
            if generation['uncompressed_sha256'] != report['unfiltered']['uncompressed_sha256']:
                raise ValueError('different producer and independent replay digests')
        candidate.replace(args.destination)
    print(json.dumps(report,sort_keys=True))
