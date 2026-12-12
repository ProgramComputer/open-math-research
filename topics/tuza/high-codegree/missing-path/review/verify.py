"""Replay the compressed house package against every labelled pivot-link assignment."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from house_geometry import Chamber
from two_center import check as initial_pairs
from pivot_audit import check as check_group


def audit(topic,indices,coverage,diagnose=False):
    bundle=topic/'two-center'
    pairs=json.loads((bundle/'pairs.json').read_text())
    known=[json.loads(line)['id'] for line in (bundle/'certificates.jsonl').open()]
    rem=sorted(set(range(len(pairs)))-set(known))
    assert len(pairs)==1587 and len(known)==len(set(known))==1488 and len(rem)==99
    checked=initial_pairs(bundle,rem); report=[];total=Counter()
    if indices is None:indices=sorted(set(rem)-{1481,1586})
    assert len(indices)==len(set(indices)) and set(indices)<=set(rem)
    with subprocess.Popen([str(coverage)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        for idx in indices:
            archive=topic/'certificates'/f'pivot-{idx:04}.jsonl.gz'
            with gzip.open(archive,'rt') as stream:
                pivot=json.loads(next(stream))['pivot'];row=[]
                for k in range(4):
                    size=int(next(stream));assert size>0
                    data=Chamber(pairs[idx],pivot,k)
                    witnesses=(json.loads(next(stream)) for _ in range(size))
                    values,holes=check_group(data,witnesses,proc)
                    if holes:
                        print('uncovered',idx,pivot,k,values['uncovered'],holes[:3],flush=True)
                        if not diagnose:raise ValueError((idx,pivot,k,holes))
                    row.append(values);total.update(values)
                assert not stream.readline()
                print('checked',idx,pivot,'labelled assignments',sum(cell['assignments'] for cell in row),flush=True)
            report.append(dict(index=idx,pivot=pivot,chambers=row))
        proc.stdin.close();assert proc.wait()==0
    return dict(two_center=checked,pivots=report,totals=dict(total))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--topic',type=Path,default=Path(__file__).resolve().parent.parent)
    p.add_argument('--indices',nargs='+',type=int);p.add_argument('--record',type=Path)
    p.add_argument('--upstream',action='store_true',help='regenerate and audit the initial two-center catalogue')
    p.add_argument('--intermediates',type=Path,help='use retained sites.txt and exceptions.txt for the upstream check')
    p.add_argument('--cxx',default='c++');args=p.parse_args()
    if not __debug__:p.error('enable assertions')
    with TemporaryDirectory(prefix='tuza-house-review-') as temp:
        exe=Path(temp)/'coverage'
        subprocess.run([args.cxx,'-O3','-std=c++20',str(Path(__file__).with_name('coverage.cpp')),'-o',str(exe)],check=True)
        topic=args.topic.resolve()
        result=audit(topic,args.indices,exe)
        if args.indices is None:
            from sixanchors import check as hard_check
            hard_exe=Path(temp)/'sixanchors'
            subprocess.run([args.cxx,'-O3','-std=c++20',str(Path(__file__).with_name('sixanchors.cpp')),'-o',str(hard_exe)],check=True)
            result['six_anchors']=hard_check(topic/'anchor-matchings',topic/'two-center/pairs.json',hard_exe)
            result['six_anchors'].pop('groups')
        if args.upstream or args.intermediates:
            from upstream import audit_upstream
            result['upstream']=audit_upstream(topic,Path(temp),args.cxx,args.intermediates)
    if args.record:
        compact={k:v for k,v in result.items() if k!='pivots'}
        compact['pivot_pair_count']=len(result['pivots'])
        args.record.write_text(json.dumps(compact,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='pivots'},sort_keys=True))
    return 1 if result['totals']['uncovered'] else 0


if __name__=='__main__':sys.exit(main())
