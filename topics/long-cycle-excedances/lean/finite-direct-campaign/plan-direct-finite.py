"""Enumerate finite original-row pairs and distribute full Horner work."""

from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path


def target_pairs(two_cycle_min):
    for k in range(8, 126):
        for n in range(2*k, 251):
            if k == 8 and n >= 32:
                continue
            if (n, k) in ((36, 9), (37, 9), (192, 65), (193, 65)):
                continue
            if two_cycle_min is not None and n >= two_cycle_min and n+1 < 3*k:
                continue
            yield n, k


def sign_count(n):
    return 4*((n-2)//2) + n%2


def horner_slots(n):
    return ((n-2)//2)*(4*n-2)+(n%2)*n


def checkpoint_weight(n):
    # Rounded ratio of observed per-sign and per-position native CPU costs.
    return horner_slots(n)+144*sign_count(n)


def get_chunks(pairs, target_slots):
    grouped = defaultdict(list)
    for n, k in pairs:
        grouped[k].append(n)
    for k, sizes in sorted(grouped.items()):
        chunk = []
        cost = 0
        for n in sizes:
            work = checkpoint_weight(n)
            if chunk and cost+work > target_slots:
                yield cost,k,chunk
                chunk = []
                cost = 0
            chunk.append(n)
            cost += work
        if chunk:
            yield cost,k,chunk


def plan(pairs, shards):
    total = sum(checkpoint_weight(n) for n, k in pairs)
    bins = [[] for _ in range(shards)]
    loads = [0] * shards
    # Whole old-size pairs stay in one shard. Keep each block within a cutoff.
    chunks = get_chunks(pairs,max(1,total//(3*shards)))
    for work,k,sizes in sorted(chunks, reverse=True):
        shard = min(range(shards),key=loads.__getitem__)
        bins[shard].append({'cutoff':k,'old_sizes':sizes})
        loads[shard] += work
    return bins,loads


def roster(pairs):
    last_row = {}
    for n,k in pairs:
        last_row[k] = max(n+1,last_row.get(k,0))
    return {
        'pairs':len(pairs),
        'windows':sum((n-2)//2 for n,k in pairs),
        'odd_centers':sum(n%2 for n,k in pairs),
        'strict_signs':sum(sign_count(n) for n,k in pairs),
        'full_horner_slots':sum(horner_slots(n) for n,k in pairs),
        'required_old_and_successor_rows':len({(m,k) for n,k in pairs for m in (n,n+1)}),
        'cutoffs':len(last_row),
        'authenticated_rows_with_bootstrap':sum(last-k+1 for k,last in last_row.items()),
        'nonpadded_coefficient_entries':sum(sum(m-1 for m in range(k,last+1)) for k,last in last_row.items()),
        'padded_step_entries':sum((last-k)*(last-1) for k,last in last_row.items()),
        'last_row_by_cutoff':dict(sorted(last_row.items())),
    }


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--covered-two-cycle-from',type=int,choices=(144,192),
        help='use only after the named end-to-end band is accepted')
    parser.add_argument('--shards',type=int,default=192)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.shards <= 0:
        parser.error('expected a positive shard count')
    pairs = list(target_pairs(args.covered_two_cycle_from))
    summary=roster(pairs)
    bins,loads=plan(pairs,args.shards)
    encoded=(''.join(f'{k},{n}\n' for n,k in pairs)).encode('ascii')
    summary['roster_sha256']=sha256(encoded).hexdigest()
    flattened=[(n,c['cutoff']) for b in bins for c in b for n in c['old_sizes']]
    if sorted(flattened) != sorted(pairs):
        raise ValueError("shards do not exactly cover the selected roster")
    if args.output:
        args.output.mkdir(parents=True,exist_ok=True)
        (args.output/'pairs.csv').write_bytes(encoded)
        (args.output/'lanes.json').write_text(json.dumps(bins,indent=2)+'\n')
        (args.output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    scalar={k:v for k,v in summary.items() if k!='last_row_by_cutoff'}
    print(json.dumps(scalar,indent=2))
    print(f'{len(loads)} shards, {min(loads):,}–{max(loads):,} weighted full Horner positions per shard')
    actual=[sum(horner_slots(n) for chunk in b for n in chunk['old_sizes']) for b in bins]
    signs=[sum(sign_count(n) for chunk in b for n in chunk['old_sizes']) for b in bins]
    print(f'{min(actual):,}–{max(actual):,} full positions and {min(signs):,}–{max(signs):,} signs per shard')
