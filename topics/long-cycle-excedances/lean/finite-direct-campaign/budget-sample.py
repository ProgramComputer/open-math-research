"""Emit the named whole-row and active-block kernel timing samples."""

from argparse import ArgumentParser
from bisect import bisect_left
from gzip import open as gzip_open
import json
from pathlib import Path
from runpy import run_path

SOURCE = Path(__file__).resolve().parent.parent.parent / 'finite-prefix/dyadic-windows/generate.py'
SIZES = (180, 200, 225, 250)


def exact_slice(row, numerator, bits, sign):
    degree = len(row)-1
    terms = [(c*numerator**i) << (bits*(degree-i)) for i,c in enumerate(row)]
    prefix = [0]
    for i, term in enumerate(terms):
        prefix.append(prefix[-1]+(-1)**i*term)
    goal = sign*prefix[-1]
    if goal <= 0:
        raise ValueError('expected a strict sign')
    peak = max(range(len(terms)), key=terms.__getitem__)
    head = [sign*prefix[a] + (terms[a-1] if a and sign*(-1)**(a-1)<0 else 0)
            for a in range(peak+2)]
    tail = [sign*(prefix[-1]-prefix[b]) + (terms[b] if b<=degree and sign*(-1)**b<0 else 0)
            for b in range(peak,degree+2)]
    increasing_tail = [-x for x in tail]
    best = (degree+1,0,degree+1)
    for a,h in enumerate(head):
        if h >= goal:
            break
        low = max(peak,a+1)
        b = peak+bisect_left(increasing_tail,h-goal+1,lo=low-peak)
        if b <= degree+1 and b-a < best[0]:
            best = (b-a,a,b)
    _,a,b = best
    if a and sign*(-1)**(a-1)<0:
        a -= 1
    if b < len(row) and sign*(-1)**b<0:
        b += 1
    return a,b


def emit(archive, destination):
    points = []
    with gzip_open(archive,'rt') as source:
        for line in source:
            n,i,a,ae,b,be = json.loads(line)
            if n in SIZES and i%8 == 0:
                sign = (-1)**i
                points.extend([(n,a,ae,sign),(n,b,be,-sign),(n+1,a,ae,-sign),(n+1,b,be,-sign)])
    if len(points) != 220:
        raise ValueError(f'expected the full cutoff-13 timing sample, got {len(points)} signs')
    generated = run_path(str(SOURCE))['insertion_rows'](13,251)
    rows = {n:list(map(int,generated[n])) for n,*_ in points}
    header = ['import ActiveSignArithmetic\n\nset_option maxRecDepth 24000\nset_option maxHeartbeats 0\n'
              'open OpenMathResearch.LongCycleExcedances.FiniteSigns\n']
    for n,row in sorted(rows.items()):
        header.append(f'private def row{n} : List Nat := {row}')
        header.append(f'private theorem shape{n} : rowShapeOK row{n}=true := by decide +kernel')
    prefix = '\n'.join(header)
    destination.mkdir(parents=True,exist_ok=True)
    for mode in ('Full','Active'):
        checks = []
        slots = 0
        for n,numerator,bits,sign in points:
            row = rows[n]
            first,stop = (0,len(row)) if mode=='Full' else exact_slice(row,numerator,bits,sign)
            negative = 'true' if sign<0 else 'false'
            checks.append(f'  activeSignOK {negative} row{n} {numerator} {bits} {first} {stop}')
            slots += stop-first
        name = f'direct{mode}Budget'
        checks = ',\n'.join(checks)
        proof = f'\ntheorem {name} : ([\n{checks}\n].all id) = true := by decide +kernel\n#print axioms {name}\n'
        (destination / f'FiniteDirect{mode}Budget.lean').write_text(prefix+proof)
        print(f'{mode} {len(points)} signs {slots} coefficient positions')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('destination',type=Path)
    args=parser.parse_args()
    emit(args.archive,args.destination)
