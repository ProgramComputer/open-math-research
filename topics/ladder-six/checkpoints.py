"""Reconstruct the kernel-checkable certificate and compare every byte."""
from pathlib import Path

base = Path(__file__).resolve().parent / 'lean'
states = [(a,b) for a in range(7) for b in range(7)] + [(k,) for k in range(7)]
zero = (0,0,0)
def add(a, b):
    return tuple(distinct+common for distinct,common in zip(a,b))
def scale(a):
    return tuple(5*x for x in a)
def timesX(a):
    v,y,z=a
    return (-33*v,5*v-33*y,10*y-33*z)
def finish(u):
    e = sum(x>0 for x in u) if len(u)==2 else 1
    return [(25,0,0),(-165,25,0),(1089,-330,50)][e]
def cached(f):
    return {u:f(u) for u in states}
def bridge(t):
    return cached(lambda u: add(t[u],t.get((sum(u)+1,),zero)))
def move(t):
    def f(u):
        if len(u)==2:
            a,b=u
            return add((timesX if a else scale)(t[(0,b)]),scale(t.get((a+1,b),zero)))
        k,=u
        return add(scale(t[(0,k)]),scale(t.get((k+1,),zero)))
    return cached(f)
def flip(t):
    return cached(lambda u: t[u[::-1]])
t=cached(finish)
step, last, mode = 4, 88, 'decide +kernel'
s = """import SixCalc

/-!
Exact checkpoints for the integer-jet recurrence, starting from `initial`.
Each checkpoint lists the 56 states in the order specified by `state`.
Lean checks four applications of `advance` between adjacent checkpoints
and then checks the final Laguerre expression, all by kernel reduction.
-/

namespace Six""".splitlines() + ['set_option maxHeartbeats 0','set_option maxRecDepth 200000']
for n in range(1,last+1):
    t = move(flip(move(flip(bridge(t)))))
    if n % step == 0 or n == last:
        previous = max(0, (n-1) // step * step)
        s += [f'def row{n} : Table := [']
        for u in states:
            a,b,c=t[u]
            s += [f'  ({a},{b},{c})'+(']' if u == states[-1] else ',')]
        previous_table = f'row{previous}' if previous else 'initial'
        term = previous_table
        for k in range(n-previous):
            term=f'advance ({term})'
        s += [f'theorem row{n}_advance : row{n} = {term} := by {mode}']
        s += [f'theorem row{n}_correct : row{n} = table {n} := by',
              f'  rw [row{n}_advance'+(f', row{previous}_correct]' if previous else ']'),
              f'  rfl']
if last == 88:
    s += ['theorem lag_explicit : lag (jbridge 6 (fetch row88) (.split 0 0)) < 0 := by decide +kernel',
          'theorem negative :',
          '    let p := output 6 89',
          '    (p.derivative.eval (-33/5))^2 - p.eval (-33/5) * p.derivative.derivative.eval (-33/5) < 0 :=',
          '  negative_of_jet 6 88 (lag_of_table _ row88_correct lag_explicit)',
          '#print axioms negative']
s += ['end Six']
if (base / 'SixCalcRows.lean').read_bytes() != ('\n'.join(s) + '\n').encode():
    raise ValueError("Generated certificate differs from SixCalcRows.lean")
print("All 22 checkpoint tables and the final theorem match.")
