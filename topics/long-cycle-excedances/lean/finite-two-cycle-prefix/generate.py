"""Emit exact finite coefficients and proposed dyadic windows for Lean."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path


def dyad(value, bits, upper):
    scale = 1 << bits
    v, d = value.numerator * scale, value.denominator
    return Fraction((v+d-1)//d if upper else v//d, scale)


def prefixes(cutoff, last, width):
    cycle = [1]
    for m in range(1, cutoff):
        cycle = [(i+1)*(cycle[i] if i<len(cycle) else 0) + ((m-i)*cycle[i-1] if i else 0)
                 for i in range(min(m,width))]
    zero = [0]*width
    cycle += [0]*(width-len(cycle))
    rows = {cutoff: cycle}
    for n in range(cutoff, last):
        p = rows[n]
        lag = rows.get(n+1-cutoff,zero)
        choose = comb(n,cutoff-1) if n+1-cutoff >= cutoff else 0
        row = [1]
        for i in range(1,width):
            insertion = (i+1)*p[i] + (n-i)*p[i-1]
            inserted = sum(cycle[j]*lag[i-1-j] for j in range(i)) if choose else 0
            row.append(insertion+choose*inserted)
        rows[n+1] = row
    return rows


def test(n, row, lo, hi, sign):
    b = max(lo.denominator,hi.denominator).bit_length()-1
    p = lo.numerator * ((1<<b)//lo.denominator)
    q = hi.numerator * ((1<<b)//hi.denominator)
    W = len(row)
    first = (W+1)**n
    if 2*q*(W+2)**n > first << b:
        return False
    v = 0
    for i in range(W-1,-1,-1):
        v = (sign*((-1)**i)*row[i] << (b*(W-i))) + min(p*v,q*v)
    return 2*first*q**W < v


def windows(old,new,n):
    H = isqrt(49*n)//20
    m = 69*(H+1)
    seam = Fraction(1,1<<((100*n+m-1)//m))
    previous = Fraction(0)
    checked = []
    for j in range(H):
        center = Fraction(old[j],old[j+1])
        depth = max(0,center.denominator.bit_length()-center.numerator.bit_length())
        s = (-1)**j
        for precision in range(1,19):
            a = dyad(center * (1-Fraction(1,1<<precision)),depth+precision+6,False)
            b = dyad(center * (1+Fraction(1,1<<precision)),depth+precision+6,True)
            if previous<a<b<seam and test(n,old,a,a,s) and test(n,old,b,b,-s) and test(n+1,new,a,b,-s):
                checked.append((precision,a,b))
                previous = b
                break
        else:
            return H,checked
    return H,checked

def expression(table, first, last, indent="  "):
    if first == last:
        return indent + repr(table[first])
    middle = (first+last+1)//2
    smaller = expression(table, first, middle-1, indent+"  ")
    larger = expression(table, middle, last, indent+"  ")
    return f'{indent}if n < {middle} then\n{smaller}\n{indent}else\n{larger}'


def numerical(k, first, last):
    width = 8
    table = prefixes(k,last+1,width)
    bodies = [f'''import FinitePrefixIntervalArithmetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace FiniteTwoCycleDataK{k}
open OpenMathResearch.LongCycleExcedances.FinitePrefix

def row (n : Nat) : List Nat :=
  if n < {k} then [] else
{expression(table,k,last+1,"    ")}
''']
    for n in range(first,last+1):
        needed, certificate = windows(table[n],table[n+1],n)
        if needed != len(certificate):
            raise ArithmeticError((n,k,needed,len(certificate)))
        data = []
        for _,a,b in certificate:
            bits = max(a.denominator,b.denominator).bit_length()-1
            data.append((a.numerator*((1<<bits)//a.denominator),b.numerator*((1<<bits)//b.denominator),bits))
        rows = ' | '.join(f'{i} => ({a}, {b}, {bits})' for i,(a,b,bits) in enumerate(data))
        bodies.append(f'''def bounds{n} (i : Fin {needed}) : Nat × Nat × Nat :=
  match i.val with | {rows} | _ => (0,0,0)

theorem sign{n} : ∀ i : Fin {needed},
    let (a,b,bits) := bounds{n} i
    intervalOK {n} (row {n}) a a bits (decide (i.val%2=1)) = true ∧
    intervalOK {n} (row {n}) b b bits (!(decide (i.val%2=1))) = true ∧
    intervalOK {n+1} (row {n+1}) a b bits (decide ((i.val+1)%2=1)) = true := by decide +kernel
''')
    bodies.append(f'end FiniteTwoCycleDataK{k}\n')
    return '\n'.join(bodies)


def proof(k, first, last):
    width = 8
    out = [f'''import FinitePrefixExterior
import TwoCycleOriginalDeterminant
import PointedMiddleInterlacing
import ExactInsertionTable
import FiniteTwoCycleDataK{k}

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit.FiniteTwoCycleCutoff{k}
open LongCycles LongCycleFinite
open OpenMathResearch.LongCycleExcedances FinitePrefix FiniteSigns TruncatedRows
open FiniteTwoCycleDataK{k}

private theorem seed_checked : ∀ i : Fin {width},
    exactListRead (row {k}) i.val = compactCycleWeight {k} i.val := by decide +kernel

private theorem recurrence_checked : ∀ m : Fin {last+1-k}, ∀ i : Fin {width},
    exactListRead (row ({k}+m.val+1)) i.val =
      exactListStep {k} ({k}+m.val) (exactListRead (row {k}))
        (row ({k}+m.val)) (row ({k}+m.val+1-{k})) i.val := by decide +kernel

private theorem known_prefix {{n : ℕ}} (hn : n ≤ {last+1}) {{i : ℕ}} (hi : i < {width}) :
    exactListRead (row n) i = originalReducedCount n {k} i := by
  apply exactListTable_reads (width:={width}) (limit:={last+1}) (by decide) row
  · intro m hm j _
    simp [row,hm,exactListRead]
  · exact fun j hj => seed_checked ⟨j,hj⟩
  · intro m hm hM j hj
    have h := recurrence_checked ⟨m-{k},by omega⟩ ⟨j,hj⟩
    have he : {k}+(m-{k})=m := by omega
    simp only [he] at h
    rw [h,exactListStep_eq,exactListStep_eq]
    cases j with
    | zero => rfl
    | succ j =>
      simp only [positiveStep]
      congr 2
      apply Finset.sum_congr rfl
      intro t ht
      rw [seed_checked ⟨t,by have := Finset.mem_range.mp ht; omega⟩]
  · exact hn
  · exact hi

private theorem known_original_prefix {{n : ℕ}} (hn : n ≤ {last+1})
    (hl : (row n).length ≤ {width}) (i : ℕ) (hi : i < (row n).length) :
    (coefficient (row n) i:ℝ) = (canonicalReducedRow n {k}).coeff i := by
  change (exactListRead (row n) i:ℝ) = (canonicalReducedRow n {k}).coeff i
  rw [known_prefix hn (by omega),originalReducedCount_eq]
''']
    for n in range(first,last+1):
        H = isqrt(49*n)//20
        base = 69*(H+1)
        seam = (100*n+base-1)//base
        out.append(f'''theorem original_pair_{n} :
    StrictNegativeInterlacing (enumerator {n} {k}).divX (enumerator {n+1} {k}).divX ({n}-2) ∧
    WeakRealInterlacing (enumerator {n} {k}) (enumerator {n+1} {k}) := by
  apply original_interlacing_from_pointed_middle (by decide : 144≤{n})
    (by decide : 2≤{k}) (by decide : {k}≤{n})
  · intro θ hsin hcos hband
    exact (by norm_num : (0:ℝ)<1/12).trans (two_cycle_original_determinant
      (by decide : 192≤{n}) (by decide : 2≤{k}) (by decide) (by decide) hsin hcos hband)
  · apply exterior_from_prefix_windows (seamBits:={seam}) (by decide : 144≤{n}) (by decide : 2≤{k})
      (finite_two_cycle_front_rank (by decide : 192≤{n}) (by decide) : uniformJoinRank {n} = {H})
      (by decide) (row {n}) (row {n+1})
      (known_original_prefix (n:={n}) (by decide) (by decide))
      (known_original_prefix (n:={n+1}) (by decide) (by decide))
      (fun i => (bounds{n} i).1) (fun i => (bounds{n} i).2.1) (fun i => (bounds{n} i).2.2)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact fun i => (sign{n} i).1
    · exact fun i => (sign{n} i).2.1
    · exact fun i => (sign{n} i).2.2

#print axioms original_pair_{n}
''')
    out.append(f'end RepositoryQuotientAudit.FiniteTwoCycleCutoff{k}\n')
    return '\n'.join(out)

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('cutoff',type=int)
    parser.add_argument('lower',type=int)
    parser.add_argument('upper',type=int)
    parser.add_argument('--output',type=Path,default=Path('.'))
    args = parser.parse_args()
    k, first, last = args.cutoff,args.lower,args.upper
    if not (192 <= first <= last <= 250 and 2*k <= first and last+1 < 3*k):
        parser.error('expected an eligible finite two-cycle range')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/f'FiniteTwoCycleDataK{k}.lean').write_text(numerical(k,first,last))
    (args.output/f'FiniteTwoCycleProofK{k}.lean').write_text(proof(k,first,last))
