"""Stable Lean ports for former open-private commands and changed mathlib names."""
import re

NAMES = {
    "PowerSeries.derivative ℝ": "(PowerSeries.derivative (R := ℝ))",
    "derivative ℝ": "(PowerSeries.derivative (R := ℝ))",
    "prod_le_prod ": "Finset.prod_le_prod₀ ",
    "continuousOn_finset_sum": "continuousOn_finsetSum",
    "continuous_finset_sum": "continuous_finsetSum",
    "tendsto_finset_sum": "tendsto_finsetSum",
    "intervalIntegral.integral_finset_sum": "intervalIntegral.integral_finsetSum",
}

def apply(wd):
    sources={}
    for p in wd.rglob('*.lean'):
        raw=p.read_bytes()
        if any(key.encode() in raw for key in NAMES) or b'open private ' in raw or p.stem in (
                'FourierCircleContrast','FourierResolventDerivative','WideDensity','BernsteinProbability',
                'DiscreteOddTail','ReflectedLogTail','PrincipalFactor','NormalizedColorBounds','BinCostTail','RationalAmplitudeSelection'):
            sources[p]=raw.decode()
    for p,s in sources.items():
        if 'open private ' in s and 'import Batteries.Tactic.OpenPrivate' not in s:
            s='import Batteries.Tactic.OpenPrivate\n'+s
        for before,after in NAMES.items():s=s.replace(before,after)
        if p.stem in ('FourierCircleContrast','FourierResolventDerivative','WideDensity','BernsteinProbability',
                'DiscreteOddTail','ReflectedLogTail','PrincipalFactor','NormalizedColorBounds','BinCostTail','RationalAmplitudeSelection'):
            s=re.sub(r'(?m)^(?=noncomputable section|namespace )','set_option maxHeartbeats 2000000\nset_option maxRecDepth 6000\n',s,count=1)
        if p.stem=='NormalizedColorBounds':
            s='import Mathlib.Data.Rat.Cast.Lemmas\n'+s
        if p.stem=='BinCostTail':
            s=s.replace('apply prod_le_prod\n','apply Finset.prod_le_prod₀\n')
        p.write_text(s)

    # Use an explicit equality of sizes so the kernel need not unfold the
    # successor polynomial when comparing the two coefficient statements.
    count=0
    def phase(m):
        n=int(m[1])
        x=f'(window{n} i)'
        return (f'    exact phase_window_at_successor (n:={n}) (m:={n+1}) (k:={m[2]}) (i:=i)\n'
                f'      (a:={x}.lower) (b:={x}.upper) (bits:={x}.bits) (hm := rfl) (hk := by decide)\n'
                f'      ((row {n}).take {x}.width) ((row {n+1}).take {x}.width) hord hp hq')
    for p in wd.glob('FiniteOccupationCutoff[0-9]*.lean'):
        s,c=re.subn(r'    exact original_phase_window_of_prefix_signs \(n:=(\d+)\) \(k:=(\d+)\) \(i:=i\) \(by decide\) _ _ hord hp hq',phase,p.read_text())
        count+=c
        p.write_text(s)
    assert count==10176,count
