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
