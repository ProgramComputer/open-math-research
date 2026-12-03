"""Stable Lean ports for former open-private commands and changed mathlib names."""
from pathlib import Path
import re

PRIVATE = re.compile(r'^open private ([\w \n]+?)\s+from ([\w.]+)( in)?[ \t]*$',re.M)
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
                'DiscreteOddTail','ReflectedLogTail','PrincipalFactor','NormalizedColorBounds','BinCostTail'):
            sources[p]=raw.decode()
    for p,s in list(sources.items()):
        for names,mod,local in PRIVATE.findall(s):
            path=wd/(mod.replace('.','/')+'.lean')
            if path not in sources:sources[path]=path.read_text()
    promoted={}
    for p,s in sources.items():
        for names,mod,local in PRIVATE.findall(s):
            path=wd/(mod.replace('.','/')+'.lean')
            for name in names.split():
                m=re.search(r'private (?:noncomputable )?(?:lemma|theorem|def|abbrev) '+name+r'\b',sources[path])
                assert m,(name,path)
                ns=re.findall(r'^namespace (\S+)',sources[path][:m.start()],re.M)[-1]
                promoted[mod,name]=ns
    for p,s in sources.items():
        name='.'.join(p.relative_to(wd).with_suffix('').parts)
        for mod,ident in promoted:
            if name==mod:
                s=re.sub(r'private ((?:noncomputable )?(?:lemma|theorem|def|abbrev) '+ident+r'\b)',r'\1',s)
        if name=='RepositoryWideResidues' or 'from RepositoryWideResidues' in s:
            s=re.sub(r'\bverticalArgument_odd_pole\b','wide_verticalArgument_odd_pole',s)
        def opened(m):
            names,mod,local=m.groups()
            names=names.split()
            scope=promoted[mod,names[0].removeprefix('wide_')]
            return f"open {scope} ({' '.join(names)})"+(local or '')
        s=PRIVATE.sub(opened,s)
        for before,after in NAMES.items():s=s.replace(before,after)
        if p.stem in ('FourierCircleContrast','FourierResolventDerivative','WideDensity','BernsteinProbability',
                'DiscreteOddTail','ReflectedLogTail','PrincipalFactor','NormalizedColorBounds','BinCostTail'):
            s=re.sub(r'(?m)^(?=noncomputable section|namespace )','set_option maxHeartbeats 2000000\nset_option maxRecDepth 6000\n',s,count=1)
        if p.stem=='NormalizedColorBounds':
            s='import Mathlib.Data.Rat.Cast.Lemmas\n'+s
        if p.stem=='BinCostTail':
            s=s.replace('apply prod_le_prod\n','apply Finset.prod_le_prod₀\n')
        p.write_text(s)
