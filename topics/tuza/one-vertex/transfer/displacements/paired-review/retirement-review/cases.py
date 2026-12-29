from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
for folder in (root/'paired-review',root/'paired-review'/'joint-review',root/'paired-review'/'packed-review',root):
    sys.path.append(str(folder))
import audit
from audit import add, parse, triangles, rank, pairs, side
A=('anA apB unC upD','AB CD','AC BD','')
Y=('aeR asS esT azP arT','RS RP','RL SM PQ','sM zQ')
V=('dsK dlO vsE vlF','KO EF','KE OF','')
J=('adU sfU dyW yrX','WX','UW XI','')
base=add(A,Y,V,J)
def ranks(case):
    f,m,x,h,ends,bases,owner=parse(case)
    return len(bases),[rank(triangles(g)) for g in (f,f-m,(f-m)|x)]
import fixtures
from audit import ring,far
from fixtures import provided,test,boundary

starter = (ring[0].replace("b","e"),*ring[1:])
step = ('akU dsU kyW dhV hyX','UV WX','UW VX','')
R={
 "opposite": (add(starter,('abR ahS acT chV bjT','RS TV','RP SQ TU VK','bP')),'abR'),
 "two opposite": (add(starter,('abR ahS acT chV bjT adL afM fhN dgM','RS TV SL MN','RP SQ TU VK LY MZ NO','bP dY')),'abR adL'),
 "dirty": (boundary,'ahS'),
 "displaced": (add(ring,step),'dsU'),
 "target": (add(ring,step,('alK amL','UK KL','KO LP','mP')),'akU amL dsU'),
 "guard": (add(ring,step,('alV','','','')),'akU'),
 "guard and target": (add(ring,step,('alV amL','VL','LP','mP')),'akU amL dsU'),
}
Z=('akR alS klT amP anT','RS RP','RU SV PW','lV')
C=('akR alS klT amP anT gjP gfR koU otL','RS RP UL','RU SV PW LZ','jW')
cycle=tuple(letters.replace("s","n") for letters in ring)
S=('aeR asS esT azP arT dzQ','RS RP','RL SM PQ','sM')
K=('akU dsU kyW blV dtV lyX','UV WX','UW VX','')
Q={
 "no starter": (boundary,''),
 "no private": (add(boundary,("ifR ijP","","","")),''),
 "unlisted center": (add(ring,Z),''),
 "both listed": (add(ring,C,('','','','lV')),''),
 "unlisted leaf": (add(ring,C),''),
 "prior step": (add(cycle,K,S),''),
 "stale": (add(cycle,K,S,('','','','sQ')),''),
 "external": (add(ring,far,('acU cdV dsU afV adW','UV AW','WX','dX')),''),
}
MIX={
 "waiting leaf": (provided['promote'],'bfT'),
 "waiting center": (provided['promote'],'fsK'),
 "paired waits": (test['two wait'],'bfT'),
 "joint promotion": (test['plus ordinary'],'mfG'),
 "wait prescribed": (base,'asS'),
 "wait turns stale": (base,''),
 "wait active": ((*base[:3],"sM"),''),
}
def word(s):
    return ''.join(sorted(s))
def only(seq):
    (v,)=seq
    return v
