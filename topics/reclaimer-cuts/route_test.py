from collections import Counter
from itertools import product

# Work in ticks of length 1/s throughout for integral s. For s=n/q, time
# ticks are 1/n, travel takes q per unit, service n per unit.
def allpads(L,lo=0):
 yield ()
 for l in range(lo,L):
    for r in range(l+1,L+1):
        for pad in allpads(L, r):
            yield ((l,r),)+pad

def verify(L,n,q,i,j,first,second):
 p=n-q
 a0,a1=tuple((l,r,0) for l,r in first),tuple((l,r,1) for l,r in second)
 l0,r0=a0[:i],a0[i:]
 l1,r1=a1[:j],a1[j:]
 U=max([0]+[r for l,r,k in l0+l1])
 V=min([L]+[l for l,r,k in r0+r1])
 d=U-V
 if d>0 and (not l0 or l0[-1][1]!=U):
    l0,l1=l1,l0
    r0,r1=r1,r0
 def charge(jobs):
    return p*sum(r-l for l,r,k in jobs)
 A,B,C,D=map(charge,[l0,r1,l1,r0])
 F,G=2*q*U+A+C,2*q*(L-V)+B+D
 X=q*L+(n+q)*d
 N=q*(L+2*d)
 b=charge([job for job in r1 if job[1]<=U])
 class Path:
  def __init__(self,side):
    self.side=side; self.home=L*side; self.moves=[(0,self.home)]; self.jobs=set()
  def go(self,x,job=None):
    t,y=self.moves[-1]
    assert 0<=x<=L
    if job is not None:
        assert job not in self.jobs and (min(x,y),max(x,y))==job[:2] and x!=y
        self.jobs.add(job)
    if x!=y:self.moves.append((t+abs(x-y)*(q if job is None else n),x))
  def serve(self,jobs,outward=True):
    for job in (jobs if outward else reversed(jobs)):
        l,r,k=job
        self.go(l if outward else r)
        self.go(r if outward else l,job)
  def finish(self):
    self.go(self.home)
    assert self.jobs==set(r0+r1 if self.side else l0+l1)
    self.duration=self.moves[-1][0]
  def at(self,t):
    if t<=0: return self.home
    for (u,x),(v,y) in zip(self.moves,self.moves[1:]):
        if t<=v:
            return (x*(v-u)+(y-x)*(t-u),v-u)
    return self.home
 def check(left,right,ldelay,rdelay,score,cat):
    assert min(ldelay,rdelay)>=0
    assert max(left.duration+ldelay,right.duration+rdelay)==score
    for t in set([0]+[t+ldelay for t,x in left.moves]+[t+rdelay for t,x in right.moves]):
        x=left.at(t-ldelay)
        y=right.at(t-rdelay)
        xx,xy=(x,1) if isinstance(x,int) else x
        yx,yy=(y,1) if isinstance(y,int) else y
        assert xx*yy<=yx*xy, (L,n,q,i,j,first,second,cat,t,left.moves,right.moves)
    counts[cat]+=1
 left=Path(0); left.serve(l0); left.go(U);left.serve(l1,False);left.finish()
 right=Path(1);right.serve(r0,False);right.go(V);right.serve(r1);right.finish()
 assert left.duration==F and right.duration==G
 if d<=0: return check(left,right,0,0,max(F,G),'separated')
 check(left,right,0,max(0,q*U+A-q*(L-U)-D),max(F,G,N+A+B),'delay right')
 right2=Path(1)
 right2.serve([job for job in r1 if job[1]>U],False)
 right2.go(V);right2.serve([job for job in r1 if job[1]<=U]); right2.serve(r0)
 right2.finish()
 assert right2.duration==G
 a=l0[-1][0]
 E=A-p*(U-a)
 left2=Path(0)
 left2.serve(l1);left2.serve([l0[-1]]); left2.serve(l0[:-1],False)
 left2.finish()
 choices=[('ordinary',left,F,C),('Q first',left2,F+2*q*max(0,V-a),E)]
 if V<a:
    more=Path(0)
    components=[]
    for job in sorted(l0[:-1]+l1):
        if not components or max(r for l,r,k in components[-1])<job[0]:components.append([])
        components[-1].append(job)
    for comp in components:
        more.go(comp[0][0])
        more.serve([job for job in comp if job in l1]); more.go(comp[0][0])
        more.serve([job for job in comp if job in l0]); more.go(max(job[1] for job in comp))
    more.serve([l0[-1]]);more.finish()
    S=sum(r-l for l,r,k in l0[:-1]+l1)
    choices.append(('component',more,F+2*q*S,0))
 for name,route,fbar,K in choices:
    assert route.duration<=fbar
    for role,rother,J in [('P',right,D),('split Q',right2,B-b)]:
        score=max(fbar,G,X+K+J)
        check(route,rother,score-route.duration,0,score,name+'/'+role)

counts=Counter()
cases=0
for L in range(1,6):
    pads=list(allpads(L))
    for first,second in product(pads,repeat=2):
        for i,j in product(range(len(first)+1),range(len(second)+1)):
            for n,q in [(1,1),(3,2),(2,1),(7,1)]:
                verify(L,n,q,i,j,first,second)
                cases+=1
    print('through L =',L,cases,counts,sum(counts.values()),flush=True)
