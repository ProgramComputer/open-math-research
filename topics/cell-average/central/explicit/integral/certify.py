"""Bound tensor interpolation by central samples and second differences."""
import sys
from panels import setup, factors, prod, np

def assess(m,prev,groupsA,groupsB):
    answer=np.zeros(5)
    for a,h,sl in groupsA:
        for b,l,sc in groupsB:
            if a[-16]<b[15]:
                continue
            w=m[sl,sc]
            core=w[15:-15,15:-15]
            active=a[15:-15,None]+(h+l)>=b[None,15:-15]
            halo=a[:,None]+16*(h+l)>=b[None,:]
            low=np.min(core,initial=0.,where=active)
            x=np.diff(w,2,axis=0)
            y=np.diff(w,2,axis=1)
            z=np.diff(x,2,axis=1)
            def top(q,i,j):
                return np.max(abs(q),initial=0.,where=halo[i:len(a)-i,j:len(b)-j])
            dw=0.
            if len(prev)==2:
                dw=top(w-2*prev[-1][sl,sc]+prev[-2][sl,sc],0,0)
            answer=np.maximum(answer,[-low,top(x,1,0),top(y,0,1),top(z,1,1),dw])
    return answer

def loss(v):
    a,b,c,d,e=v
    return a+.35*(b+c)+(.35**2)*d+1.4*e

def verify():
    assert __debug__ and np.finfo(np.float64).nmant==52
    weights=range(-8*54-15,8*27+16)
    A,B,x,y,h,l=setup()
    for mode in [False,True]:
        prev=[];worst=np.zeros(5)
        for k in weights:
            m=prod(factors(k,mode,A,B,h,l))
            assert np.isfinite(m).all() and abs(m).max()<100
            cost=assess(m,prev,x,y)
            worst=np.maximum(worst,cost)
            print(int(mode),k,*("%.7g"%v for v in cost), "%.7g"%loss(worst),flush=True)
            prev=prev[-1:]+[m]
        assert loss(worst)<.15
        print("Worst",int(mode),*worst,loss(worst),flush=True)

if __name__=="__main__":
    verify()
