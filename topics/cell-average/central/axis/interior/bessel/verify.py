from grid import arrays, compute, np
from cardinal import card
from grid import getfunc

def certify(A,B,h,k,F,S):
    # A and B arrays are parameter grids with the fifteen extra nodes at both ends.
    rows=(A[:,None]-B[None,:])
    mask=(rows>=-16*(h+k))
    cuts=(rows[15:-15,15:-15]>=-max(h,k))
    root=np.sqrt(A[:,None]*B[None,:])
    lower=[]
    for d in [0,2.8]:
        Z=F+d*S
        def top(X,i,j):
            region=(slice(i,len(A)-i),slice(j,len(B)-j))
            return np.max((abs(X)/root[region])[mask[region]])
        Du=np.diff(Z,n=2,axis=0)
        M=top(Du,1,0)
        N=top(np.diff(Z,n=2,axis=1),0,1)
        R=top(np.diff(Du,n=2,axis=1),1,1)
        del Du
        Q=Z[15:-15,15:-15]
        P=F[15:-15,15:-15]
        C=Q*P.conjugate()/(abs(P)*root[15:-15,15:-15])
        proj=np.min((.965*C.real-.26*abs(C.imag))[cuts])
        correction=1.25*(.35*(M+N)+.35**2*R)
        lower.append([float(q) for q in (proj,correction,proj-correction,M,N,R)])
    return np.array(lower)

def run():
    assert np.finfo(np.float64).nmant==52
    A,B,_=card(16)
    assert A<2 and 100*B<35
    cells=[];units=[]
    top=0
    for l,r,h in [(1,2,1/64),(2,4,1/32),(4,8,1/16),(8,256,1/8)]:
        t=np.arange(l-15*h,r+16*h,h)
        cells.append(t)
        units.append((h,slice(top,top+len(t))))
        top+=len(t)
    t,X=arrays()
    fn=getfunc()
    F,S=compute(np.concatenate(cells),t,X,fn)
    for i,(h,I) in enumerate(units):
        for j,(k,J) in enumerate(units[:i+1]):
            val=certify(cells[i],cells[j],h,k,F[I,J],S[I,J])
            assert min(val[:,2])>1.7
            print(i,j,np.round(val[1],5),np.round(val[:,2],4),flush=True)
if __name__=='__main__':run()
