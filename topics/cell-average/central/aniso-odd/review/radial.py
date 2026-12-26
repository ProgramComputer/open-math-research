"""Diagnostic replay with system Bessel functions and a different quadrature."""
from ctypes import CDLL, c_double
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import generate, safe  # Weight intervals and their constants only.


def bessel(name):
    fn = getattr(CDLL(None), name)
    fn.argtypes = [c_double]
    fn.restype = c_double
    return np.vectorize(fn, otypes=[float])


j0, j1, y0, y1 = map(bessel, ('j0','j1','y0','y1'))


def wave(x):
    return np.pi*x*(y1(2*x)+1j*j1(2*x))


def half(x):
    return np.pi*x**2*(y0(2*x)+1j*j0(2*x))


def H(x, r):
    return r*wave(x)+(1-r)*half(x)


def quadrature(x, panels=64, order=16):
    # h = sin^2(theta), l = cos^2(theta). Halve the outermost panels
    # three more times to resolve the narrow layers at weights close to 1.
    ends = np.array([.125, .25, .5])/panels
    mesh = np.sort(np.r_[np.linspace(0,1,panels+1),ends,1-ends])*np.pi/2
    y, w = np.polynomial.legendre.leggauss(order)
    halfwidth = np.diff(mesh)[:,None]/2
    th = (mesh[:-1,None]+halfwidth*(1+y)).ravel()
    h, l = np.sin(th)**2, np.cos(th)**2
    weights = (halfwidth*w).ravel()*np.sin(2*th)
    D = wave(x*h)
    E = wave(x*l)
    dE = 2*half(x*l)/l
    # Use the real Wronskian solution and its derivative.
    def profiles(r,s):
        U, V = H(x,r), H(x,s)
        c = V.imag/(np.pi*x*x)
        k = 1-s*l*l
        w0 = V.real*(E.imag/(np.pi*x*x))-c*E.real
        w1 = V.real*(dE.imag/(np.pi*x*x))-c*dE.real
        psi = (w1+2*s*l*w0/k)/k
        L = (dE+2*s*l*E/k)/k
        A = D*(weights/(1-r*h*h))
        return U, V, A, psi, L
    return profiles


def evaluate(rows, cols, x, data):
    U,V,A,Q,L = data
    z = A[rows]
    y = Q[cols].T
    q = L[cols].T
    f = z.imag/(np.pi*x[rows]**2)
    S = z.real@y+1j*(z.imag@y)+U[rows]*(f@q.real+1j*(f@q.imag))
    return U[rows]*V[cols].T, S


def margin(Z, R, direction, cut, mask):
    # Compare bilinear and tensor interpolation using a fixed direction
    # taken at the spatial center and the weight midpoint.
    corner = min(((Z[15+i:-16+i,15+j:-16+j]*direction).real/
                  R[15+i:-16+i,15+j:-16+j])[cut].min()
                 for i in (0,1) for j in (0,1))
    def dif(y):
        return (y[2:]+y[:-2])-2*y[1:-1]
    def top(arr, p, q):
        a = np.s_[p:len(R)-p,q:R.shape[1]-q]
        return (np.abs(arr)/R[a])[mask[a]].max()
    xx = dif(Z)
    m, n, p = top(xx,1,0),top(dif(Z.T).T,0,1),top(dif(xx.T).T,1,1)
    return corner-1.6*(.35*(m+n)+.35**2*p)


def ordering():
    # Solve just the common-value equation, then compare (7) with both
    # orders of the separated integral, including the boundary correction.
    g,w = np.polynomial.legendre.leggauss(24)
    z = (np.arange(64)[:,None]+(g+1)/2)*(np.pi/128)
    h,l = np.sin(z)**2,np.cos(z)**2
    wt = np.sin(2*z)*(w*np.pi/256)
    for a,b in [(2,1.25),(2,1.5),(1.75,4),(3.5,1.75),(5,10)]:
        c = j1(2*a)/a
        t = (c-j0(2*b))/(j1(2*b)/b-j0(2*b))
        assert 0 < t < 1
        J,K = 1-h*h,1-t*l*l
        U = wave(a*h)+J
        fp = 2*l*j0(2*b*l)/K+2*t*l*(l*j1(2*b*l)/b)/K**2
        Up = (2*half(b*l)/l+2*t*l*wave(b*l)/K)/K
        raw = np.sum(wt*(H(b,t)*U*fp+(H(a,1)*h*j1(2*a*h)/a-c*U)*Up)/J)+c-1
        x = np.array([[a],[b]])
        gen = quadrature(x)
        assert abs(raw-evaluate([0],[1],x,gen(1,t))[1][0,0]) < 1.e-10
        assert abs(raw-evaluate([1],[0],x,gen(t,1))[1][0,0]) < 1.e-6
    print('PASS five exchanges')


def replay():
    grid = [np.arange(49,n+80,dtype=float)/(64>>j)
            for j,n in enumerate((64,64,64,1984))]
    x = np.unique(np.hstack(grid))[:,None]
    idx = [np.searchsorted(x[:,0],arr) for arr in grid]
    sample = np.searchsorted(x[:,0],[.765625,1,1.75,3,6.125,8,32,110,160,256,257.875])
    profiles = quadrature(x)
    finer = quadrature(x[sample],96,20)
    anchors = generate()
    lowest, delta = 10.,0.
    for flip in (False, True):
        def order(t):
            return (t,1) if flip else (1,t)
        for i,t in enumerate(anchors):
            r,s = order(t)
            data = profiles(r,s)
            z = evaluate(sample,sample,x,data)[1]
            alt = evaluate(slice(None),slice(None),x[sample],finer(r,s))[1]
            R = np.sqrt(x[sample])*(r+(1-r)*x[sample])
            T = np.sqrt(x[sample])*(s+(1-s)*x[sample])
            delta = max(delta, np.max(np.abs(z-alt)/(R*T.T)))
            intervals = [(max(a,t),order((a+t)/2))
                         for a in anchors[max(0,i-1):i+2] if a != t]
            for p,rows in enumerate(idx):
                a = x[rows]
                da = a[1]-a[0]
                ca = a[15:-16]+da/2
                for cols in idx[:p+1]:
                    b = x[cols].T
                    db = b[0,1]-b[0,0]
                    cb = b[:,15:-16]+db/2
                    cut = ca+da/2 >= cb-db/2
                    mask = a+16*(da+db)>=b
                    base = np.sqrt(a*b)*(r+(1-r)*a)*(s+(1-s)*b)
                    F,S = evaluate(rows,cols,x,data)
                    for v,(u,w) in intervals:
                        D = H(ca,u)*H(cb,w)
                        direction = D.conjugate()/np.abs(D)
                        for Z in (F,safe(v)*F+t*S):
                            m = margin(Z,base,direction,cut,mask)
                            assert m > .2
                            lowest = min(lowest,m)
            if not i%5:
                print('flip',flip,'index',i,'min',lowest,'change',delta,flush=True)
    assert delta < 1.e-4
    print('PASS',len(x),'radii, minimum',lowest,'refinement change',delta)


if __name__ == '__main__':
    assert __debug__
    ordering()
    replay()
