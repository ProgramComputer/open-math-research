"""Optional cross-checks. These numerical comparisons are not used in the proof."""
from grid import arrays, compute, getfunc
import numpy as np
import mpmath as mp

def radial_wave(x):
    # Compute by Bessel functions with mpmath's default physical normalization.
    x=mp.mpf(x)
    return mp.pi*x*(mp.bessely(1,2*x)+1j*mp.besselj(1,2*x))
def radial_derivative(x):
    x=mp.mpf(x)
    return 2*mp.pi*x*(mp.bessely(0,2*x)+1j*mp.besselj(0,2*x))
def direct(a,b):
    A=radial_wave(a);B=radial_wave(b)
    def val(h):
        t=1-h
        X=radial_wave(a*h)
        Y=radial_wave(b*t)
        L=1-t*t
        R=(b*radial_derivative(b*t)+2*t*Y/L)/L
        return (X*mp.im(R*B.conjugate())/(mp.pi*b*b)+A*mp.im(X)/(mp.pi*a*a)*R)/(1-h*h)
    # Trim the singular endpoints well beyond the requested agreement.
    return mp.quadgl(val,[mp.mpf('1e-12'),.25,.75,1-mp.mpf('1e-12')],maxdegree=6)
if __name__=='__main__':
    mp.mp.dps=24
    grid=[1.,1.875,3.125,8.0625,16.0,29.25,110.5,257.]
    T,X=arrays()
    F,S=compute(grid,T,X,getfunc())
    for k,x in enumerate(grid):
        assert abs(radial_wave(x)**2-F[k,k])<1e-10
    for i,j in [(1,0),(2,1)]:
        a,b=grid[i],grid[j]
        print(a,b,complex(direct(a,b)),S[i,j])
