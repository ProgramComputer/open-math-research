"""Exact finite part of the side estimate, Python 3.10+."""
from fractions import Fraction

def upper(m):
    z=m*(2*m+1)
    return sum(Fraction((4*i-1)*z*(m-i+1)*(2*(m-i)+1),
                        (z-i*(2*i+1))*(z-(i-1)*(2*i-1))*
                        (z-(m-i+1)*(2*(m-i)+1)))
               for i in range(1,m))

if __name__ == '__main__':
    u,m=max((upper(i),i) for i in range(1,100))
    if not 4*u<3:
        raise SystemExit('side estimate failed')
    print(f'PASS 1..99, max at m={m}: {u} < 3/4')
