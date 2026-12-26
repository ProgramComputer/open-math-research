"""Write a version with scalar dot products, using the same enclosure code."""
from pathlib import Path

src = Path('even.cpp').read_text().replace('#include <Accelerate/Accelerate.h>', '')
a = src.index('        cblas_dgemm(')
b = src.index(');', a) + 2
print(src[:a] + """        for(int j0=0;j0<q;j0+=128)for(int i=0;i<p;i++){
            for(int l=0;l<k;l++){
                double a=x[l*p+i];
                for(int j=j0;j<min(q,j0+128);j++)out[i*q+j]+=a*y[l*q+j];
            }
        }""" + src[b:])
