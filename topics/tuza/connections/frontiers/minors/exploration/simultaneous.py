from states import *
def extra(s,p,c,ls,free):
    for i in ls:
        if i.bit_count()<=3:
            s.add(Or(*[(i^j).bit_count()+c[k][j]<2*p[k][i] for k in range(2) for j in free if i&j==j]))
for k in (7,13,15,45,31,63):
    for d in range(1,(k.bit_count()-1)//2+1):
        solve(k,d,extra=extra,show=True)
