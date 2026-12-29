"""Undiscounted tandem with setup delays. No setup fees.
Run with Python 3.9 or later, standard library, assertions enabled.
"""
from functools import cache
names="ACBD"
services=(3,3,2,2)
setup=(2,1,4,2)
rates=(2,3,1,5)
start=(3,1,1,0)


def moves(s,last):
    for j,k in enumerate(s):
        if k:
            time=services[j]+(0 if j==last else setup[j])
            charge=time*sum(x*y for x,y in zip(s,rates))
            t=tuple(y-(j==i)+(j+1==i) for i,y in enumerate(s))
            yield j,charge,t


@cache
def solve(s,last):
    if not any(s):
        return ((0,""),),1
    opts=[]
    count=0
    for j,p,t in moves(s,last):
        paths,k=solve(t,j)
        count+=k
        for v,w in paths:
            opts.append((v+p,names[j]+w))
    return tuple(sorted(opts)[:2]),count


if __name__=='__main__':
    s,last=start,None
    paths,total=solve(start,None)
    assert total == 583440
    assert paths == ((447,'CBBDDAACCACBDBDBD'), (448,'CBBDDAACCBDACBDBD'))
    print(total,paths,solve.cache_info())
    for letter in paths[0][1]:
        opts={names[j]:p+solve(t,j)[0][0][0] for j,p,t in moves(s,last)}
        print(s,names[last] if last is not None else "-",opts,letter)
        last,_,s=next((j,p,t) for j,p,t in moves(s,last) if names[j]==letter)
