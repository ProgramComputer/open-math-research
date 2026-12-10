import json
for p in (43,67,101,127):
    sq={i*i%p for i in range(p)}
    rows=json.load(open(str(p)+'.json'))
    for a,b,size,pairs,count,energy in rows:
        xs=[i for i in range(1,p) if i*i<=p and (i**3+a*i+b)%p in sq]
        hits=set()
        for j,u in enumerate(xs):
            for v in xs[:j]:
                for z in range(p):
                    h=(u+v+z)%p
                    k=(b+u*v*z)%p
                    if h in sq and k in sq and ((a-u*v-z*(u+v))**2-4*h*k)%p==0:
                        hits.add(z)
        assert sum(1+int((z**3+a*z+b)%p!=0) for z in hits)==count
        assert (count==0)==(len(xs)<2)
    print(p,len(rows),'pass')
