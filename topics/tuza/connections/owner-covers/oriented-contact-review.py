"""Two-demand contact classification after both source choices are free."""
from collections import Counter
from itertools import product

assert __debug__


def layouts(root):
    # At one root two requested edges can occur in one or two units.
    # Unpacked edges can be represented by extra units receiving no contact.
    for sizes in ((4,),(5,),(4,4),(4,5),(5,4),(5,5)):
        # Each demand has a distinct bit. A single conflict at a K4
        # can oppose either of its requests, but at most one.
        yield [(root,i,size,3 if len(sizes)==1 else 1<<i)
               for i,size in enumerate(sizes)]


def sources(layout):
    contacts=[]
    for unit in layout:
        if unit[2]==4:
            contacts.extend((unit,b) for b in [1,2] if unit[3]&b)
        else:
            contacts.append((unit,0))
    # A source with no effect in either option cannot block both demands.
    # Keep it anyway. For a K4 each effective contact is either mandatory
    # or avoidable. For a K5 the two choices use complementary unused edges.
    for size in (4,5):
        yield size,(None,None)
        for c in contacts:
            yield size,(None,c)
            if size==4:
                yield size,(c,c)
            else:
                for d in contacts:
                    if c[0][0] < d[0][0]:
                        yield size,(c,d)


def blocked(a,b):
    if a and b and a[0]==b[0]:
        assert a[0][2]==5
        # Permit the maximum possible obstruction in the common K5.
        return a[0][3]
    return (a[1] if a else 0) | (b[1] if b else 0)


def test():
    totals=Counter()
    attempts=0
    for left,right in product(layouts(0),layouts(1)):
        for (s,a),(t,b) in product(sources(left+right),repeat=2):
            # Disjoint sources cannot both meet a given K4.
            if any(i and j and i[0]==j[0] and i[0][2]==4 for i,j in product(a,b)):
                continue
            attempts+=1
            if any(blocked(i,j)!=3 for i,j in product(a,b)):
                continue
            if s==t==4 and a[0][0]==b[0][0]:
                assert a[0]==a[1] and b[0]==b[1] and a[0][0][2]==5
                totals['common K5']+=1
                continue
            for typ,options in ((s,a),(t,b)):
                i,j=options
                assert i and j and i[1] and i[1]==j[1]
                assert (i==j) if typ==4 else (i[0][0]!=j[0][0])
            assert a[0][1]!=b[0][1]
            totals['double contact' if 5 in (s,t) else 'separate K4']+=1
    print("abstract contact patterns",attempts,dict(totals))


if __name__=='__main__':
    test()
