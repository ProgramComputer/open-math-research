"""Independent local pressure test for Theorem 7, Python 3.10+.
Triples in the packing are followed by their page tip when relevant.
R,S,T,V are exterior, X,Y,Z are free tips, lowercase letters are heads.
No files or data imported from the candidate proof.
"""
from itertools import combinations, product

def edge(a,b):
    return frozenset([a,b])

def edges(t):
    return set(edge(a,b) for a,b in combinations(t,2))

def check(label, pack, triangle, unused='', apart='', test=lambda m: True):
    pack=pack.split()
    needs=[tuple(x) for x in unused.split()]
    guards=[]
    for p in pack:
        guards.extend(combinations(p,2))
        if len(p)>3:
            needs.extend((h,p[3]) for h in p[:3] if h.islower())
    guards += list(needs) + [tuple(x) for x in apart.split()]
    names=''.join(dict.fromkeys(''.join(pack)+''.join(unused.split())))
    assert all(x.isalpha() for x in names)
    # Place typed roles first, so free tips can coincide with any of them.
    names=sorted(names,key=lambda v:2 if v in 'XYZ' else 1 if v.isupper() else 0)
    seen=set()
    def visit(i,m):
        # Equal packed triangles must use the same selected page tip.
        ps=[p for p in pack if all(x in m for x in p[:3])]
        old={}
        oldedges=set()
        for p in ps:
            t=frozenset(m[x] for x in p[:3])
            tip=m.get(p[3:])
            if t in old:
                if old[t] is not None and tip is not None and old[t]!=tip:
                    return
                if tip is not None:
                    old[t]=tip
            else:
                if oldedges & edges(t): return
                old[t]=tip
                oldedges |= edges(t)
        spare={edge(m[a],m[b]) for a,b in needs if a in m and b in m}
        if spare & oldedges: return
        if i==len(names):
            if not test(m):return
            row=triangle(m) if callable(triangle) else triangle
            if row is None:return
            sets=[set(m[x] for x in t) for t in row.split()]
            available=oldedges|spare
            newedges=set().union(*(edges(t) for t in sets))
            fail=(len(sets)<=len(old) or len(newedges)!=3*len(sets) or not newedges<=available)
            if fail:
                print('Failure',label,m,pack,row,sets,len(old),len(newedges),newedges-available)
                raise AssertionError
            seen.add(tuple(m.values()))
            return
        q=names[i]
        # Give the next variable any permissible existing value or a fresh value.
        options=[k for a,k in m.items() if q in 'XYZ' or q.islower()==a.islower()]
        options.append(len(set(m.values())))
        for z in sorted(set(options)):
            if any((a==q and m.get(b)==z) or (b==q and m.get(a)==z) for a,b in guards):
                continue
            m[q]=z
            visit(i+1,m)
            del m[q]
    visit(0,{})
    print(label,len(seen))
    assert seen
    return len(seen)

def l8():
    check('8-hh','abfX bcgY','abc afX cgY','ac')
    check('8-hhh','abfX bcgY cahZ','abc afX bgY chZ','','cf')
    check('8-mixed','abRX adfY','adR abX dfY','dR')
    check('8-D','abRX dcRY','adR abX dcY','ad','Xd Ya',lambda m: m['X']!=m['c'] or m['Y']!=m['b'])
    check('8-E','abRX acSY','aRS abX acY','RS','XY')
    check('8-P','abRX dcRY adfZ','adR abX dcY afZ','','XZ',lambda m: m['X']!=m['c'] or m['Y']!=m['b'])
def l9():
    pair='abRc cdRa'
    for u,r in [('a','bc'),('b','ac')]:
        for k in ['E','P']:
            for supplement in (False,True):
                p=pair+(' bdlX' if supplement else '')
                s=' ' if supplement else 'bd '
                new='R'+r+' abd '
                if k=='E':
                    p+=' '+u+'zSc'
                    s+='RS'
                    new+='RS'+u+' '+u+'cz'
                else:
                    p+=' '+u+'fhc fgRc'
                    new+='R'+u+'f '+u+'hc fgc'
                if supplement:
                    new+=' blX'
                check('9-'+u+k+str(int(supplement)),p,new,s)
def l10():
    check('10-E','abRd dcRX aeSd','aRS bRd dcX aed','RS','Xa Xb Xe')
    check('10-P','abRd dcRX ahfd hgRd','ahR bRd dcX afd hgd','','Xa Xb Xh Xf Xg')
def l11():
    for k,j in product('EP',repeat=2):
        first='abRd dcRX '+('aeSd' if k=='E' else 'ahfd hgRd')
        face=('aRS aed' if k=='E' else 'ahR afd hgd')+' bRd'
        spare=('RS ' if k=='E' else '')+('RV' if j=='E' else '')
        guard='SV' if k+j=='EE' else ''
        second='cjVX' if j=='E' else 'cjlX jkRX'
        side='cRV cjX' if j=='E' else 'cjR clX jkX'
        check('11-sink-'+k+j,first+' '+second,face+' '+side,spare,guard)
        second='mnRc '+('mjVc' if j=='E' else 'mjlc jkRc')
        side='nRc '+('mRV mjc' if j=='E' else 'mjR mlc jkc')
        check('11-pair-'+k+j,first+' '+second,face+' '+side,spare,guard)
def l12():
    pair='abRc cdRa'
    check('12-fringe',pair+' bfhc fgRc','Rbf Rad Rcg abc cfh')
    comb=pair+' bzSc '
    check('12-a',comb+'afhc fgRc',lambda m:'Raf Rcg RSb acd cfh '+('abh' if m['z']==m['h'] else 'bcz'),'RS','zf zg')
    check('12-c',comb+'cfha fgRa','Rad Rcf RSb ach bcz afg','RS','zf zg')
    for u,q,r in [('a','c','cd'),('c','a','ad'),('d','a','ac')]:
        check('12-'+u+'-E', comb+u+'yT'+q,'RSb RT'+u+' R'+r+' bcz '+u+'y'+q,'RS RT','ST yz')

def l14():
    b='abRc cdRa bzSc '
    check('14-a',b+'bfTc zafc agSc','Saz Rad Rbc STb abf acg czf','RS ST','RT')
    check('14-f',b+'bfTc zafc fgSc','STb Rad Rbc Szf abf acz cfg','RS ST','RT')
    check('14-p',b+'bghc gaSc zahc','abz RSa Rbc Sbg acd agh czh','RS')
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    l8()
    l9()
    l10()
    l11()
    l12()
    l14()
