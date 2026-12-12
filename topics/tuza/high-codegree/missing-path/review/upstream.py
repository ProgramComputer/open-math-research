"""Check the attached house pair catalogue against the two-star data."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
import json
import subprocess
import sys
from pathlib import Path
sys.dont_write_bytecode=True
from house_geometry import graph,boundary,core,pe,reason


@cache
def side_iso(row, flip):
    private,*contacts=row
    if flip:contacts=contacts[::-1]
    incidence=[sum(((f>>slot)&1)<<j for j,f in enumerate(contacts)) for slot in range(5)]
    inside={e for j,e in enumerate(pe) if private>>j&1}
    return min(tuple(incidence[v] for v in p)+tuple(tuple(sorted((p[a],p[b]))) in inside for a,b in pe)
               for p in permutations(range(5)))


def pair_iso(a,b,h=0):
    return min(tuple(sorted([side_iso(a,g),side_iso(b,h^g)])) for g in (0,1))


def orbit_scan(exceptions,retained,final):
    outcomes={};rows=set(); counts=Counter()
    for line in exceptions.open():
        i,j,h=map(int,line.split());assert 0<=i<len(retained) and 0<=j<len(retained) and h in (0,1)
        key=(i,j,h);assert key not in rows;rows.add(key)
        a,b=retained[i],retained[j]
        ident=pair_iso(a,b,h)
        if h:b=(b[0],*b[:0:-1])
        why=reason(graph((a,b))) or 'live';counts[why]+=1
        assert outcomes.setdefault(ident,why)==why
    live={pair_iso(tuple(a),tuple(b)) for a,b in final}
    assert len(live)==len(final)==1587 and {k for k,v in outcomes.items() if v=='live'}==live
    return dict(rows=len(rows),orbits=len(outcomes),reason=dict(Counter(outcomes.values())),row_reason=dict(counts)),rows


def basis_scan(path):
    index={e:1<<j for j,e in enumerate(sorted(core))};triangles=[]
    for tri in combinations(range(7),3):
        edges=boundary(tri)
        if edges<=core:triangles.append(sum(index[e] for e in edges))
    @cache
    def split(p):
        if p==0:return ()
        first=p&-p
        for t in triangles:
            if t&first and t&p==t:
                result=split(p^t)
                if result is not None:return result+(t,)
        return None
    rim=sum(b for e,b in index.items() if min(e)>1);count=0
    import gzip
    with gzip.open(path, "rt") as inp:
        lines=inp.readlines()
    for line in lines:
        cost,x,p,left,right=map(int,line.split());assert 0<=max(x,p)<1<<len(core) and min(x,p)>=0
        packed=split(p);assert packed is not None and cost==x.bit_count()-2*len(packed)
        assert all(t&x for t in triangles) and not p&rim&~x
        for c,outer in enumerate((left,right)):
            free=sum(1<<(j-2) for j in range(2,7) if not p&index[c,j]);need=sum(1<<(j-2) for j in range(2,7) if not x&index[c,j]);assert outer==32*free+need
        count+=1
    return count


def domain_and_singletons(repo,retained,checker):
    high=repo/'topics/tuza/high-codegree';sys.path.insert(0,str(high));from exterior_sites import site_domain as make_domain
    sys.path.insert(0,str(high/'adaptive-missing-paw/review'));from house_geometry import boundary
    import importlib.util
    def load(name,file):
        spec=importlib.util.spec_from_file_location(name,file);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
    paw=load('paw_geometry',high/'adaptive-missing-paw/review/geometry.py')
    path=((0,1),(1,2),(2,3),(3,4));paw.SHAPES['house']=path
    identity=tuple(range(5));rev=identity[::-1]
    assert {p for p in permutations(identity) if {tuple(sorted((p[a],p[b]))) for a,b in path}==set(path)}=={identity,rev}
    domain=list(make_domain(path, (identity,rev)));assert len(set(domain))==len(domain)==320534
    kept=set(retained);assert len(kept)==len(retained)==108591 and kept <= set(domain)
    omit=[s for s in domain if s not in kept];assert len(omit)==211943
    @cache
    def decompose(edges):
        if not edges:return ()
        a,b=min(edges)
        for c in {v for e in edges for v in e}-{a,b}:
            es=boundary((a,b,c))
            if es<=edges:
                rest=decompose(edges-es)
                if rest is not None:return rest+(tuple(sorted((a,b,c))),)
        return None
    counts=Counter()
    for start in range(0,len(omit),600):
        group=[paw.full_link('house',row[0],row[1:]) for row in omit[start:start+600]]
        output=subprocess.run([str(checker)],input=''.join(code+'\n' for *_,code in group),text=True,capture_output=True,check=True).stdout.splitlines()
        assert len(output)==len(group)
        for (n,link,ordered,code),line in zip(group,output):
            echo,tag,*masks=line.split();assert tag=='S' and echo==code
            r,m,q=map(int,masks);assert min(r,m,q)>=0 and max(r,m)<1<<len(ordered) and q<1<<n
            used_link=frozenset(e for j,e in enumerate(ordered) if r>>j&1)
            base=set(e for j,e in enumerate(ordered) if m>>j&1);assert len({v for e in base for v in e})==2*len(base)
            A=decompose(used_link);assert A is not None and not base&used_link
            P=A+tuple((a,b,n) for a,b in base);sel=used_link|base|{(v,n) for v in range(n) if q>>v&1}
            used=set()
            for t in P:
                tri=boundary(t);assert tri.isdisjoint(used);used.update(tri)
            assert len(sel)<=2*len(P) and all(b==n or (a,b) in sel for a,b in used)
            assert all(sel & {(a,b),(a,n),(b,n)} for a,b in link);counts[len(A)]+=1
    return dict(sites=len(domain),omitted=len(omit),retained=len(kept),interior_triangles=dict(counts))


def audit_upstream(topic, scratch, cxx, data=None):
    fork = topic.parent / 'missing-fork'
    if data is None:
        import runpy
        sys.path.insert(0,str(fork))
        compare_sites=runpy.run_path(str(fork/'replay.py'))['compare_sites']
        shape=((0,1),(1,2),(2,3),(3,4))
        retained, _, exceptions=compare_sites(cxx,scratch,'house',shape,topic/'certificates/core-templates.txt.gz')
    else:
        retained=[tuple(map(int,line.split())) for line in (data/'sites.txt').open()]
        exceptions=data/'exceptions.txt'
    rows=json.loads((topic/'two-center/pairs.json').read_text())
    report,failures=orbit_scan(exceptions,retained,rows)
    templates=basis_scan(topic/'certificates/core-templates.txt.gz')
    assert len(failures)==4004 and templates==32990
    checker=scratch/'review-singletons'
    subprocess.run([cxx,'-O3','-std=c++20',str(fork/'review/singletons.cpp'),'-o',str(checker)],check=True)
    census=domain_and_singletons(topic.parents[3],retained,checker)
    return dict(domain=census,core_templates=templates,pair_catalogue=report)
