"""Independent census, constructive boundary costs, and incidence closures."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations
import json,os
from pathlib import Path
import subprocess,time
CODE=Path(__file__).resolve().parent
HERE=Path(os.environ['INCIDENCE_REVIEW_WORK'])
GENG=Path(os.environ['INCIDENCE_REVIEW_GENG'])
CXX=os.environ.get('INCIDENCE_REVIEW_CXX','c++')

def decode(s):
    n=ord(s[0])-63;assert len(s)==1+(n*(n-1)//2+5)//6
    adj=[set() for _ in range(n)];k=0
    for b in range(n):
        for a in range(b):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:adj[a].add(b);adj[b].add(a)
            k+=1
    return adj

def roots(graphs,shape):
    result=[];shared=[]
    for s in graphs:
        adj=decode(s)
        for r,nn in enumerate(adj):
            if len(nn)!=4:continue
            rim=[(a,b) for a,b in combinations(sorted(nn),2) if b in adj[a]]
            if len(rim)!=shape:continue
            assert all(sum(v in e for e in rim)<=1 for v in nn)
            private=set(range(len(adj)))-nn-{r}
            shared += [(s,r,a,b,v) for a,b in rim for v in private if v in adj[a]&adj[b]]
            result.append((s,r))
    assert not shared,shared[:2]
    return result

def core(shape):
    rim={(2,3),(4,5)} if shape==2 else {(2,3)}
    ee=sorted({(0,1)}|{(c,v) for c in (0,1) for v in range(2,6)}|rim)
    idx={e:i for i,e in enumerate(ee)};triangles=[t for t in combinations(range(6),3) if set(combinations(t,2))<=set(ee)]
    states={0:()}
    for t in triangles:
        mask=sum(1<<idx[e] for e in combinations(t,2))
        for used,ss in tuple(states.items()):
            if not used&mask:states[used|mask]=ss+(t,)
    costs={};witness={};outside=sum(1<<i for i,e in enumerate(ee) if e[0]>=2)
    for selected in range(1<<len(ee)):
        xx={e for i,e in enumerate(ee) if selected>>i&1}
        if any(not set(combinations(t,2))&xx for t in triangles):continue
        for used,ss in states.items():
            if used&outside&~selected:continue
            boundary=[]
            for c in (0,1):
                spent=sum(1<<(v-2) for v in range(2,6) if used>>idx[c,v]&1)
                cover=sum(1<<(v-2) for v in range(2,6) if selected>>idx[c,v]&1)
                boundary.append(16*spent+cover)
            key=tuple(boundary);cost=len(xx)-2*len(ss)
            if key not in costs or cost<costs[key]:costs[key]=cost;witness[key]=(ss,xx)
    for key,(ss,xx) in witness.items():
        used=set()
        for t in ss:
            te=set(combinations(t,2));assert te<=set(ee) and not te&used;used|=te
        assert all(a<2 or e in xx for e in used for a in [e[0]])
        assert all(set(combinations(t,2))&xx for t in triangles)
        assert costs[key]==len(xx)-2*len(ss)
    return costs,len(states)

def run_json(command):
    completed=subprocess.run(list(map(str,command)),check=True,capture_output=True,text=True)
    if completed.stderr:print(completed.stderr,flush=True)
    return json.loads(completed.stdout)

def read_profiles(path):
    result=[]
    for line in path.read_text().splitlines():
        s,r,*cost=line.split();p=tuple(map(int,cost));assert len(p)==256;result.append(((s,int(r)),p))
    assert len(dict(result))==len(result)
    return result

def normalize_failure(left,right,p):
    if left>right:
        inv=[0]*4
        for i,v in enumerate(p):inv[v]=i
        return right,left,tuple(inv)
    return left,right,tuple(p)

def failures(path,rows,escaped=False):
    result=set()
    for line in path.read_text().splitlines():
        if escaped:line=line.replace('\\t',' ')
        i,j,p=line.split();result.add(normalize_failure(rows[int(i)][0],rows[int(j)][0],tuple(map(int,p))))
    return result

def closure(initial,support):
    by_type=defaultdict(list)
    for (s,r),partners in support.items():by_type[s].append((r,partners))
    active=set(initial);rounds=[]
    while True:
        removed=[]
        for s in sorted(active):
            for r,partners in by_type[s]:
                if not partners&active:removed.append((s,r));break
        if not removed:break
        rounds.append(removed);active-={s for s,r in removed}
    return active,rounds

def support_stage(shape,root_rows,name):
    root_path=HERE/(name+'-roots.txt');profile_path=HERE/(name+'-profiles.txt')
    root_path.write_text(''.join(f'{s} {r} {shape}\n' for s,r in root_rows))
    optimization=run_json([HERE/'profiles',root_path,profile_path]);rows=read_profiles(profile_path)
    costs,packing_states=core(shape);core_path=HERE/(name+'-core.txt')
    core_path.write_text(''.join(f'{a} {b} {d}\n' for (a,b),d in sorted(costs.items())))
    failed_path=HERE/(name+'-failures.txt');support_path=HERE/(name+'-supports.txt')
    incidence=run_json([HERE/'supports',shape,profile_path,core_path,failed_path,support_path])
    support={key:set() for key,_ in rows}
    for left,right,p in failures(failed_path,rows):support[left].add(right[0]);support[right].add(left[0])
    types=list(dict.fromkeys(key[0] for key,_ in rows))
    for line in support_path.read_text().splitlines():
        i,count,*ids=map(int,line.split());assert count==len(ids)
        assert {types[j] for j in ids}==support[rows[i][0]]
    return support,{'optimization':optimization,'incidence':incidence,'core_packing_states':packing_states}

def main():
    start=time.monotonic()
    for name in ('census','profiles','supports'):
        subprocess.run([CXX,'-std=c++17','-O3',str(CODE/(name+'.cpp')),'-o',str(HERE/name)],check=True)
    print('Regenerating complete connected link universe...',flush=True)
    all_codes=[];generator=[]
    for n in range(3,12):
        codes=subprocess.check_output([str(GENG),'-cq','-d2','-D4',str(n)],text=True).splitlines()
        assert len(codes)==len(set(codes)) and all(ord(s[0])-63==n for s in codes)
        all_codes+=codes;generator.append({'order':n,'graphs':len(codes)})
    HERE.joinpath('all-links.g6').write_text('\n'.join(all_codes)+'\n')
    census=run_json([HERE/'census',HERE/'all-links.g6',HERE/'retained-links.g6'])
    allowed=HERE.joinpath('retained-links.g6').read_text().splitlines();assert len(all_codes)==404515 and len(allowed)==1113
    matching_roots=roots(allowed,2);matching_types={s for s,r in matching_roots};assert len(matching_roots)==613 and len(matching_types)==367
    support2,stage2=support_stage(2,matching_roots,'two-edge')
    five,rounds2=closure(matching_types,support2)
    assert five=={'H?zVf_{','J?BeeOwM@k?','J?Bcv@WNED?','J?`fBpwfCk?','J?`eeg{MfO?'}
    assert stage2['incidence']['bijections']==1505528 and stage2['incidence']['uncovered_bijections']==28
    after_matching=[s for s in allowed if s not in matching_types or s in five];assert len(after_matching)==751
    one_roots=roots(after_matching,1);one_types={s for s,r in one_roots};assert len(one_roots)==3259 and len(one_types)==663
    support1,stage1=support_stage(1,one_roots,'one-edge')
    combined=dict(support1);combined.update({root:partners for root,partners in support2.items() if root[0] in five})
    live,rounds1=closure(after_matching,combined);positive=live&one_types
    assert positive=={'HCrfbo{','J?B@eJGK`p?','J?B@vC{uEo?','J?BF@w{u@s?','J?Bcv@[MVC?'}
    assert stage1['incidence']['bijections']==21248680 and stage1['incidence']['uncovered_bijections']==7177
    assert not live&matching_types and len(live)==93 and len(live-one_types)==88
    HERE.joinpath('final93-links.g6').write_text('\n'.join(sorted(live))+'\n')
    report={'full_generator_graphs':len(all_codes),'generator_counts':generator,'census':census,
            'retained_matching_regime_types':len(allowed),'two_edge_matching_stage':stage2,
            'two_edge_pruning_round_sizes':[len(r) for r in rounds2],'two_edge_final_types':sorted(five),
            'one_edge_stage':stage1,'unified_pruning_round_sizes':[len(r) for r in rounds1],
            'final_total_types':len(live),'final_unconstrained_types':len(live-one_types),
            'final_one_edge_positive_types':sorted(positive),'final_two_edge_matching_types':[],
            'zero_shared_rim_contacts_independently_verified':True,'elapsed_seconds':round(time.monotonic()-start,3)}
    HERE.joinpath('results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
