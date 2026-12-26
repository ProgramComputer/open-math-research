from expanded import bipartite
from collections import defaultdict
from itertools import combinations
adj=defaultdict(set)
def join(u,v):
    adj[u].add(v)
    adj[v].add(u)
for i in [0,1]:
    for j in range(5):
        join(10+i,5*i+j)
        join(5*i+j,5*i+(j+1)%5)
join(10,11)
join(10,5)
join(11,0)
for v in range(12):
    join(v,12)
G=set(adj)
for exc in G:
    H=G-{exc}
    marks = {u for u in H if not bipartite(adj,H&adj[u])}
    bad = {(u,v):H&adj[u]&adj[v] for u,v in combinations(marks,2) if v in adj[u]}
    choices = { (u,v,w):[a for a in [u,v] if bipartite(adj,(H&adj[a])-{w})]
                    for (u,v),ws in bad.items() for w in ws }
    if exc==12:
        print(marks,bad,choices)
        assert set(marks)=={10,11} and choices=={(10,11,0):[10],(10,11,5):[11]}
    else:
        assert max(map(len,bad.values()))>=5
        assert min(map(len,choices.values()))==0
    while True:
        s=len(marks)
        for u,v in combinations(marks.copy(),2):
            if u in adj[v]: marks|=H&adj[u]&adj[v]
        if len(marks)==s:break
    assert marks==H
print('All 13 exceptions checked.')
