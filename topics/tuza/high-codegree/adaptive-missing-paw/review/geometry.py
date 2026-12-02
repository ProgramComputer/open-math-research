"""Shared geometry for the three missing-edge graphs on a seven-vertex core."""
from itertools import combinations,permutations
from functools import lru_cache

SHAPES={'paw':((0,1),(0,2),(0,3),(1,2))}
PAIRS=tuple(combinations(range(5),2))
OUTSIDE_PERMS=tuple(permutations(range(5)))
EDGE_IMAGES=tuple(tuple(PAIRS.index(tuple(sorted((p[a],p[b])))) for a,b in PAIRS)
                  for p in OUTSIDE_PERMS)
MASK_IMAGES=tuple(tuple(sum(1<<p[v] for v in range(5) if mask>>v&1) for mask in range(32))
                  for p in OUTSIDE_PERMS)
GRAPH_IMAGES=tuple(tuple(sum(1<<image[j] for j in range(10) if graph>>j&1)
                        for graph in range(1024)) for image in EDGE_IMAGES)
MIN_GRAPH=tuple(min(images[g] for images in GRAPH_IMAGES) for g in range(1024))
TO_MIN=tuple(tuple(i for i,images in enumerate(GRAPH_IMAGES) if images[g]==MIN_GRAPH[g])
             for g in range(1024))


def require(condition,message):
    if not condition:
        raise RuntimeError(message)


@lru_cache(None)
def shape_data(name):
    missing=SHAPES[name]
    tips=1+max(v for e in missing for v in e)
    centers=7-tips
    capacity=tuple(sum(v in e for e in missing) for v in range(tips))
    aut=tuple(p for p in permutations(range(tips))
              if {tuple(sorted((p[a],p[b]))) for a,b in missing}==set(missing))
    tip_images=tuple(tuple(sum(1<<p[v] for v in range(tips) if mask>>v&1)
                           for mask in range(1<<tips)) for p in aut)
    return missing,tips,centers,capacity,aut,tip_images


def validate_site(name,graph,parents):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    require(0<=graph<1024 and len(parents)==n,"site size")
    require(all(0<=p<32 and p.bit_count()<=bound for p,bound in zip(parents,capacity)),
            "tip contact capacity")
    degree=[sum(bool(graph>>j&1) and v in e for j,e in enumerate(PAIRS)) for v in range(5)]
    total=[degree[v]+sum(bool(p>>v&1) for p in parents) for v in range(5)]
    require(all(d==0 or 2<=d<=5 for d in total),"exterior spoke codegree")
    return total


def encode(n,edges):
    bits=[int((a,b) in edges) for b in range(1,n) for a in range(b)]
    bits += [0]*(-len(bits)%6)
    return chr(63+n)+"".join(chr(63+sum(bits[k+j]<<(5-j) for j in range(6)))
                             for k in range(0,len(bits),6))


def full_link(name,graph,parents):
    total=validate_site(name,graph,parents)
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    live=[v for v in range(5) if total[v]]
    pos={v:6+i for i,v in enumerate(live)}
    absent={tuple(sorted((s-1+a,s-1+b))) for a,b in missing}
    edges=set(combinations(range(6),2))-absent
    for tip,p in enumerate(parents):
        for v in range(5):
            if p>>v&1:
                edges.add((s-1+tip,pos[v]))
    edges|={tuple(sorted((pos[a],pos[b]))) for j,(a,b) in enumerate(PAIRS) if graph>>j&1}
    order=6+len(live)
    require(order<=11 and all(2<=sum(v in e for e in edges)<=5 for v in range(order)),
            "full link degree")
    ordered=[(a,b) for b in range(1,order) for a in range(b) if (a,b) in edges]
    return order,edges,ordered,encode(order,edges)


def canonical_graph_first(name,graph,columns):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    parents=tuple(sum(1<<v for v,b in enumerate(columns) if b>>i&1) for i in range(n))
    best=None
    for pi in TO_MIN[graph]:
        mapping=MASK_IMAGES[pi]
        for h in aut:
            candidate=tuple(mapping[parents[h[i]]] for i in range(n))
            if best is None or candidate<best:
                best=candidate
    return (MIN_GRAPH[graph],*best)


def column_domain(name):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    contacts=[]
    def extend(start,remaining,columns):
        if len(columns)==5:
            contacts.append(tuple(columns));return
        for b in range(start,1<<n):
            if all(not (b>>i&1) or remaining[i] for i in range(n)):
                extend(b,tuple(remaining[i]-int(bool(b>>i&1)) for i in range(n)),columns+[b])
    extend(0,capacity,[])
    seen_contacts=set();domain=set();labelled=0;contact_orbits=0
    for columns in contacts:
        if columns in seen_contacts:
            continue
        orbit={tuple(sorted(mapping[b] for b in columns)) for mapping in tip_images}
        seen_contacts|=orbit
        require(columns==min(orbit),"contact-first canonical representative")
        contact_orbits+=1
        # The stabilizer of this contact multiset may move equal-weight
        # columns even when their actual tip masks differ. Count every tip
        # automorphism realizing each exterior permutation.
        stabilizer={}
        for pi,p in enumerate(OUTSIDE_PERMS):
            multiplicity=sum(all(columns[p[v]]==mapping[columns[v]] for v in range(5))
                             for mapping in tip_images)
            if multiplicity:
                stabilizer[pi]=multiplicity
        seen_graphs=set()
        weights=tuple(b.bit_count() for b in columns)
        for graph in range(1024):
            if graph in seen_graphs:
                continue
            images={GRAPH_IMAGES[pi][graph] for pi in stabilizer}
            seen_graphs|=images
            require(graph==min(images),"graph representative in contact stabilizer")
            degree=[sum(bool(graph>>j&1) and v in e for j,e in enumerate(PAIRS)) for v in range(5)]
            if any(d+w==1 or d+w>5 for d,w in zip(degree,weights)):
                continue
            key=canonical_graph_first(name,graph,columns)
            require(key not in domain,"duplicate contact-first full orbit")
            domain.add(key)
            size_stabilizer=sum(mult for pi,mult in stabilizer.items() if GRAPH_IMAGES[pi][graph]==graph)
            require((120*len(aut))%size_stabilizer==0,"orbit-stabilizer arithmetic")
            labelled+=120*len(aut)//size_stabilizer
    require(len(seen_contacts)==len(contacts),"contact orbit coverage")
    return sorted(domain),dict(contact_multisets=len(contacts),contact_orbits=contact_orbits,
                               site_types=len(domain),labelled_admissible_sites=labelled,
                               tip_automorphisms=len(aut))
