"""Check the scale-36 incoming bound using all unmatched links of orders ten and eleven."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

def require(test, message):
    if not test:
        raise ValueError(message)

def bits(mask):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least

def edge(a, b):
    return tuple(sorted((a, b)))

def graph6(code):
    n = ord(code[0]) - 63
    require(n in (10, 11) and len(code) == 1+(n*(n-1)//2+5)//6, 'wrong graph6 size')
    g = [0]*n
    i = 0
    for b in range(n):
        for a in range(b):
            if (ord(code[1+i//6])-63) & (32 >> (i%6)):
                g[a] |= 1 << b
                g[b] |= 1 << a
            i += 1
    return g

@cache
def canonical_signature(k, left, right):
    choices = []
    for order in permutations(range(k)):
        def side(data):
            contacts, pair_edge = data
            return (tuple(sorted(sum(1 << j for j, x in enumerate(order) if row >> x & 1)
                                 for row in contacts)), pair_edge)
        choices.append(tuple(sorted((side(left), side(right)))))
    return k, min(choices)

def load_weights(signatures, potential):
    records = json.loads(Path(signatures).read_text())
    weights = json.loads(Path(potential).read_text())
    require(weights['scale'] == 36 and len(weights['weights']) == len(records) == 92, 'wrong profile size')
    result = {}
    for (k, sides), w in zip(records, weights['weights']):
        encoded = []
        for size, (pair_edge, rim_to_private) in sides:
            require(k in (2, 3) and len(rim_to_private) == k and 0 <= size <= 4-k, 'wrong dimensions')
            columns = tuple(sorted(sum(1 << j for j, row in enumerate(rim_to_private) if row >> i & 1)
                                   for i in range(size)))
            encoded.append((columns, bool(pair_edge)))
        key = canonical_signature(k, *encoded)
        require(key not in result and type(w) is int and 0 <= w <= 36, 'wrong weight or duplicate type')
        result[key] = w
    return result

def visible_signature(g, x, y):
    rim = g[x] & g[y]
    k = rim.bit_count()
    if k not in (2, 3) or any(g[a] & rim for a in bits(rim)):
        return None
    sides = []
    for a, b in ((x,y), (y,x)):
        private = list(bits(g[a] & ~rim & ~(1 << b)))
        if len(private) > 4-k:
            return None
        contacts = tuple(sorted(sum(1 << j for j,u in enumerate(bits(rim)) if g[t] >> u & 1)
                                for t in private))
        pair_edge = bool(len(private) == 2 and g[private[0]] >> private[1] & 1)
        sides.append((contacts, pair_edge))
    return canonical_signature(k, *sides)

def overweight_matchings(g, weights):
    n = len(g)
    options = {}
    for x in range(n):
        for y in bits(g[x] & (~0 << (x+1))):
            w = weights.get(visible_signature(g,x,y), 0)
            if w:
                options[x,y] = w
    def visit(free, marked, value):
        missing = 5-len(marked)
        if value+36*missing <= 144 or free.bit_count() < 2*missing:
            return
        if missing == 0:
            yield value, tuple(marked)
            return
        x = (free & -free).bit_length()-1
        rest = free ^ (1 << x)
        for y in bits(g[x] & rest):
            if (x,y) in options:
                yield from visit(rest^(1<<y), marked+[(x,y)], value+options[x,y])
        yield from visit(rest, marked, value)
    yield from visit((1<<n)-1, [], 0)

def clique_count(g, u, v):
    common = g[u] & g[v]
    return sum((g[w] & common).bit_count() for w in bits(common))//2

def exterior_partitions(g, marked):
    n = len(g)
    old_edges = [(u,v) for u in range(n) for v in bits(g[u]) if u<v]
    cone = [row | (1<<n) for row in g] + [(1<<n)-1]
    rims = [g[a] & g[b] for a,b in marked]
    roles = [rim | (1<<a) | (1<<b) for rim,(a,b) in zip(rims,marked)]
    remaining = tuple(4-rim.bit_count() for rim in rims)

    # Available extra neighbors per old vertex, triangles per old edge,
    # and four-cliques per old edge. Each non-marked old edge has at
    # least one endpoint already incident to the prescribed matching.
    width = len(old_edges)
    initial = [11-cone[u].bit_count() for u in range(n)]
    initial += [5-(cone[u]&cone[v]).bit_count() for u,v in old_edges]
    initial += [(6 if pair in marked else 5)-clique_count(cone,*pair) for pair in old_edges]
    if min(initial)<0:
        return
    blocks = []
    for chosen in range(1, 1<<5):
        required = 0
        for i in bits(chosen):
            required |= roles[i]
        # A vertex adjacent to both ends of another mark is one of its
        # five pages too. All its mandatory memberships must be recorded.
        if any(not (chosen>>i&1) and required>>a&1 and required>>b&1
               for i,(a,b) in enumerate(marked)):
            continue
        old = tuple(bits(required))
        if len(old)>11:
            continue
        if any((g[u]&required).bit_count()>5 or
               sum((g[w]&g[u]&required).bit_count() for w in bits(g[u]&required))>12 for u in old):
            continue
        debit = [(u,1) for u in old]
        for j,(u,v) in enumerate(old_edges):
            if required>>u&1 and required>>v&1:
                debit.append((n+j,1))
                added = (g[u]&g[v]&required).bit_count()
                if added:
                    debit.append((n+width+j,added))
        if all(initial[j]>=cost for j,cost in debit):
            blocks.append((chosen,old,debit))

    def fill(need, budget, partition, lower):
        if not any(need):
            yield partition
            return
        first = next(i for i,v in enumerate(need) if v)
        for j in range(lower,len(blocks)):
            members, old, debit = blocks[j]
            labels = tuple(bits(members))
            if first not in labels or any(need[i]==0 for i in labels):
                continue
            if any(budget[index]<cost for index,cost in debit):
                continue
            next_need = list(need)
            next_budget = budget.copy()
            for i in labels:
                next_need[i] -= 1
            for index,cost in debit:
                next_budget[index] -= cost
            # Only blocks with the current least unfilled label need sorting.
            yield from fill(next_need,next_budget,partition+[old],j if next_need[first] else 0)
    yield from fill(remaining,initial,[],0)

def check_literal(row, certificate):
    value,n,code,marked,groups = row
    g = graph6(code)
    require(n == len(g), 'wrong literal order')
    centers, witness = certificate
    centers = set(centers)
    require(n in centers and all(n <= v <= n+len(groups) for v in centers), 'invalid deletion centers')
    edges = {(a,b) for a in range(n) for b in bits(g[a]) if a<b} | {(a,n) for a in range(n)}
    deficit = 0
    for c in centers-{n}:
        neighbors = groups[c-n-1]
        edges.update((u,c) for u in neighbors)
        extra = 11-len(neighbors)
        if n == 10 and len(neighbors)==10 and all(r.bit_count()==5 for r in g):
            # An extra spoke at c would lie in no triangle: every old spoke
            # there already has five pages and at most one new neighbor fits.
            extra = 0
        deficit += extra
    pack = [tuple(t) for t in witness['P']]
    selected = set(map(tuple,witness['X']))
    used = [e for t in pack for e in combinations(sorted(t),2)]
    require(deficit == witness['paid'] and pack and len(selected)+deficit <= 2*len(pack), 'budget failure')
    require(all(len(set(t))==3 and centers.intersection(t) for t in pack), 'invalid packed triangle')
    require(set(used)<=edges and len(used)==len(set(used)) and selected<=edges, 'edge or collision failure')
    require(all(centers.intersection(e) for e in set(used)-selected), 'packed rim unselected')
    for c in centers:
        neighbors = sorted(b if a==c else a for a,b in edges if c in (a,b))
        for a,b in combinations(neighbors,2):
            if (a,b) in edges:
                require(selected.intersection(combinations(sorted((a,b,c)),2)), 'uncovered centered triangle')

def orbit_key(code, marked, groups):
    # For five surviving rows only. Put the two ends of the five matching
    # edges at positions (0,1),...,(8,9) in every possible order.
    g = graph6(code)
    rest = set(range(len(g)))-{v for pair in marked for v in pair}
    best = None
    for pairs in permutations(marked):
        for swaps in product((False,True), repeat=5):
            order = [x for pair,swap in zip(pairs,swaps) for x in (pair[::-1] if swap else pair)] + sorted(rest)
            pos = {v:i for i,v in enumerate(order)}
            matrix = sum(1<<j for j,(u,v) in enumerate(combinations(order,2)) if g[u]>>v&1)
            exterior = tuple(sorted(sum(1<<pos[v] for v in group) for group in groups))
            key = len(g),matrix,exterior
            if best is None or key<best:
                best=key
    return best

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng', default='geng')
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--signatures', type=Path, default=HERE.parent/'review/signatures.json')
    parser.add_argument('--weights', type=Path, default=HERE.parent/'review/exact.json')
    args = parser.parse_args()
    weights = load_weights(args.signatures,args.weights)
    examples = json.loads((HERE/'over-four.json').read_text())
    certificates = json.loads((HERE/'near-reductions.json').read_text())
    require(len(examples)==len(certificates)==5, 'incomplete literal bank')
    expected=Counter()
    for row, witness in zip(examples,certificates):
        check_literal(row,witness)
        expected[(row[0],orbit_key(row[2],row[3],row[4]))]+=1
    found=Counter()
    checked=Counter()
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/'filter')
        subprocess.run([args.cxx,'-O3','-std=c++20',str(HERE/'filter.cpp'),'-o',binary],check=True)
        for n in (10,11):
            with subprocess.Popen([args.geng,'-q','-d2','-D5',str(n)],stdout=subprocess.PIPE) as proc:
                try:
                    run=subprocess.run([binary,str(n)],stdin=proc.stdout,capture_output=True,text=True,check=True)
                finally:
                    proc.stdout.close()
                require(proc.wait()==0,'geng failed')
            summary = tuple(map(int,run.stderr.split()[::2]))
            target = {10:(10,754464,701099,580,175,405), 11:(11,14667433,14023977,30678,3723,26955)}
            require(summary == target[n], 'first-stage census differs from recorded counts')
            print(run.stderr.strip(),flush=True)
            for code in run.stdout.splitlines():
                g=graph6(code)
                for value,marked in overweight_matchings(g,weights):
                    checked[n]+=1
                    for groups in exterior_partitions(g,marked):
                        found[(value,orbit_key(code,marked,groups))]+=1
    require(sum(checked.values())==710 and found==expected,'overweight survivors differ from checked literals')
    print('Overweight matchings by order:',dict(checked),'surviving partitions:',sum(found.values()),
          'all reduced; unmatched weight at most 144/36.')
if __name__=='__main__':
    main()
