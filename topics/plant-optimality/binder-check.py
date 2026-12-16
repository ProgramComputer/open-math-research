"""python3 -I binder-check.py final/solution.ndjson linux-research/solution.ndjson only-question/statement.ndjson"""
import hashlib, itertools, json, re, sys
from array import array

if not __debug__:
    raise ValueError("Enable assertions")
mac, linux, spec = sys.argv[1:]
expected = ("59366277c0e6ba95bb00c411d2b7eb813ae95364bcdbf43f552302f1bb06d9b1",
            "c7db967cdc8989256072773619cce084a57290e633529ed6fc8fe926efebb0c5",
            "ed876cd8c064b739f63fcb75eede72362260db639fa280ffeddf6355c36b85bb")
digests = [hashlib.sha256() for _ in expected]
changed = {155617: (157,155), 155623: (181,179), 155637: (132,130)}
target = re.compile(rb'(?<!\d)(155617|155623|155637)(?!\d)')
diff, refs, direct, axioms = [], [], {}, []
parent, parts = array('i',[0]), ['']
def name(i):
    suffix = []
    while i:
        suffix.append(parts[i])
        i = parent[i]
    return '.'.join(reversed(suffix))

# Below, each expression stores three child indices and a constant ID.
children = dict(app=('fn','arg'), forallE=('type','body'), lam=('type','body'),
                letE=('type','value','body'), proj=('struct',), mdata=('expr',),
                sort=(), bvar=(), const=(), natVal=(), strVal=())
graph, mask = array('i'), bytearray()
decl, groups = {}, []
def group(keys, exprs, extra=()):
    for k in keys:
        assert k not in decl
        decl[k] = len(groups)
    groups.append((keys,exprs,extra))
    for e in exprs:
        if mask[e]:
            direct[e] = (list(map(name,keys)), mask[e])
special = {}
claim = theorem = None
claim_nodes = []
quot, qtypes = [], []
with open(mac,'rb') as a, open(linux,'rb') as b, open(spec,'rb') as s:
    for n,(x,y) in enumerate(itertools.zip_longest(a,b),1):
        assert x is not None and y is not None
        digests[0].update(x)
        digests[1].update(y)
        if n <= 1392449:
            assert x == y == next(s)
            digests[2].update(x)
        obj = json.loads(x)
        if x != y:
            k = obj['in']
            l,r = changed[k]
            assert obj == {'in':k, 'num':{'pre':k-1, 'i':l}}
            assert json.loads(y) == {'in':k, 'num':{'pre':k-1, 'i':r}}
            assert x.replace(b'"i":%d'%l,b'"i":%d'%r) == y
            assert name(k-1).endswith('._hygCtx._hyg')
            diff.append(k)
            print('Difference',n,k,name(k-1),l,'->',r)
        # Classify every occurrence of these literal integers, including
        # unrelated expression indices before the name IDs are introduced.
        bit = 0
        for hit in target.finditer(x):
            k = int(hit[0])
            if obj.get('in') == k:
                assert x != y
                continue
            assert 'ie' in obj
            tag = next(t for t in obj if t != 'ie')
            payload = obj[tag]
            if k not in diff:
                assert obj['ie'] == k or any(payload[f] == k for f in children[tag])
                assert not isinstance(payload,dict) or payload.get('name') != k
                continue
            assert tag in ('forallE','lam') and payload['name'] == k
            assert len(target.findall(x)) == 1
            bit = 1 << len(refs)
            refs.append((k,tag,obj['ie']))
            print('Binder use',n,refs[-1])
        if 'in' in obj:
            k = obj['in']
            assert k == len(parent)
            p = obj.get('str') or obj['num']
            parent.append(p['pre'])
            parts.append(str(p.get('str',p.get('i'))))
            if name(k) in ('Eq','Nat','Char.ofNat','String.ofList','Economic.Claim','Economic.resolution'):
                assert name(k) not in special
                special[name(k)] = k
        elif 'ie' in obj:
            i = obj['ie']
            assert i == len(mask)
            tag = next(t for t in obj if t != 'ie')
            payload = obj[tag]
            links = [-1,-1,-1,0]
            for j,f in enumerate(children[tag]):
                e = links[j] = payload[f]
                bit |= mask[e]
            if tag == 'const':
                links[3] = payload['name']
                if payload['name'] == special.get('Economic.Claim'):
                    assert payload['us'] == []
                    claim_nodes.append(i)
            elif tag == 'proj':
                links[3] = payload['typeName']
            elif tag == 'natVal':
                links[3] = -1
            elif tag == 'strVal':
                links[3] = -2
            graph.extend(links)
            mask.append(bit)
        elif 'il' in obj or 'meta' in obj:
            continue
        elif 'inductive' in obj:
            d = obj['inductive']
            members = d['types'] + d['ctors'] + d['recs']
            group([v['name'] for v in members], [v['type'] for v in members] +
                  [r['rhs'] for v in d['recs'] for r in v['rules']])
        elif 'quot' in obj:
            quot.append(obj['quot']['name'])
            qtypes.append(obj['quot']['type'])
        else:
            tag,d = next(iter(obj.items()))
            assert tag in ('axiom','def','thm','opaque')
            k = d['name']
            group([k],[d['type']] + ([] if tag=='axiom' else [d['value']]))
            if tag == 'axiom':
                axioms.append(name(k))
            if k == special.get('Economic.Claim'):
                assert n == 1392449 and tag == 'def' and d['type']==0 and not d['levelParams']
                claim = k
            if k == special.get('Economic.resolution'):
                assert tag == 'thm' and d['type'] in claim_nodes and not d['levelParams']
                theorem = k
                print('Checked',name(k),'type',d['type'],name(claim),'proof',d['value'])
    assert not s.read(1)
assert n == 2979052 and diff == list(changed) and len(refs) == 6
assert tuple(h.hexdigest() for h in digests) == expected
for p,h in zip((mac,linux,spec),expected):
    print(h,p)
print('Exact statement prefix: 1392449 lines, 74318449 bytes')
group(quot,qtypes,[special['Eq']])
for e,(owner,bits) in direct.items():
    print('Expression',e,owner,[r[2] for j,r in enumerate(refs) if bits & (1<<j)])
assert set(direct) == {2503423,2503452,2508432}
assert sorted(axioms) == ['Classical.choice','Quot.sound','propext']
# Independent reachability traversal, grouping mutual declarations together.
seen, seen_e = set(), bytearray(len(mask))
waiting, expr = [theorem], []
while waiting or expr:
    if waiting:
        k = waiting.pop()
        if k not in seen:
            keys,roots,others = groups[decl[k]]
            seen.update(keys)
            expr.extend(roots)
            waiting.extend(others)
    else:
        e = expr.pop()
        if seen_e[e]:
            continue
        seen_e[e] = 1
        t,u,v,k = graph[e*4:e*4+4]
        if t >= 0: expr.append(t)
        if u >= 0: expr.append(u)
        if v >= 0: expr.append(v)
        if k > 0: waiting.append(k)
        if k == -1: waiting.append(special['Nat'])
        if k == -2: waiting.extend([special['Char.ofNat'],special['String.ofList']])
assert seen == set(decl) and len(seen)==28125 and claim in seen
assert all(seen_e[e] for _,_,e in refs)
print('PASS',n,'lines,',len(seen),'reachable declarations,',sum(seen_e),'reachable expressions, axioms',sorted(axioms))
