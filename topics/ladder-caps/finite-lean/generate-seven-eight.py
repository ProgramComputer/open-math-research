from pathlib import Path

ZERO = (0, 0, 0)
SPLIT = 0
JOINT = 1


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def times_x(jet):
    v, d, dd = jet
    return (-4*v, v-4*d, 2*d-4*dd)


def flip(u):
    kind, a, b = u
    return (kind, b, a) if kind == SPLIT else u


def slide(u, chosen):
    kind, a, b = u
    if chosen:
        return (kind, a+1, b), False
    if kind == JOINT:
        return (SPLIT, 0, a), False
    return (SPLIT, 0, b), a != 0


def bridge(fetch, u):
    kind, a, b = u
    return add(fetch(u), fetch((JOINT, a+b+1, 0)))


def move(fetch, u):
    rejected, close = slide(u, False)
    included, _ = slide(u, True)
    old = fetch(rejected)
    return add(times_x(old) if close else old, fetch(included))


def table(cap):
    states = [(SPLIT, a, b) for a in range(cap+1) for b in range(cap+1)]
    states += [(JOINT, a, 0) for a in range(cap+1)]
    initial = [(1, 0, 0), (-4, 1, 0), (16, -8, 2)]
    t = {u: initial[1 if u[0] == JOINT else sum(v != 0 for v in u[1:])] for u in states}
    yield t
    while True:
        def fetch(u):
            return t.get(u, ZERO)

        def step(u):
            # Intermediate functions accept only states at or below the cap.
            def second(v):
                def last(w):
                    return bridge(fetch, flip(w)) if max(w[1:]) <= cap else ZERO
                return move(last, flip(v)) if max(v[1:]) <= cap else ZERO
            return move(second, u)

        t = {u: step(u) for u in states}
        yield t


rows = ['import SmallCalc7', 'import SmallCalc8', 'import SixTransfer',
        'import LaguerreCriterion', '', 'namespace Six.CapsSevenEight',
        '', 'open Polynomial', '', 'set_option maxHeartbeats 0',
        'set_option maxRecDepth 200000', '']

for cap, n, expected in [(7, 7, -150397662249), (8, 6, -32014704258)]:
    rows += ['', f'namespace Cap{cap}', '']
    generated = table(cap)
    for step in range(n+1):
        t = next(generated)
        literal = ', '.join(str(jet) for jet in t.values())
        expr = 'initial' if step == 0 else f'advance row{step-1}'
        rows += [f'def row{step} : Table := [{literal}]',
                 f'theorem row{step}_check : row{step} = {expr} := by decide +kernel',
                 f'theorem row{step}_correct : row{step} = table {step} := by']
        rw = f'row{step}_check' + (f', row{step-1}_correct' if step else '')
        rows += [f'  rw [{rw}]', '  rfl', '']
    v, d, dd = bridge(lambda u: t.get(u, ZERO), (SPLIT, 0, 0))
    assert d*d-v*dd == expected
    rows += [f'theorem graph_witness : ¬ (poly {cap} {n+1}).Splits := by',
             '  intro hs',
             f'  have hz : lag (jbridge {cap} (fetch row{n}) (.split 0 0)) < 0 := by decide +kernel',
             f'  have h := negative_of_jet {cap} {n} (lag_of_table row{n} row{n}_correct hz)',
             f'  exact not_lt_of_ge (LadderMark.real_split_laguerre _ (poly_output {cap} {n+1} ▸ hs) x) h',
             '', f'#print axioms graph_witness', '', f'end Cap{cap}']
rows += ['', 'end Six.CapsSevenEight', '']
Path('SevenEightWitness.lean').write_text('\n'.join(rows))
