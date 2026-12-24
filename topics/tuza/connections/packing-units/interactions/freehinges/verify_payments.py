"""Check the local two-cover decisions in the non-leg proof.

A payment mask has bit 0 or bit 1 set when the leg is paid in the
corresponding cover. The main proof handles arbitrarily many groups.
"""
from itertools import product

A, B, BOTH = 1, 2, 3


def opposite(mask):
    assert mask != 0
    return B if mask & A else A


def settled(connector, first, second):
    """The contact is paid twice with the extra condition."""
    return (connector | first | second) == BOTH and bool(
        connector or first == BOTH or second == BOTH)


def groups():
    count = 0
    for a, b, c in product(range(4), repeat=3):
        if not settled(a, b, c):
            continue
        for ut, wb in product(range(1, 4), repeat=2):
            # T1's connector is also Q's connector. The other two
            # connectors are Q's incoming legs.
            if a:
                extra = (BOTH ^ a, opposite(ut), opposite(wb))
            elif b == BOTH:
                extra = (BOTH, 0, opposite(wb))
            else:
                assert c == BOTH
                extra = (BOTH, opposite(ut), 0)
            assert sum(x.bit_count() for x in extra) <= 3
            assert settled(a | extra[0], 0, 0)
            assert settled(b | extra[1], 0, ut)
            assert settled(c | extra[2], wb, 0)
            count += 1
    print('group transitions', count)


def group_cycle():
    count = 0
    for j in (1, 2, 3):
        for ut, wb in product(range(1, 4), repeat=2):
            # The first connector and the jth connector are paid in
            # both covers by the pooled payments on the cycle.
            b = BOTH if j == 2 else opposite(ut)
            c = BOTH if j == 3 else opposite(wb)
            assert settled(BOTH, 0, 0)
            assert settled(b, 0, ut)
            assert settled(c, wb, 0)
            assert (b != BOTH) + (c != BOTH) == 1 + (j == 1)
            count += 1
    print('group cycle transitions', count)


def ordinary_cycle():
    for vw in (A, B, BOTH):
        assert settled(vw, opposite(vw), 0)  # vzw
    # The extra payment using the spare of the single marked owner
    # or the budget of its group. The two exceptional contacts use
    # different connectors for their extra condition.
    assert settled(A, B, 0)  # vzw, connector vw bought in cover zero
    assert settled(B, A, 0)  # vaz, connector vz bought in cover one
    assert settled(BOTH, 0, 0)  # both earlier group connectors
    print('ordinary cycle exceptions PASS')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    ordinary_cycle()
    groups()
    group_cycle()
