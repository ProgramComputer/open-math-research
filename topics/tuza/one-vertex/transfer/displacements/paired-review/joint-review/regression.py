"""Replay the author's construction on relabeled examples, checking final objects directly."""
from enumerate_orders import fixture, add, parse, rank, triangles
import audit
import stress
import joint

assert __debug__

def main():
    cases = audit.paired | audit.joint | audit.mix | {"limited":audit.limited} | fixture
    source = audit.mix["mix-special"]
    for leg in "ac":
        newer = add((source[0].replace("ayO",leg+"yO"), *source[1:]),("yrD","OD","DE",""))
        cases["switch-"+leg] = newer
        f,m,x,h,ends,bases,mates = parse(newer)
        assert [rank(triangles(g)) for g in (f,f-m,(f-m)|x)]==[19]*3
    total=0
    for name,case in cases.items():
        checked = []
        for seed in (0,27,53):
            # In switch-c, the earlier stress test explicitly checks the joint
            # payment, the retained base in the switched row and both contacts.
            tag = "mix-special" if name=="switch-c" else name
            checked.extend(stress.assess(tag,case,joint,seed))
        if name=="switch-a":
            assert set(checked)=={(36,34,18,0)}
        if name=="switch-c":
            assert set(checked)=={(35,34,18,0)}
        print(f"{name:18} {len(checked)}",sorted(set(checked)))
        total += len(checked)
    print(len(cases),"graphs,",total,"runs")

if __name__=="__main__":
    main()
