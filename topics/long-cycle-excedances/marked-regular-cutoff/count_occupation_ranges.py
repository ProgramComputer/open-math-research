"""Count disjoint subsets of the literal cutoff-1000 criterion tracked in issue 4."""

from collections import Counter
from pathlib import Path
import json


def remove(intervals, lower, upper):
    """Subtract a closed integer interval, allowing empty and touching ranges."""
    kept = []
    count = 0
    for a,b in intervals:
        left,right = max(a,lower),min(b,upper)
        if left > right:
            kept.append((a,b))
            continue
        count += right-left+1
        if a < left:
            kept.append((a,left-1))
        if right < b:
            kept.append((right+1,b))
    return kept,count


def main():
    rows = json.loads(Path(__file__).with_name("occupancy-adaptive-results.json").read_bytes())["slabs"]
    totals = Counter()
    for k in range(8,1000):
        available = [(2*k,9999)]
        for lower,upper in ((10*k,16*k) if k>=625 else (1,0),
                            (16*k,20*k) if k>=455 else (1,0)):
            available,_ = remove(available,lower,upper)
        totals["literal_criterion"] += sum(b-a+1 for a,b in available)
        previous = [(max(251,20*k),9999),(251,3*k-2)]
        if 50<=k<=454:
            previous.append((max(1000,18*k),20*k-1))
        previous.extend({8:[(32,250)],9:[(36,37)],13:[(251,259)],65:[(192,193)]}.get(k,[]))
        for a,b in previous:
            available,_ = remove(available,a,b)
        totals["previous_remainder"] += sum(b-a+1 for a,b in available)
        for label,lo,hi in [("early_boundary",3*k-1,3*k-1),("early_interval",3*k,4*k)]:
            available,count = remove(available,max(251,lo),hi)
            totals[label] += count
        for slab in rows:
            if k >= slab["min_cutoff"]:
                available,count = remove(available,max(251,int(slab["lower_aspect"])*k),int(slab["upper_aspect"])*k)
                totals["adaptive_after_early"] += count
        for key,lo,hi in [("up_to_250",0,250),("251_to_999",251,999),("at_least_1000",1000,9999)]:
            _,count = remove(available,lo,hi)
            totals[key] += count
        totals["remainder"] += sum(b-a+1 for a,b in available)
        for cutoff,lo,hi in [(20,251,259),(56,1000,1007)]:
            if k == cutoff:
                available,count = remove(available,lo,hi)
                totals[f"physical_cutoff_{cutoff}"] += count
        totals["after_two_physical_pilots"] += sum(b-a+1 for a,b in available)
    print(json.dumps(totals,indent=2))


if __name__ == "__main__":
    main()
