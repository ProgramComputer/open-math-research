"""Audit one labelled pivot group and return the integer coverage counts."""
from collections import Counter


def check(data, records, proc):
    counts=Counter(); boxes=set()
    for w in records:
        clause,why,outside=data.check(w)
        counts[why]+=1
        if outside:
            counts['offstar_witnesses']+=1
            counts['offstar_marks']+=outside
        boxes.update(data.orbit(clause))
    assert boxes
    degree=data.degrees()
    lines=[f'{len(data.options)} {len(degree)} {len(boxes)}']
    lines.extend(f'{base} {mask}' for base,mask in degree)
    lines.extend(f'{a} {b}' for a,b in sorted(boxes))
    proc.stdin.write('\n'.join(lines)+'\n');proc.stdin.flush()
    total,miss,*examples=map(int,proc.stdout.readline().split())
    return dict(counts, boxes=len(boxes),assignments=total,uncovered=miss),examples
