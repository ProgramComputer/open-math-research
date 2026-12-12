from collections import Counter
from itertools import permutations, combinations, product
from math import comb

bases = ({(1, 2, 3), (1, 3, 2)}, {(1, 2, 3), (2, 1, 3)}, {(1, 3, 2), (2, 1, 3)})

def choose(a, b):
    return comb(a, b) if 0 <= b <= a else 0

for size in range(9):
    from_permutations = [Counter() for basis in bases]
    for perm in permutations(range(size)):
        patterns = {tuple(1 + sum(x < y for x in triple) for y in triple)
                    for triple in combinations(perm, 3)}
        descents = sum(left > right + 1 for left, right in zip(perm, perm[1:]))
        for basis, counts in zip(bases, from_permutations):
            if patterns.isdisjoint(basis):
                counts[descents] += 1
    from_words = Counter()
    if size:
        for prefix in product('01', repeat=size-1):
            word = ''.join(prefix) + '1'
            stat = sum(word[i:i+2] == '10' for i in range(size-1))
            stat += sum(word[i:i+3] == '011' for i in range(size-2))
            from_words[stat] += 1
    else:
        from_words[0] = 1
    formula = [sum(choose(r,k+2-r)*choose(size-r,k) for r in range(k+3))
               if size else 1 for k in range(size+1)]
    assert [from_words[k] for k in range(size+1)] == formula
    assert all([row[k] for k in range(size+1)] == formula for row in from_permutations)
    assert all(formula[k]**2 >= formula[k-1]*formula[k+1] for k in range(1, size))
print('All three original permutation classes, word counts, and formula agree for 0 <= n <= 8')
