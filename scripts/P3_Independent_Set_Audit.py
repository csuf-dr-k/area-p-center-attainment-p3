#!/usr/bin/env python3
"""Independent exact-integer audit for the p=3, 16-point certificate.

Only Python's standard library is required. The output is the independent-set
polynomial of the incompatibility graph. In particular, its degree is 5.
"""
from collections import Counter

COORDS = (
    (0,0), (0,1), (0,4), (0,7), (0,8),
    (1,0), (1,8), (4,0), (4,8), (7,0), (7,8),
    (8,0), (8,1), (8,4), (8,7), (8,8)
)

def far(i, j):
    x1, y1 = COORDS[i]
    x2, y2 = COORDS[j]
    return (x1 - x2)**2 + (y1 - y2)**2 >= 65

assert len(COORDS) == len(set(COORDS)) == 16
edges = [(i, j) for i in range(16) for j in range(i + 1, 16) if far(i, j)]
assert len(edges) == 50

independent_masks = [0]
print('n  c0 c1 c2 c3 c4 c5  total')
for k in range(16):
    neighbors = sum(1 << i for i in range(k) if far(i, k))
    extensions = [mask | (1 << k)
                  for mask in independent_masks if mask & neighbors == 0]
    independent_masks += extensions
    counts = Counter(m.bit_count() for m in independent_masks)
    assert not any(deg > 5 for deg in counts)
    print(f'{k+1:2}', *[f'{counts[j]:3}' for j in range(6)],
          f'{len(independent_masks):5}')

assert len(independent_masks) == 296
assert [sum(mask.bit_count() == j for mask in independent_masks)
        for j in range(6)] == [1, 16, 70, 112, 77, 20]
assert max(map(int.bit_count, independent_masks)) == 5
print('PASS: 50 edges, 296 independent sets, independence number 5.')
