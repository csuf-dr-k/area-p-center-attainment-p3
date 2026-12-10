#!/usr/bin/env python3
"""Exact second implementation of the six-point certificate in Lean.

Only Python's standard library is used. No floating-point arithmetic.
"""
from itertools import combinations

COORDS = (
    (0,0), (0,1), (0,4), (0,7), (0,8),
    (1,0), (1,8), (4,0), (4,8), (7,0), (7,8),
    (8,0), (8,1), (8,4), (8,7), (8,8)
)

def far(i, j):
    x1,y1=COORDS[i]
    x2,y2=COORDS[j]
    return (x1-x2)**2+(y1-y2)**2>=65

checked=0
for subset in combinations(range(16), 6):
    assert any(far(i,j) for i,j in combinations(subset, 2)), subset
    checked += 1
assert checked == 8008
print(f'PASS: Every one of the {checked} six-point subsets has an incompatible pair.')
