#!/usr/bin/env python3
"""Reproducible, exact-rational checks supporting the p=3 minimum witness proof.

The universal (all x in [0,1]^2) contact-set lemma and the
finite-set-continuity step are mathematical deductions in the LaTeX proof.
This script audits their finite rational data, not the universal analysis.
Standard library only; no floating point.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

P = lambda a, b: (F(a), F(b))
T = [F(0), F(1, 8), F(1, 2), F(7, 8), F(1)]
V = sorted(set([(t, F(0)) for t in T] + [(t, F(1)) for t in T]
               + [(F(0), t) for t in T] + [(F(1), t) for t in T]))
assert len(V) == 16
R2 = F(65, 256)
C = (P(F(1,2), F(1,16)), P(F(1,4), F(9,16)),
     P(F(3,4), F(9,16)))

active = {
  'a': P(0,0), 'b': P(0,F(1,8)), 'c': P(0,1),
  'd': P(F(1,2),1), 'e': P(1,0),
  'f': P(1,F(1,8)), 'g': P(1,1),
}

def d2(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def add(x,y,t=1):
    return tuple(a+t*b for a,b in zip(x,y))

def minSqDist(x, centers):
    return min(d2(x,c) for c in centers)

assert set(active.values()) <= set(V)
assert {x for x in V if minSqDist(x,C)==R2} == set(active.values())
assert all(minSqDist(x,C) <= R2 for x in V)
print('PASS: exactly seven listed contact points among the 16 demands.')

# Every representative omission has explicit assigned directions.
patterns = {
 'a': (((1,0),(-1,0),(0,1)), {'b':1,'c':1,'d':2,'e':0,'f':0,'g':2}),
 'b': (((0,-1),(0,1),(1,0)), {'a':0,'c':1,'d':1,'e':0,'f':2,'g':2}),
 'd': (((0,-1),(-1,0),(1,0)), {'a':0,'b':1,'c':1,'e':0,'f':2,'g':2}),
}
for omit, (directions, assignments) in patterns.items():
    assert set(assignments) == set(active)-{omit}
    t = F(1,64)
    centers_t = [add(c,u,t) for c,u in zip(C,directions)]
    assert all(0 <= coord <= 1 for center in centers_t for coord in center)
    for label, k in assignments.items():
        x = active[label];u=directions[k]
        assert d2(x,C[k]) == R2, (omit,label,k)
        deriv = dot(tuple(c-z for c,z in zip(C[k],x)),u)
        assert deriv <= -F(1,16), (omit,label,deriv)
        assert dot(u,u) == 1
        assert d2(x,centers_t[k]) == R2+2*t*deriv+t*t
        assert d2(x,centers_t[k]) < R2
    print('PASS: omitted',omit,'all six active contacts improve under exact perturbation.')

# Three radius-1/2 covers after deleting a representative witness.
deletions = [
    (P(0,0), [P(0,F(5,8)), P(F(5,8),0), P(F(3,4),F(3,4))]),
    (P(0,F(1,8)), [P(F(1,2),0), P(F(1,4),F(5,8)),P(1,F(5,8))]),
    (P(0,F(1,2)), [P(F(3,8),0), P(F(3,8),1), P(1,F(1,2))]),
]
for missing, centers in deletions:
    assert all(0<=z<=1 for c in centers for z in c)
    assert all(minSqDist(x,centers)<=F(1,4) for x in V if x != missing)

symmetries = [
    lambda x,y:(x,y), lambda x,y:(1-x,y),
    lambda x,y:(x,1-y), lambda x,y:(1-x,1-y),
    lambda x,y:(y,x), lambda x,y:(1-y,x),
    lambda x,y:(y,1-x), lambda x,y:(1-y,1-x),
]
seen = set()
for missing, centers in deletions:
    for phi in symmetries:
        imiss=phi(*missing)
        transformed=[phi(*c) for c in centers]
        assert {phi(*v) for v in V} == set(V)
        assert all(minSqDist(x,transformed)<=F(1,4) for x in V if x != imiss)
        seen.add(imiss)
assert seen == set(V)
print('PASS: all 16 single-deletion cases have a 3-disk cover of radius 1/2.')

# Independent graph audit for the Lean base theorem.
scaled=[(int(8*x),int(8*y)) for x,y in V]
assert all(8*x==F(a) and 8*y==F(b) for (x,y),(a,b) in zip(V,scaled))
far=lambda i,j:(scaled[i][0]-scaled[j][0])**2+(scaled[i][1]-scaled[j][1])**2>=65
n=len(V)
adj=[0]*n
edges=0
for i,j in combinations(range(n),2):
    if far(i,j):
        adj[i]|=1<<j;adj[j]|=1<<i;edges+=1
assert edges==50
ind=[0]
for i in range(n):
    ind += [mask|(1<<i) for mask in ind if not (mask&adj[i])]
hist=Counter(mask.bit_count() for mask in ind)
assert [hist[k] for k in range(6)]==[1,16,70,112,77,20]
assert len(ind)==296
assert all(any(far(i,j) for i,j in combinations(S,2)) for S in combinations(range(n),6))
print('PASS: 50 incompatibility edges, 8008 six-subsets, independence polynomial')
print('      1 + 16z + 70z^2 + 112z^3 + 77z^4 + 20z^5.')
print('CERTIFICATE PASSED: finite arithmetic and geometry checks exact (fractions/integers).')
