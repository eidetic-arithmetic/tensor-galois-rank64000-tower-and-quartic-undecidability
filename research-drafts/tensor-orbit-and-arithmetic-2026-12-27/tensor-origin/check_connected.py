"""Finite audits of possible (4,5,5) bipartite cyclic components."""
from itertools import combinations

zero = (0, 0)
def add(a, b):
    return (a[0] + b[0], a[1] + b[1])
def minus(a):
    return (-a[0], -a[1])
def turn(a):
    return (-a[1], a[0])
def flip(a):
    return (-a[0], a[1])
def norm(a):
    return abs(a[0]) + abs(a[1])
def orbit_reps(radii):
    return {(i, j) for i in range(-max(radii), max(radii)+1)
                   for j in range(-max(radii), max(radii)+1)
                   if norm((i, j)) in radii and (i, j) > zero}
def complete_edges(ys, zs):
    return {(y,z) for y in ys for z in zs if norm(add(z,minus(y))) == 1}
def connected(ys,zs,edges):
    seen = {next(iter(ys))}
    while True:
        new_seen = seen | {v for e in edges if set(e) & seen for v in e}
        if new_seen == seen:
            return seen == ys | zs
        seen = new_seen

sizes = {}
for u in orbit_reps([2]):
    ys = {zero, u, minus(u)}
    for m in [1,2]:
        for vs in combinations(orbit_reps([1,3]),m):
            zs = set(vs) | {minus(v) for v in vs}
            edges = complete_edges(ys,zs)
            if not connected(ys,zs,edges) or len(edges) < len(ys)+len(zs):
                continue
            key = len(ys),len(zs)
            sizes[key] = sizes.get(key,0)+1
            for transform in [turn,flip]:
                assert {transform(y) for y in ys} != ys
assert sizes == {(3,4):2}
print("Cyclic fixed-vertex components before imposing odd symmetry", sizes)
steps = {(-1,0),(1,0),(0,1),(0,-1)}
displacements = {(i,j) for i in range(-2,3) for j in range(-2,3)
                 if (i,j) != zero and len(steps & {add((i,j),s) for s in steps}) >= 2}
assert displacements == {(i,j) for i in [-1,1] for j in [-1,1]}
for d in displacements:
    assert turn(d) not in (d,minus(d))
    assert flip(d) not in (d,minus(d))
print("Candidate displacements for two common neighbors", sorted(displacements))
print("Survivors after imposing either odd symmetry", 0)
