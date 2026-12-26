"""Independent finite checks of Tensor-Genus. No floating point arithmetic."""
from itertools import combinations, product
from random import Random
from sympy import Matrix, legendre_symbol
from genus import (Presentation, action_candidates, closure, diagram_generators, genus,
                   identity, mod_tuple, smith, solve_smith)
from localization import Diagram, kernel


def small_congruences():
    rng = Random(541)
    for _ in range(175):
        r,s,m = rng.randrange(1,6), rng.randrange(1,5),rng.randrange(1,10)
        a = Matrix(r,s,[rng.randint(-6,6) for _ in range(r*s)])
        b = Matrix([rng.randint(-8,8) for _ in range(r)])
        d,u,v = smith(a)
        assert u*a*v == d and abs(u.det()) == abs(v.det()) == 1
        rows = a.tolist()
        direct = {x for x in product(range(m),repeat=s)
                  if all((sum(t*z for t,z in zip(row,x))-int(q))%m==0
                         for row,q in zip(rows,b))}
        solved = list(solve_smith((d,u,v),b,m))
        assert set(solved) == direct and len(solved) == len(direct)
    print("175 Smith congruence systems agree with exhaustive search")


def split():
    d = Diagram(3,{(0,1,2):2})
    assert len(closure(identity(d),diagram_generators(d)))==2
    counts = []
    for r in range(2,9):
        finite = {i:[] for i in range(r)}
        real = {'real':identity(d)}
        local = {**dict.fromkeys(finite,(0,1)), 'real':(0,0)}
        solutions = list(genus(d,[],finite,real,local,2))
        counts.append(len(solutions))
        assert counts[-1] == (0 if r%2 else 2**(r-2))
        assert all(len(orbit)==2 for action,p,m,orbit in solutions)
    print("Unordered invariants at 2 through 8 primes, with odd totals rejected:",counts)


def degree_six():
    f = (0,1,2)
    d = Diagram(3,{f:6})
    def act(s,t):
        shifts = (s,t,s^t)
        return d.action(lambda h,x:x[h]^shifts[x[h]//2])
    a,b,c = act(1,0),act(0,1),act(1,1)
    finite = {43:[],13:[a],17:[b],19:[a],3:[b],5:[c]}
    real = {'real':identity(d)}
    x = Presentation(d.boundary,[a,b],finite,real)
    local = x.restrictions((0,)*x.dim,1)
    orbits = []
    for action,p,m,orbit in genus(d,[a,b],finite,real,local,1):
        assert len(orbit)==1 and not any(orbit[0])
        pts = {frozenset(g[0][i] for g in action.values()) for i in range(6)}
        orbits.append(sorted(map(len,pts)))
    assert sorted(orbits) == [[1,1,4],[2,2,2]]
    print("All globally inequivalent actions with the six specified letters:",sorted(orbits))


def translation():
    faces = list(combinations(range(4),3))
    rows = [(1,0),(0,1),(1,1),(1,0)]
    d = Diagram(4,dict.fromkeys(faces,2))
    def act(s,t):
        return d.translation({f:s*i+t*j for f,(i,j) in zip(faces,rows)})
    a,b,c = act(1,0),act(0,1),act(1,1)
    ab = [a,b]
    finite = {13:[a],17:[b]}
    for p in [43,19,3,23,5]:
        s,t = [int(legendre_symbol(j,p)==-1) for j in [13,17]]
        finite[p] = [act(s,t)] if s+t else []
    real = {'real':identity(d)}
    pr = Presentation(d.boundary,ab,finite,real)
    # Each nonsplit place uses one representative of the two-element orbit.
    weights = {43:[0,1]*4}
    for i,p in enumerate([19,3,23,5]):
        assert finite[p][0][0][2*i] == 2*i+1
        weights[p] = [int(j==2*i) for j in range(8)]
    original = pr.from_weights(weights,2)
    flip = d.translation(dict.fromkeys(faces,1))[0]
    moved = mod_tuple(pr.act(flip).T*Matrix(original),2)
    local = pr.restrictions(original,2)
    assert moved != original and pr.restrictions(moved,2) == local
    assert set(pr.lifts(local,2)) == {original,moved}
    assert kernel(d.boundary,ab,list(finite.values())) == (2,)
    for x,count,orbit_size in [(original,1,16),((0,)*pr.dim,2,1)]:
        sol = list(genus(d,ab,finite,real,pr.restrictions(x,2),2))
        assert len(sol)==count and all(len(z)==orbit_size for h,u,m,z in sol)
    print("Four-face test at 43 with auxiliary 19,3,23,5 and both ramified primes:")
    print("  zero local tuple gives two global singletons")
    print("  nonzero local orbit gives one global orbit of 16 marked forms")


def real_and_higher():
    f = (0,1,2)
    d = Diagram(3,{f:2})
    a = d.translation({f:1})
    p = Presentation(d.boundary,[a],{1:[],2:[a]},{'r':a})
    for i,j,k in product(range(4),repeat=3):
        loc = {1:(i,j),2:(k,),'r':(0,)}
        assert len(list(p.lifts(loc,4)))==int((i+j+k)%4==0)
        assert not list(p.lifts({**loc,'r':(2,)},4))
    print("128 real and finite local tuples for a quadratic field, including real norm relations")

    # A quadruple digit and a flip depending on it give a dihedral group.
    q = (0,1,2,3)
    d = Diagram(4,{f:2,q:2})
    W = closure(identity(d),diagram_generators(d))
    assert len(W)==8
    groups = {i:[g] for i,g in enumerate(W)}
    matches = list(action_candidates(d,list(diagram_generators(d)),groups))
    assert len(matches) == 1
    p = Presentation(d.boundary,list(W),groups)
    local = p.restrictions((0,)*p.dim,1)
    assert list(p.lifts(local,8)) == [(0,)*p.dim]
    print("Conditional flip, dihedral order 8: one compatible action, trivial marked kernel")


if __name__=='__main__':
    small_congruences()
    split()
    degree_six()
    translation()
    real_and_higher()
