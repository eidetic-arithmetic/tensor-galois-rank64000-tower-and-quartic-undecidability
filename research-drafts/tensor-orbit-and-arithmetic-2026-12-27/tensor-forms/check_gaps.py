"""Independent checks for Tensor-Gaps. Python 3.11+, standard library only."""
from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path
import json

from field_gaps import Periods, System, arrays, initial, law, prime, profile


def cyclo(p, v):
    # Canonical reduction mod Phi_{p^2}: eliminate exponents >= (p-1)p.
    out = Counter()
    for a, c in v.items():
        a %= p*p
        if a >= (p-1)*p:
            for j in range(p-1):
                out[a % p+j*p] -= c
        else:
            out[a] += c
    return out


def check_periods(p):
    K = Periods(p)
    rows = [[0]]+K.cosets
    assert all(len(row)==p-1 for row in rows[1:])
    for i, row in enumerate(K.cosets):
        assert all((x**(p-1)) % (p*p) == pow(1+p, (p-1)*i, p*p) for x in row)
    for a,b in product(range(-1,p), repeat=2):
        direct = Counter(x+y for x in rows[a+1] for y in rows[b+1])
        indirect = Counter()
        for j,c in K.times(a,b):
            for x in rows[j]:
                indirect[x] += c
        assert cyclo(p, direct) == cyclo(p, indirect)
    return (p+1)**2


def reduction(p):
    # One splitting residue field, independent of the cyclotomic reduction.
    q = p*p+1
    while not prime(q):
        q += p*p
    z = next(x for x in (pow(j,(q-1)//(p*p),q) for j in range(2,q))
             if pow(x,p,q) != 1)
    vec = [sum(pow(z,a,q) for a in row) % q for row in Periods(p).cosets]
    return q, [[1]+[vec[(i+j) % p] for j in range(p-1)] for i in range(p)]


def split_test(p, active):
    # Verify the full change of basis from the descended law in a residue field.
    S = System([p])
    n = S.n
    q, A = reduction(p)
    columns = []
    eigen = {}
    for i in S.blocks:
        if S.width[i] == 1:
            columns.append({i:1})
            if i != S.h:
                eigen[i] = i+1
        else:
            for j in range(p):
                columns.append({i+x: A[x][j] for x in range(p)})
                eigen[i+j] = i+1+A[j][1]

    expected, actual = defaultdict(int), defaultdict(int)

    def term(i,j,k,c):
        for a,u in rows[i]:
            for b,v in rows[j]:
                expected[a,b,k] += c*u*v

    rows = defaultdict(list)
    for a,col in enumerate(columns):
        for i,u in col.items():
            rows[i].append((a,u))
    term(0,0,0,1)
    term(1,1,1,1)
    for i,c in eigen.items():
        term(0,i,i,c)
    if active:
        for i in S.marked_indices():
            term(1,i,1,1)
            term(i,1,1,1)
    for i,j,k in set((min(i,j),max(i,j),k) for i,j,k in S.relations()):
        term(i,j,k,1)
        if i!=j:
            term(j,i,k,1)
    for i,j,k,c in law(S, active)["entries"]:
        for x,v in columns[k].items():
            actual[i,j,x] += c*v
    reduce = lambda a: {k:v%q for k,v in a.items() if v%q}
    assert reduce(actual) == reduce(expected)
    return len(reduce(expected))


def check_actions():
    ps = initial(10)
    S = System(ps)
    rel = set(S.relations())
    checked = 0
    for bits in product([0,1], repeat=len(ps)):
        split = [p for p,t in zip(ps,bits) if t]
        w = S.optimal(split)
        stat = profile(ps, split)
        d = S.derivative(w)
        assert min(w[2:]) > 0 and 3*max(w) == stat["approximation"]
        assert max(w[x] for x in S.marked_indices()) == stat["section_slope"]
        assert d[2] == 1 and all(w[i] >= w[2] or d[i] == 0 for i in S.marked_indices())
        rho = S.rotation(split)
        assert all(w[rho[i]] == v for i,v in enumerate(w))
        for i,j,k in rel:
            assert (rho[i],rho[j],rho[k]) in rel
            assert w[i]+w[j] == w[k] and d[i]+d[j] == d[k]
        checked += len(rel)
    print("Intermediate fields:", 2**len(ps), "addition tests on weights and tangents:", checked)

    # Split one branch fully and sum its conjugates over each subgroup.
    S = System(initial(5))
    w = S.optimal(S.primes)
    norms = 0
    for bits in product([0,1], repeat=5):
        split = [p for p,t in zip(S.primes,bits) if t]
        rho = S.rotation(split)
        u = w
        v = [0]*S.n
        for _ in range(prod(p for p in S.primes if p not in split)):
            v = [x+y for x,y in zip(v,u)]
            u = [u[i] for i in rho]
            norms += 1
        assert u == w and [v[i] for i in rho] == v
        assert v[2] == profile(S.primes,split)["remaining"]
        assert all(v[i]+v[j]==v[k] for i,j,k in S.relations())
    print("Conjugate branches in 32 subgroup sums:", norms)

def check_pair(s):
    data = arrays(initial(s))
    stat = data["rational"]
    n = stat["side"]
    left = data["inputs_diagonal_exponents"]
    right = data["output_diagonal_exponents"]
    assert len(left)==len(right)==n and min(left)==min(right)==0
    assert len({a+b for a,b in zip(left,right)}) == 1
    result = {}
    powers = Counter()
    e = stat["approximation"]
    for i,j,k,c in data["source"]:
        order = left[i]+left[j]+right[k]-e
        assert order>=0 and c
        powers[order] += 1
        if not order:
            result[i,j,k] = c
    assert result == {(i,j,k):c for i,j,k,c in data["target"]}
    assert max(powers) == stat["section_slope"]
    assert sum(powers.values())-powers[0] == 2*(s+1)
    print("Side",n,"source entries",sum(powers.values()),"target entries",powers[0],
          "leading order",e,"whole slope lower",stat["whole_orbit_lower"],
          "section",stat["section_slope"])
    if s==3:
        assert json.loads(Path("gap-137.json").read_text()) == json.loads(json.dumps(data))


if __name__ == "__main__":
    assert __debug__
    print("Period products over Z, reduced mod cyclotomic polynomials:",
          sum(check_periods(p) for p in initial(10)))
    print("Nonzero entries after basis change over splitting residue fields:",
          sum(split_test(p, a) for p in initial(6) for a in (0,1)))
    check_actions()
    for s in (1,3,6,10):
        check_pair(s)
    stat = profile(initial(16))
    print("Side",stat["side"],"rational whole slope lower",stat["whole_orbit_lower"],
          "split upper",profile(initial(16),initial(16))["whole_orbit_upper"])
