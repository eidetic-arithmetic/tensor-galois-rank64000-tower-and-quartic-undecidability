"""Sparse integral multiplication and infinitesimal test in Tensor-Realization.

For a positive integer e >= 2 the two marks are the z and x lines.
The last mark is the span of x^e-a*z^e.  The implementation uses no CAS.
"""
from collections import defaultdict
from itertools import product
from math import gcd


def marked_power(e, a):
    if type(e) is not int or e < 2 or type(a) is not int:
        raise ValueError("need an exponent at least two and integer coefficient")
    vertices = ('a', 'b', 'o', 'c', 'c1', 'c2', 'd1', 'd2', 'end')
    names, endpoints, weights, table = [], [], [], {}

    def basis(name, start, end, weight=0):
        names.append(name)
        endpoints.append((start, end))
        weights.append(weight)
        return len(names)-1

    v = {i:basis(i, i, i) for i in vertices}
    z = basis('z', 'a', 'o')
    x = basis('x', 'a', 'o', 1)
    line = basis('line', 'b', 'o')
    polys = [basis('p'+str(i), 'o', 'c', i) for i in range(e+1)]
    u = basis('u', 'o', 'c1')
    w = basis('v', 'o', 'c2')
    for i,j in [(1,1), (1,2), (2,2)]:
        basis('arc'+str(i)+str(j), 'd'+str(i), 'c'+str(j))
    basis('extra', 'a', 'end')
    mult = [basis('m'+str(i), 'a', 'c', i) for i in range(e+2)]
    quotient = [basis('q'+str(i), 'b', 'c', i) for i in range(e)]
    xbar = basis('xbar', 'a', 'c1', 1)
    zbar = basis('zbar', 'a', 'c2')
    for i, (start, end) in enumerate(endpoints):
        table[v[start], i] = i, 1
        table[i, v[end]] = i, 1
    for i, p in enumerate(polys):
        table[z, p] = mult[i], 1
        table[x, p] = mult[i+1], 1
        if i < e or a:
            table[line, p] = quotient[i % e], a if i == e else 1
    table[x, u] = xbar, 1
    table[z, w] = zbar, 1
    return {'basis': names, 'weights': weights, 'unit': list(v.values()),
            'entries': [[i,j,k,b] for (i,j),(k,b) in sorted(table.items())]}


def verify(A):
    n = len(A['basis'])
    table = {(i,j):(k,t) for i,j,k,t in A['entries']}
    assert len(table) == len(A['entries'])

    def mult(i, j):
        return table.get((i,j), (0,0))

    for i, j, k in product(range(n), repeat=3):
        u, a = mult(i,j)
        v, b = mult(j,k)
        w, c = mult(u,k)
        x, d = mult(i,v)
        assert a*c == b*d and (a*c == 0 or w == x)
    for i in range(n):
        assert [mult(e,i) for e in A['unit'] if mult(e,i)[1]] == [(i,1)]
        assert [mult(i,e) for e in A['unit'] if mult(i,e)[1]] == [(i,1)]


def diagonal_map(A, B, r, mod=0):
    """Test the map x -> r*x on every entry, also over Z/mod."""
    assert A['basis'] == B['basis'] and A['weights'] == B['weights']
    w = [r**i for i in A['weights']]
    if (mod and gcd(r, mod) != 1) or (not mod and r == 0):
        return False
    table = {(i,j,k): a for i,j,k,a in A['entries']}
    image = {(i,j,k): a for i,j,k,a in B['entries']}
    for i,j,k in set(table) | set(image):
        delta = w[k]*table.get((i,j,k),0) - w[i]*w[j]*image.get((i,j,k),0)
        if (delta % mod if mod else delta):
            return False
    return True


def linearized_dimension(A, p, independent=True):
    """Direct sparse row elimination over F_p for P(x)y+xQ(y)=R(xy).

    If independent=False, impose P=Q=R. No group decomposition is used.
    """
    n = len(A['basis'])
    size = n*n
    offset_q, offset_r = (size, 2*size) if independent else (0,0)
    rows = defaultdict(lambda: defaultdict(int))
    for a, b, c, value in A['entries']:
        for s in range(n):
            rows[s,b,c][a*n+s] += value
            rows[a,s,c][offset_q+b*n+s] += value
            rows[a,b,s][offset_r+s*n+c] -= value
    pivots = {}
    for row in rows.values():
        v = {i:x%p for i,x in row.items() if x%p}
        while v:
            j = min(v)
            factor = v[j]
            if j not in pivots:
                inv = pow(factor, -1, p)
                pivots[j] = {k:(x*inv)%p for k,x in v.items()}
                break
            for k, x in pivots[j].items():
                new = (v.get(k,0)-factor*x) % p
                if new:
                    v[k] = new
                else:
                    v.pop(k, None)
    return offset_r+size-len(pivots)
