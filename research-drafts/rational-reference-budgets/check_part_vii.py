"""Finite witness checks for VII. Python 3.10+, standard library. No optimization."""
from itertools import product, permutations, combinations
from math import prod, ceil
from fractions import Fraction as Q
from random import Random
assert __debug__

def rank(rows):
    basis={}
    for row in rows:
        v=list(map(Q,row))
        for j,w in basis.items():
            if v[j]:
                v=[a-v[j]*b for a,b in zip(v,w)]
        j=next((i for i,a in enumerate(v) if a),None)
        if j is not None:
            basis[j]=[a/v[j] for a in v]
    return len(basis)

def width(n,b):
    # Eisenstein field z^n=2. Directly construct (z-t)^(-1) z^j.
    m=ceil(n/b)
    def power(j):
        return [2**(j//n)*int(i==j%n) for i in range(n)]
    def col(j,t):
        # (z^n-t^n)/(z-t)
        return [Q(sum(t**i*power(n-1-i+j)[k] for i in range(n)),2-t**n)
                for k in range(n)]
    def flat(cols):
        return [a for v in cols for a in v]
    mult=[flat(power(j+i) for j in range(n)) for i in range(n)]
    corr=[flat(power(j-1-l) if j%m>l else [0]*n for j in range(n))
          for l in range(m-1)]
    buys=[]
    for t in range(n+m-1):
        M=[col(j,t) for j in range(n)]
        T=[[t**(j%m)*a for a in col(j-j%m,t)] for j in range(n)]
        assert rank(T)==ceil(n/m)<=b
        assert all(x-y==sum(t**l*row[k] for l,row in enumerate(corr))
                   for k,(x,y) in enumerate(zip(flat(M),flat(T))))
        buys.append(flat(T))
    assert rank(buys)==rank(buys+mult+corr)==n+m-1

for n in range(2,10):
    for b in range(1,n+1): width(n,b)
print('44 exact rational libraries in degrees 2 through 9, all widths through full rank')

def perm_comp(a,b):
    return tuple(a[i] for i in b)
I=tuple(range(6))
def swap(*pairs):
    a=list(I)
    for i,j in pairs: a[i],a[j]=a[j],a[i]
    return tuple(a)
def klein(x,y):
    return {I,x,y,perm_comp(x,y)}
G=klein(swap((0,1),(2,3)),swap((0,2),(1,3)))
H=klein(swap((0,1),(2,3)),swap((0,1),(4,5)))
def conjugates(G):
    return {frozenset(perm_comp(perm_comp(a,g),tuple(map(a.index,I))) for g in G)
            for a in permutations(I)}
CG,CH=map(conjugates,[G,H])
def price(C,F):
    return 4*len(F)//max(len(g&F) for g in C)
for a in permutations(I):
    F={I}
    b=a
    while b not in F:
        F.add(b)
        b=perm_comp(a,b)
    assert price(CG,F)==price(CH,F)
assert (price(CG,G),price(CH,G))==(4,8)
print('720 separate reordering instructions agree, joint prices 4 and 8')

for d in range(2,6):
    whole=frozenset(range(2**d))
    subs={frozenset({0})}
    for _ in range(d):
        subs|={B|frozenset(t^a for t in B) for B in subs for a in whole-B}
    def coeff(B):
        j=d-(len(B).bit_length()-1)
        return (-1)**j*len(B)*2**(j*(j-1)//2)//2**(d-1)
    for C in subs:
        assert sum(coeff(B)*(len(whole)//len(B)) for B in subs if C<=B)==2*int(C==whole)
    for sign in (1,-1):
        side=[B for B in subs if sign*coeff(B)>0]
        assert sum(abs(coeff(B))*(len(whole)//len(B)) for B in side)==prod(1+2**i for i in range(d))
        assert frozenset.intersection(*side)=={0}
print('Binary subspaces through dimension 5, equal restrictions and minimal degrees 6, 30, 270, 4590')

def det(M):
    a=[list(map(Q,row)) for row in M]
    d=1
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None: return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            d=-d
        d*=a[j][j]
        for i in range(j+1,len(a)):
            a[i]=[x-a[i][j]*y/a[j][j] for x,y in zip(a[i],a[j])]
    return d

rng=Random(17)
for r in (4,8,12):
    m=r//2
    for _ in range(8):
        # Complementary minors determine det(A) when both frames are rational.
        A=[[rng.randint(-4,4) for _ in range(r)] for _ in range(r)]
        D=det(A)
        assert D
        # Invert by row reduction.
        T=[list(map(Q,row))+[Q(i==j) for j in range(r)] for i,row in enumerate(A)]
        for j in range(r):
            i=next(i for i in range(j,r) if T[i][j])
            T[i],T[j]=T[j],T[i]
            T[j]=[a/T[j][j] for a in T[j]]
            for i in range(r):
                if i!=j: T[i]=[a-T[i][j]*b for a,b in zip(T[i],T[j])]
        for _ in range(10):
            rows=sorted(rng.sample(range(r),m))
            other=[i for i in range(r) if i not in rows]
            left=det([[3*T[i][r+j] for j in other] for i in range(m,r)])
            right=det([A[i][:m] for i in rows])
            assert left*D==(-1)**(sum(rows)-m*(m-1)//2)*3**m*right
for a,c,D in product((1,-1,2,-2),(1,2,3),(1,-1,2,-2,3)):
    # sign ambiguity for the two swapped volume terms
    assert (D in (a,-a)) == (Q(a,D)**2==1 and D**2==a**2)
    assert (c**4*a/D**2 in (2,-2)) <= (abs(a)==2)
print('240 complementary-minor identities and signed volume tests')
for d in range(2,10):
    mod=2**d
    lhs={pow(c,d,mod) for c in range(mod)}
    assert mod//2 not in lhs
    assert all(pow(c,d,mod) for c in range(1,mod,2))
print('Primitive power obstruction through degree 9')

# §§14–18. The dimension test and an independent centralizer test.
from math import isqrt


def accepted(n, slots):
    while n > 1 and sum(slots) < n:
        m = 2*sum(slots)+1-n
        if m <= 0 or max(slots, default=0) > 2*m:
            return False
        slots = tuple(min(a, 2*m-a) for a in slots)
        n = m
    return True


def partitions(total, cap):
    if not total:
        yield ()
    for i in range(1, min(total, cap)+1):
        for tail in partitions(total-i, i):
            yield (i,)+tail


for n in range(2, 301):
    assert min(h for h in range(n+1) if accepted(n, [h])) == n-isqrt(n)
for n in range(2, 49):
    h = (n+1)//2
    for slots in partitions(h, h):
        ok = (max(slots) <= 4 and min(slots) < 4) if n % 2 else max(slots) <= 2
        assert accepted(n, slots) == ok
assert not accepted(15, (4, 4)) and accepted(15, (4, 3, 1))
assert not accepted(8, (3, 1)) and accepted(8, (2, 2))
print('One-map ranks through n=300, all minimum-total allocations through n=48')


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(A):
    return list(map(list, zip(*A)))


def times(A, B):
    cols = transpose(B)
    return [[sum(u*v for u, v in zip(row, col)) for col in cols] for row in A]


def complete(columns, n):
    # Input a possibly dependent list of column vectors and extend its span.
    ans = []
    for i, x in enumerate(columns+eye(n)):
        if rank(ans+[x]) > len(ans):
            ans.append(x)
            if i >= len(columns):
                yield x


def factors(S, r):
    # Return a: R -> W, b: W -> R with b*a = S, dim W = r.
    m = len(S)
    if r > m:
        extras = list(complete(transpose(S), m))
        a = eye(m)+[[0]*m for _ in extras]
        b = transpose(transpose(S)+extras)
    else:
        # Row elimination with original pivot column indices.
        a = [list(map(Q, row)) for row in S]
        pivots = []
        for j in range(m):
            k = len(pivots)
            i = next((l for l in range(k, m) if a[l][j]), None)
            if i is None:
                continue
            a[k], a[i] = a[i], a[k]
            a[k] = [x/a[k][j] for x in a[k]]
            for l in range(m):
                if l != k and a[l][j]:
                    a[l] = [x-a[l][j]*y for x, y in zip(a[l], a[k])]
            pivots.append(j)
        a = a[:r]
        b = [[row[j] for j in pivots] for row in S]
    assert len(a) == r and times(b, a) == S
    return a, b


def realize(n, slots):
    # Reinsert zero maps so the slot indices agree after each reflection.
    s = sum(slots)
    if s >= n or n == 1:
        ans = []
        first = 0
        for r in slots:
            T = [[0]*n for _ in range(n)]
            for j in range(first, first+r):
                T[j % n][j % n] = 2**j
            ans.append(T)
            first += r
        return ans, [1]*n
    m = 2*s+1-n
    smaller = [min(i, 2*m-i) for i in slots]
    S, y = realize(m, smaller)
    pairs = [factors(M, r) for M, r in zip(S, slots) if r]
    a = [row for A, _ in pairs for row in A]
    bcols = [col for _, B in pairs for col in transpose(B)]
    assert rank(a) == rank(bcols) == m
    cols = transpose(times(a, transpose(bcols+[y])))
    cols.extend(complete(transpose(a), s))
    F = transpose(cols)
    assert len(cols) == n and rank(F) == s
    start, ans = 0, []
    for r in slots:
        T = [F[i] if start <= i < start+r else [0]*n for i in range(n)]
        ans.append(T)
        start += r
    return ans, eye(n)[s]


def trace_check(maps, x):
    # If every M commuting with the maps and killing x has trace 0, all
    # its positive powers have trace 0 as well. Thus every such M is nilpotent.
    n = len(x)
    basis = {}

    def reduce_row(row, install=True):
        row = {j: Q(v) for j, v in row.items() if v}
        while row:
            j = min(row)
            if j not in basis:
                if install:
                    basis[j] = {i: v/row[j] for i, v in row.items()}
                return False
            c = row[j]
            for i, v in basis[j].items():
                new = row.get(i, 0)-c*v
                if new:
                    row[i] = new
                else:
                    row.pop(i, None)
        return True

    for i in range(n):
        reduce_row({n*i+j: x[j] for j in range(n)})
    for T in maps:
        for i, j in product(range(n), repeat=2):
            row = {n*i+k: T[k][j] for k in range(n) if T[k][j]}
            for k in range(n):
                if T[i][k]:
                    row[n*k+j] = row.get(n*k+j, 0)-T[i][k]
            reduce_row(row)
    return reduce_row({(n+1)*i: 1 for i in range(n)}, False)


instances = [(n, slots) for n in range(2, 10) for s in range((n+1)//2, n+1)
             for slots in partitions(s, s) if accepted(n, slots)]
instances += [(15, (4, 3, 1)), (16, (12,)), (17, (13,)), (18, (6, 5, 1))]
for n, slots in instances:
    assert accepted(n, slots)
    maps, x = realize(n, slots)
    assert tuple(map(rank, maps)) == slots
    assert trace_check(maps, x)
assert not trace_check([eye(3)], [1, 0, 0])
print(f'{len(instances)} exact marked realizations with full ranks and verified trace identities')
